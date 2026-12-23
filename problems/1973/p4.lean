/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1973/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1973P4` -> `Imo1973P4`; `public theorem main`
-> `public theorem imo_1973_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import Mathlib.Data.Set.Basic

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Positivity

open scoped BigOperators RealInnerProductSpace
open Set
open scoped ENNReal

namespace Imo1973P4

/-- The Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The closed triangle with the three given vertices. -/
@[expose] public def triangleRegion (A B C : Plane) : Set Plane :=
  convexHull ℝ ({A, B, C} : Set Plane)

/-- The triangle `ABC` is equilateral. -/
@[expose] public def equilateral (A B C : Plane) : Prop :=
  dist A B = dist B C ∧ dist B C = dist C A

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (X Y : Plane) : Plane :=
  (1 / 2 : ℝ) • (X + Y)

/-- The detector radius: half the altitude of `ABC`, i.e. `(√3 / 4)` times
the side length `BC`. -/
@[expose] public noncomputable def detectorRadius (_A B C : Plane) : ℝ :=
  Real.sqrt 3 / 4 * dist B C

/-- The point `P` at the midpoint of the median from `B` to the midpoint of
`AC`. It is the point on that median at distance `r` from `B`. -/
@[expose] public noncomputable def pPoint (A B C : Plane) : Plane :=
  midpoint B (midpoint A C)

/-- The point `Q` on the segment `PC` at distance `r` from `C`. -/
@[expose] public noncomputable def qPoint (A B C : Plane) : Plane :=
  C + (detectorRadius A B C / dist C (pPoint A B C)) •
    (pPoint A B C - C)

/-- The broken line `A → P → Q`, parameterized on `[0, 1]`. -/
@[expose] public noncomputable def optimalPath (A B C : Plane)
    (t : ℝ) : Plane :=
  if t ≤ (1 / 2 : ℝ) then
    A + (2 * t) • (pPoint A B C - A)
  else
    pPoint A B C + (2 * t - 1) • (qPoint A B C - pPoint A B C)

/-- The length of a path, measured as total variation on `[0, 1]`. -/
@[expose] public noncomputable def pathLength (γ : ℝ → Plane) : ENNReal :=
  eVariationOn γ (Set.Icc (0 : ℝ) 1)

/-- A path is admissible for the mine-detection problem if it is continuous,
starts at `A`, and every point of the triangle is within distance `r` of some
point of the path. -/
@[expose] public noncomputable def isCoveringPath (A B C : Plane)
    (γ : ℝ → Plane) : Prop :=
  Continuous γ ∧ γ 0 = A ∧
    ∀ X ∈ triangleRegion A B C,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, dist X (γ t) ≤ detectorRadius A B C

/-- The length of the broken line `A → P → Q`. -/
@[expose] public noncomputable def optimalLength (A B C : Plane) : ℝ :=
  dist A (pPoint A B C) + dist (pPoint A B C) (qPoint A B C)

/-- Complete statement of IMO 1973 Problem 4.

For every non-degenerate equilateral triangle `ABC`, the broken line
`A → P → Q` described above is a continuous cover of the triangle by its
`r`-neighbourhood, where `r` is half the altitude, and its length is
`|AP| + |PQ|`. Every other continuous path starting at `A` whose
`r`-neighbourhood covers the triangle has total variation at least this
length. This asserts both admissibility and optimality of the described path;
the answer is `|AP| + |PQ| = (2√21 - 3) h / 6`, where `h` is the altitude.

The encoding uses the general coordinate model (`EuclideanSpace ℝ (Fin 2)`)
with `convexHull` for the triangular region and Mathlib's total variation
`eVariationOn` for the length. The path is parameterized on `[0, 1]`, which
loses no generality for rectifiable routes. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C : Plane,
    equilateral A B C → 0 < dist A B →
      isCoveringPath A B C (optimalPath A B C) ∧
        pathLength (optimalPath A B C) = ENNReal.ofReal (optimalLength A B C) ∧
          ∀ γ : ℝ → Plane,
            isCoveringPath A B C γ →
              ENNReal.ofReal (optimalLength A B C) ≤ pathLength γ

private noncomputable def evec (A B C : Plane) : Plane :=
  ((Real.sqrt 3) * dist B C)⁻¹ • (A + C - (2 : ℝ) • B)

private noncomputable def fvec (A C : Plane) : Plane :=
  (dist A C)⁻¹ • (A - C)

private lemma inner_add_sub (x y : Plane) :
    ⟪x + y, x - y⟫ = ⟪x, x⟫ - ⟪x, y⟫ + ⟪y, x⟫ - ⟪y, y⟫ := by
  simp only [inner_add_left, inner_sub_right]
  ring

private lemma inner_AB_CB (A B C : Plane) (heq : equilateral A B C) :
    ⟪A - B, C - B⟫ = dist B C ^ 2 / 2 := by
  have hAB : ‖A - B‖ = dist B C := by
    rw [← dist_eq_norm]; exact heq.1
  have hCB : ‖C - B‖ = dist B C := by
    rw [← dist_eq_norm, dist_comm]
  have hAC : ‖(A - B) - (C - B)‖ = dist B C := by
    have h : (A - B) - (C - B) = A - C := by abel
    rw [h, ← dist_eq_norm, dist_comm]; exact heq.2.symm
  have hsq := norm_sub_sq_real (A - B) (C - B)
  rw [hAB, hCB, hAC] at hsq
  nlinarith

private lemma w_norm_sq (A B C : Plane) (heq : equilateral A B C) :
    ‖(A - B) + (C - B)‖ ^ 2 = 3 * dist B C ^ 2 := by
  have hAB : ‖A - B‖ = dist B C := by
    rw [← dist_eq_norm]; exact heq.1
  have hCB : ‖C - B‖ = dist B C := by
    rw [← dist_eq_norm, dist_comm]
  rw [norm_add_sq_real, hAB, hCB, inner_AB_CB A B C heq]
  ring

private lemma w_inner (A B C : Plane) (heq : equilateral A B C) :
    ⟪(A - B) + (C - B), (A - B) - (C - B)⟫ = 0 := by
  have hAB : ‖A - B‖ = dist B C := by
    rw [← dist_eq_norm]; exact heq.1
  have hCB : ‖C - B‖ = dist B C := by
    rw [← dist_eq_norm, dist_comm]
  rw [inner_add_sub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm (C - B) (A - B), hAB, hCB]
  ring

private lemma dist_AC_eq (A B C : Plane) (heq : equilateral A B C) :
    dist A C = dist B C := by
  rw [dist_comm]; exact heq.2.symm

private lemma evec_norm (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    ‖evec A B C‖ = 1 := by
  have hw : A + C - (2 : ℝ) • B = (A - B) + (C - B) := by module
  unfold evec
  rw [hw, norm_smul]
  have hw2 := w_norm_sq A B C heq
  have hnorm : ‖(A - B) + (C - B)‖ = Real.sqrt 3 * dist B C := by
    rw [← abs_of_nonneg (norm_nonneg ((A - B) + (C - B))),
      ← Real.sqrt_sq_eq_abs, hw2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
      Real.sqrt_sq (le_of_lt hs)]
  have hc : ‖((Real.sqrt 3) * dist B C)⁻¹‖ = ((Real.sqrt 3) * dist B C)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg]
    positivity
  rw [hc, hnorm]
  have hne : (Real.sqrt 3) * dist B C ≠ 0 := by positivity
  field_simp [hne]

private lemma fvec_norm (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    ‖fvec A C‖ = 1 := by
  have hAC : dist A C = dist B C := dist_AC_eq A B C heq
  have hACpos : 0 < dist A C := by rw [hAC]; exact hs
  have hnorm : ‖A - C‖ = dist A C := by rw [← dist_eq_norm]
  unfold fvec
  rw [norm_smul, hnorm]
  have hc : ‖(dist A C)⁻¹‖ = (dist A C)⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg]; positivity
  rw [hc]
  have hne : dist A C ≠ 0 := ne_of_gt hACpos
  field_simp [hne]

private lemma evec_orth (A B C : Plane) (heq : equilateral A B C) :
    ⟪evec A B C, fvec A C⟫ = 0 := by
  have hw1 : A + C - (2 : ℝ) • B = (A - B) + (C - B) := by module
  have hw2 : A - C = (A - B) - (C - B) := by abel
  unfold evec fvec
  rw [hw1, hw2]
  simp only [inner_smul_left, inner_smul_right]
  rw [w_inner A B C heq]
  ring

private lemma norm_sq_ef (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (x y : ℝ) :
    ‖x • evec A B C + y • fvec A C‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have he := evec_norm A B C heq hs
  have hf := fvec_norm A B C heq hs
  have ho := evec_orth A B C heq
  have hx : ‖x • evec A B C‖ = |x| := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hy : ‖y • fvec A C‖ = |y| := by
    rw [norm_smul, hf, mul_one, Real.norm_eq_abs]
  rw [norm_add_sq_real, hx, hy]
  have hinner : ⟪x • evec A B C, y • fvec A C⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, ho]; ring
  rw [hinner]
  simp [sq_abs]

private lemma pPoint_sub_B_raw (A B C : Plane) :
    pPoint A B C - B = (1 / 4 : ℝ) • (A + C - (2 : ℝ) • B) := by
  unfold pPoint midpoint
  module

private lemma pPoint_sub_B (A B C : Plane) (hs : 0 < dist B C) :
    pPoint A B C - B = (Real.sqrt 3 / 4 * dist B C) • evec A B C := by
  rw [pPoint_sub_B_raw]
  unfold evec
  rw [smul_smul]
  congr 1
  have hne : (Real.sqrt 3) * dist B C ≠ 0 := by positivity
  field_simp [hne]

private lemma A_sub_B (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    A - B = (2 * (Real.sqrt 3 / 4 * dist B C)) • evec A B C
            + (dist B C / 2) • fvec A C := by
  have hAC : dist A C = dist B C := dist_AC_eq A B C heq
  have hw1 : A + C - (2 : ℝ) • B = (A - B) + (C - B) := by module
  have hw2 : A - C = (A - B) - (C - B) := by abel
  unfold evec fvec
  rw [hw1, hw2, smul_smul, smul_smul]
  have h1 : (2 * (Real.sqrt 3 / 4 * dist B C)) * ((Real.sqrt 3) * dist B C)⁻¹ = (1 / 2 : ℝ) := by
    have hne : (Real.sqrt 3) * dist B C ≠ 0 := by positivity
    field_simp [hne]; ring
  have h2 : dist B C / 2 * (dist A C)⁻¹ = (1 / 2 : ℝ) := by
    rw [hAC]; have hne : dist B C ≠ 0 := ne_of_gt hs; field_simp [hne]
  rw [h1, h2]
  module

private lemma C_sub_B (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    C - B = (2 * (Real.sqrt 3 / 4 * dist B C)) • evec A B C
            - (dist B C / 2) • fvec A C := by
  have hAC : dist A C = dist B C := dist_AC_eq A B C heq
  have hw1 : A + C - (2 : ℝ) • B = (A - B) + (C - B) := by module
  have hw2 : A - C = (A - B) - (C - B) := by abel
  unfold evec fvec
  rw [hw1, hw2, smul_smul, smul_smul]
  have h1 : (2 * (Real.sqrt 3 / 4 * dist B C)) * ((Real.sqrt 3) * dist B C)⁻¹ = (1 / 2 : ℝ) := by
    have hne : (Real.sqrt 3) * dist B C ≠ 0 := by positivity
    field_simp [hne]; ring
  have h2 : dist B C / 2 * (dist A C)⁻¹ = (1 / 2 : ℝ) := by
    rw [hAC]; have hne : dist B C ≠ 0 := ne_of_gt hs; field_simp [hne]
  rw [h1, h2]
  module

private lemma A_sub_pPoint (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    A - pPoint A B C = (Real.sqrt 3 / 4 * dist B C) • evec A B C
        + (dist B C / 2) • fvec A C := by
  have hAB := A_sub_B A B C heq hs
  have hPB := pPoint_sub_B A B C hs
  have hsplit : A - pPoint A B C = (A - B) - (pPoint A B C - B) := by abel
  rw [hsplit, hAB, hPB]
  module

private lemma C_sub_pPoint (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    C - pPoint A B C = (Real.sqrt 3 / 4 * dist B C) • evec A B C
        - (dist B C / 2) • fvec A C := by
  have hCB := C_sub_B A B C heq hs
  have hPB := pPoint_sub_B A B C hs
  have hsplit : C - pPoint A B C = (C - B) - (pPoint A B C - B) := by abel
  rw [hsplit, hCB, hPB]
  module

private lemma AP_sq (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    dist A (pPoint A B C) ^ 2 =
      (Real.sqrt 3 / 4 * dist B C) ^ 2 + (dist B C / 2) ^ 2 := by
  rw [dist_eq_norm, A_sub_pPoint A B C heq hs, norm_sq_ef A B C heq hs]

private lemma Lp_sq (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    dist C (pPoint A B C) ^ 2 =
      (Real.sqrt 3 / 4 * dist B C) ^ 2 + (dist B C / 2) ^ 2 := by
  rw [dist_eq_norm, C_sub_pPoint A B C heq hs]
  rw [sub_eq_add_neg, ← neg_smul, norm_sq_ef A B C heq hs]
  ring

private lemma halfSide_sq (B C : Plane) :
    (dist B C / 2) ^ 2 = (4 / 3) * (Real.sqrt 3 / 4 * dist B C) ^ 2 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [h3]

private lemma rad_pos (B C : Plane) (hs : 0 < dist B C) :
    0 < Real.sqrt 3 / 4 * dist B C := by
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma Lp_pos (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    0 < dist C (pPoint A B C) := by
  have h := Lp_sq A B C heq hs
  have hr := rad_pos B C hs
  have ha : 0 < dist B C / 2 := by positivity
  nlinarith [(dist_nonneg : 0 ≤ dist C (pPoint A B C))]

private lemma AP_eq_Lp (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    dist A (pPoint A B C) = dist C (pPoint A B C) := by
  have hsq : dist A (pPoint A B C) ^ 2 = dist C (pPoint A B C) ^ 2 := by
    rw [AP_sq A B C heq hs, Lp_sq A B C heq hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · have hsum : dist A (pPoint A B C) + dist C (pPoint A B C) = 0 := by linarith
    have hA0 : dist A (pPoint A B C) = 0 := by
      linarith [(dist_nonneg : 0 ≤ dist A (pPoint A B C)),
        (dist_nonneg : 0 ≤ dist C (pPoint A B C))]
    have hC0 : dist C (pPoint A B C) = 0 := by
      linarith [(dist_nonneg : 0 ≤ dist C (pPoint A B C))]
    linarith

private noncomputable def qlam (A B C : Plane) : ℝ :=
  (Real.sqrt 3 / 4 * dist B C) / dist C (pPoint A B C)

private lemma qPoint_eq (A B C : Plane) :
    qPoint A B C = C + qlam A B C • (pPoint A B C - C) := by
  unfold qPoint qlam detectorRadius
  rfl

private lemma qlam_pos (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    0 < qlam A B C := by
  unfold qlam
  exact div_pos (rad_pos B C hs) (Lp_pos A B C heq hs)

private lemma qlam_sq (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    qlam A B C ^ 2 = (3 / 7 : ℝ) := by
  unfold qlam
  have hL := Lp_sq A B C heq hs
  have ha := halfSide_sq B C
  have hr := rad_pos B C hs
  have hLpos := Lp_pos A B C heq hs
  have hLne : dist C (pPoint A B C) ≠ 0 := ne_of_gt hLpos
  rw [div_pow]
  have hL7 : dist C (pPoint A B C) ^ 2 = (7 / 3) * (Real.sqrt 3 / 4 * dist B C) ^ 2 := by
    rw [hL, ha]; ring
  have hr2 : (Real.sqrt 3 / 4 * dist B C) ^ 2 ≠ 0 := by
    have := rad_pos B C hs; positivity
  rw [hL7]
  field_simp

private lemma qlam_ge (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    (5 / 8 : ℝ) ≤ qlam A B C := by
  have hsq := qlam_sq A B C heq hs
  have hpos := qlam_pos A B C heq hs
  by_contra h
  have hlt : qlam A B C < 5 / 8 := not_le.mp h
  have h1 : qlam A B C - 5 / 8 < 0 := by linarith
  have h2 : 0 < qlam A B C + 5 / 8 := by linarith
  have h3 : (qlam A B C - 5 / 8) * (qlam A B C + 5 / 8) < 0 :=
    mul_neg_of_neg_of_pos h1 h2
  nlinarith [hsq]

private lemma qlam_lt_one (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    qlam A B C < 1 := by
  have hsq := qlam_sq A B C heq hs
  have hpos := qlam_pos A B C heq hs
  nlinarith [sq_nonneg (qlam A B C - 1)]

private lemma qlam_mul_Lp (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    qlam A B C * dist C (pPoint A B C) = Real.sqrt 3 / 4 * dist B C := by
  unfold qlam
  have hne : dist C (pPoint A B C) ≠ 0 := ne_of_gt (Lp_pos A B C heq hs)
  field_simp [hne]

private lemma PQ_length (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    dist (pPoint A B C) (qPoint A B C) =
      dist C (pPoint A B C) - Real.sqrt 3 / 4 * dist B C := by
  have hQP : pPoint A B C - qPoint A B C =
      (1 - qlam A B C) • (pPoint A B C - C) := by
    rw [qPoint_eq]
    module
  rw [dist_eq_norm, hQP, norm_smul]
  have hpos : 0 < 1 - qlam A B C := by linarith [qlam_lt_one A B C heq hs]
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  have hnorm : ‖pPoint A B C - C‖ = dist C (pPoint A B C) := by
    rw [← dist_eq_norm, dist_comm]
  rw [hnorm, sub_mul, one_mul, qlam_mul_Lp A B C heq hs]

private lemma optimalLength_eq (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    optimalLength A B C
      = 2 * dist C (pPoint A B C) - Real.sqrt 3 / 4 * dist B C := by
  unfold optimalLength
  rw [AP_eq_Lp A B C heq hs, PQ_length A B C heq hs]
  ring

private lemma barycentric (A B C X : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (hX : X ∈ triangleRegion A B C) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      X = α • A + β • B + γ • C := by
  have hAB : A ≠ B := by
    intro h
    have h1 := heq.1
    rw [h, dist_self] at h1
    linarith
  have hAC : A ≠ C := by
    intro h
    have h1 := heq.2.symm
    rw [h, dist_self] at h1
    linarith
  have hBC : B ≠ C := by
    intro h
    rw [h, dist_self] at hs
    linarith
  have hX' : X ∈ convexHull ℝ (({A, B, C} : Finset Plane) : Set Plane) := by
    simpa [triangleRegion] using hX
  rw [Finset.mem_convexHull'] at hX'
  obtain ⟨w, hw0, hw1, hsum⟩ := hX'
  have hA0 : 0 ≤ w A := hw0 A (by simp)
  have hB0 : 0 ≤ w B := hw0 B (by simp)
  have hC0 : 0 ≤ w C := hw0 C (by simp)
  have hsum1 : w A + w B + w C = 1 := by
    have h := hw1
    rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]),
      Finset.sum_singleton] at h
    linarith
  have hsumX : w A • A + w B • B + w C • C = X := by
    have h := hsum
    rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]),
      Finset.sum_singleton] at h
    simpa [add_assoc] using h
  refine ⟨w A, w B, w C, hA0, hB0, hC0, hsum1, ?_⟩
  exact hsumX.symm

private lemma triangle_coords (A B C X : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (hX : X ∈ triangleRegion A B C) :
    ∃ t u : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |u| ≤ t ∧
      X - B = (2 * (Real.sqrt 3 / 4 * dist B C) * t) • evec A B C
              + ((dist B C / 2) * u) • fvec A C := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hXeq⟩ := barycentric A B C X heq hs hX
  have hβeq : β = 1 - α - γ := by linarith
  have hXB : X - B = α • (A - B) + γ • (C - B) := by
    rw [hXeq, hβeq]
    module
  refine ⟨α + γ, α - γ, by linarith, by linarith, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [hXB, A_sub_B A B C heq hs, C_sub_B A B C heq hs]
    module

private lemma C1_bound (r a t u : ℝ) (ha : a ^ 2 = (4 / 3) * r ^ 2)
    (ht0 : 3 / 4 ≤ t) (ht1 : t ≤ 1) (hu0 : 1 / 4 ≤ u) (hu1 : u ≤ 1) :
    (2 * r * (t - 1)) ^ 2 + (a * (u - 1)) ^ 2 ≤ r ^ 2 := by
  have h1 : (1 - t) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  have h2 : (1 - u) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
  nlinarith [ha, h1, h2]

private lemma C2_bound (r a t u : ℝ) (ha : a ^ 2 = (4 / 3) * r ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) (hu : u ^ 2 ≤ t ^ 2) :
    (2 * r * t - r) ^ 2 + (a * u) ^ 2 ≤ r ^ 2 := by
  have h3 : t * ((16 / 3) * t - 4) ≤ 0 := by
    have h4 : (16 / 3) * t - 4 ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos ht0 h4
  have hru : (4 / 3) * r ^ 2 * u ^ 2 ≤ (4 / 3) * r ^ 2 * t ^ 2 := by
    have hr2 : 0 ≤ (4 / 3) * r ^ 2 := by positivity
    nlinarith [hu]
  nlinarith [ha, h3, hru, sq_nonneg t]

private lemma C3_bound (r a t u lam : ℝ) (ha : a ^ 2 = (4 / 3) * r ^ 2)
    (hlam2 : lam ^ 2 = 3 / 7) (hlam5 : 5 / 8 ≤ lam)
    (ht0 : 3 / 4 ≤ t) (ht1 : t ≤ 1) (hu_abs : |u| ≤ t) (hu : u ≤ 1 / 4) :
    (2 * r * t - r * (2 - lam)) ^ 2 + (a * u + a * (1 - lam)) ^ 2 ≤ r ^ 2 := by
  have hu0 : -1 ≤ u := by
    have := abs_le.mp hu_abs; linarith
  have hA0 : 0 ≤ 2 * t - 2 + lam := by linarith
  have hA1 : 2 * t - 2 + lam ≤ lam := by linarith
  have hAsq : (2 * t - 2 + lam) ^ 2 ≤ lam ^ 2 := by nlinarith
  have hB0 : -lam ≤ u + 1 - lam := by linarith
  have hB1 : u + 1 - lam ≤ lam := by linarith
  have hBsq : (u + 1 - lam) ^ 2 ≤ lam ^ 2 := by nlinarith
  nlinarith [ha, hlam2, hAsq, hBsq]

private lemma Q_sub_B (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C) :
    qPoint A B C - B = ((Real.sqrt 3 / 4 * dist B C) * (2 - qlam A B C)) • evec A B C
        - ((dist B C / 2) * (1 - qlam A B C)) • fvec A C := by
  have hq := qPoint_eq A B C
  have hCB := C_sub_B A B C heq hs
  have hPB := pPoint_sub_B A B C hs
  have hsplit : qPoint A B C - B =
      (C - B) + qlam A B C • ((pPoint A B C - B) - (C - B)) := by
    rw [hq]
    module
  rw [hsplit, hCB, hPB]
  module

private lemma le_of_sq_le_sq {x r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 ≤ r ^ 2) :
    x ≤ r := by
  by_contra hle
  have hlt : r < x := lt_of_not_ge hle
  have : r ^ 2 < x ^ 2 := by nlinarith
  linarith

private lemma triangle_cover (A B C X : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (hX : X ∈ triangleRegion A B C) :
    dist X A ≤ detectorRadius A B C ∨
      dist X (pPoint A B C) ≤ detectorRadius A B C ∨
        dist X (qPoint A B C) ≤ detectorRadius A B C := by
  obtain ⟨t, u, ht0, ht1, hu, hcoord⟩ := triangle_coords A B C X heq hs hX
  set r0 : ℝ := Real.sqrt 3 / 4 * dist B C with hr0def
  set a0 : ℝ := dist B C / 2 with ha0def
  have ha : a0 ^ 2 = (4 / 3) * r0 ^ 2 := by
    rw [ha0def, hr0def]
    exact halfSide_sq B C
  have hr : 0 < r0 := by rw [hr0def]; exact rad_pos B C hs
  have hlam2 := qlam_sq A B C heq hs
  have hlam5 := qlam_ge A B C heq hs
  have hcoord' : X - B = (2 * r0 * t) • evec A B C + (a0 * u) • fvec A C := hcoord
  have hAB' : A - B = (2 * r0) • evec A B C + a0 • fvec A C := by
    have h := A_sub_B A B C heq hs
    rw [← hr0def, ← ha0def] at h
    exact h
  have hPB' : pPoint A B C - B = r0 • evec A B C := by
    have h := pPoint_sub_B A B C hs
    rw [← hr0def] at h
    exact h
  have hQB' : qPoint A B C - B = (r0 * (2 - qlam A B C)) • evec A B C
      - (a0 * (1 - qlam A B C)) • fvec A C := by
    have h := Q_sub_B A B C heq hs
    rw [← hr0def, ← ha0def] at h
    exact h
  have hAcoord : X - A = (2 * r0 * (t - 1)) • evec A B C + (a0 * (u - 1)) • fvec A C := by
    have hsplit : X - A = (X - B) - (A - B) := by abel
    rw [hsplit, hcoord', hAB']
    module
  have hPcoord : X - pPoint A B C = (2 * r0 * t - r0) • evec A B C + (a0 * u) • fvec A C := by
    have hsplit : X - pPoint A B C = (X - B) - (pPoint A B C - B) := by abel
    rw [hsplit, hcoord', hPB']
    module
  have hQcoord : X - qPoint A B C = (2 * r0 * t - r0 * (2 - qlam A B C)) • evec A B C
      + (a0 * u + a0 * (1 - qlam A B C)) • fvec A C := by
    have hsplit : X - qPoint A B C = (X - B) - (qPoint A B C - B) := by abel
    rw [hsplit, hcoord', hQB']
    module
  have hA_sq : dist X A ^ 2 = (2 * r0 * (t - 1)) ^ 2 + (a0 * (u - 1)) ^ 2 := by
    rw [dist_eq_norm, hAcoord, norm_sq_ef A B C heq hs]
  have hP_sq : dist X (pPoint A B C) ^ 2 = (2 * r0 * t - r0) ^ 2 + (a0 * u) ^ 2 := by
    rw [dist_eq_norm, hPcoord, norm_sq_ef A B C heq hs]
  have hQ_sq : dist X (qPoint A B C) ^ 2 =
      (2 * r0 * t - r0 * (2 - qlam A B C)) ^ 2
        + (a0 * u + a0 * (1 - qlam A B C)) ^ 2 := by
    rw [dist_eq_norm, hQcoord, norm_sq_ef A B C heq hs]
  have hu_le : u ≤ t := (abs_le.mp hu).2
  have hu_ge : -t ≤ u := (abs_le.mp hu).1
  have hgoal : dist X A ≤ r0 ∨ dist X (pPoint A B C) ≤ r0 ∨ dist X (qPoint A B C) ≤ r0 := by
    by_cases ht : t ≤ 3 / 4
    · right; left
      have hu2 : u ^ 2 ≤ t ^ 2 := by nlinarith [hu_le, hu_ge]
      have hbound := C2_bound r0 a0 t u ha ht0 ht hu2
      have hsq : dist X (pPoint A B C) ^ 2 ≤ r0 ^ 2 := by
        rw [hP_sq]; exact hbound
      exact le_of_sq_le_sq (le_of_lt hr) hsq
    · have ht0' : 3 / 4 ≤ t := by linarith
      by_cases hu14 : 1 / 4 ≤ u
      · left
        have hu1 : u ≤ 1 := by linarith
        have hbound := C1_bound r0 a0 t u ha ht0' ht1 hu14 hu1
        have hsq : dist X A ^ 2 ≤ r0 ^ 2 := by rw [hA_sq]; exact hbound
        exact le_of_sq_le_sq (le_of_lt hr) hsq
      · right; right
        have hu14' : u ≤ 1 / 4 := by linarith
        have hbound := C3_bound r0 a0 t u (qlam A B C) ha hlam2 hlam5 ht0' ht1 hu hu14'
        have hsq : dist X (qPoint A B C) ^ 2 ≤ r0 ^ 2 := by rw [hQ_sq]; exact hbound
        exact le_of_sq_le_sq (le_of_lt hr) hsq
  simpa [hr0def, detectorRadius] using hgoal

private lemma eq_ef_expansion {e f w : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (ho : ⟪e, f⟫ = 0) :
    w = ⟪w, e⟫ • e + ⟪w, f⟫ • f := by
  let z : Plane := w - ⟪w, e⟫ • e - ⟪w, f⟫ • f
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; norm_num at he
  have hf0 : f ≠ 0 := by intro h; rw [h, norm_zero] at hf; norm_num at hf
  have hli : LinearIndependent ℝ ![e, f] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [he0, hf0]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp
  have hspan : Submodule.span ℝ (Set.range ![e, f]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  have hze : ⟪z, e⟫ = 0 := by
    simp [z, inner_sub_left, inner_smul_left, he, ho, real_inner_comm e f]
  have hzf : ⟪z, f⟫ = 0 := by
    simp [z, inner_sub_left, inner_smul_left, hf, ho]
  have hzK : z ∈ (Submodule.span ℝ (Set.range ![e, f]))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    have hle : Submodule.span ℝ (Set.range ![e, f]) ≤ LinearMap.ker (innerSL ℝ z).toLinearMap := by
      rw [Submodule.span_le]
      rintro u ⟨i, rfl⟩
      fin_cases i <;> simp [hze, hzf]
    exact (hle hu : (innerSL ℝ z).toLinearMap u = 0)
  rw [hspan, Submodule.top_orthogonal_eq_bot] at hzK
  have hz : z = 0 := by simpa using hzK
  have hz' : w - ⟪w, e⟫ • e - ⟪w, f⟫ • f = 0 := by simpa [z] using hz
  have h1 : w - ⟪w, e⟫ • e = ⟪w, f⟫ • f := sub_eq_zero.mp hz'
  have h2 := eq_add_of_sub_eq h1
  simpa [add_comm] using h2

private lemma norm_sq_ef_gen {e f : Plane} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (ho : ⟪e, f⟫ = 0) (x y : ℝ) :
    ‖x • e + y • f‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hx : ‖x • e‖ = |x| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hy : ‖y • f‖ = |y| := by rw [norm_smul, hf, mul_one, Real.norm_eq_abs]
  rw [norm_add_sq_real, hx, hy]
  have hinner : ⟪x • e, y • f⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, ho]; ring
  rw [hinner]
  simp [sq_abs]

private lemma ellipse_scalar_core (u a v : ℝ) :
    2 * Real.sqrt (u ^ 2 + a ^ 2) ≤
      Real.sqrt (u ^ 2 + (v - a) ^ 2) + Real.sqrt (u ^ 2 + (v + a) ^ 2) := by
  set P := u ^ 2 + (v - a) ^ 2
  set Q := u ^ 2 + (v + a) ^ 2
  have hP : 0 ≤ P := by positivity
  have hQ : 0 ≤ Q := by positivity
  set p := Real.sqrt P with hpdef
  set q := Real.sqrt Q with hqdef
  have hp0 : 0 ≤ p := by rw [hpdef]; exact Real.sqrt_nonneg P
  have hq0 : 0 ≤ q := by rw [hqdef]; exact Real.sqrt_nonneg Q
  have hp2 : p ^ 2 = P := by rw [hpdef]; exact Real.sq_sqrt hP
  have hq2 : q ^ 2 = Q := by rw [hqdef]; exact Real.sq_sqrt hQ
  have hpq : p * q = Real.sqrt (P * Q) := by rw [hpdef, hqdef, Real.sqrt_mul hP]
  have hPQ : P * Q = (u ^ 2 + v ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * v ^ 2 := by ring
  have hsq : (p + q) ^ 2 =
      2 * u ^ 2 + 2 * v ^ 2 + 2 * a ^ 2
        + 2 * Real.sqrt ((u ^ 2 + v ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * v ^ 2) := by
    have h : (p + q) ^ 2 = p ^ 2 + 2 * p * q + q ^ 2 := by ring
    have hpq2 : 2 * p * q = 2 * Real.sqrt (P * Q) := by
      calc 2 * p * q = 2 * (p * q) := by ring
        _ = 2 * Real.sqrt (P * Q) := by rw [hpq]
    rw [h, hp2, hq2, hpq2, hPQ]
    ring
  have hkey : 4 * (u ^ 2 + a ^ 2) ≤ (p + q) ^ 2 := by
    rw [hsq]
    suffices h : u ^ 2 + a ^ 2 - v ^ 2 ≤
        Real.sqrt ((u ^ 2 + v ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * v ^ 2) by nlinarith
    by_cases hle : u ^ 2 + a ^ 2 - v ^ 2 ≤ 0
    · exact le_trans hle (Real.sqrt_nonneg _)
    · have hpos : 0 < u ^ 2 + a ^ 2 - v ^ 2 := lt_of_not_ge hle
      rw [← Real.sqrt_sq (le_of_lt hpos)]
      apply Real.sqrt_le_sqrt
      have hdiff : (u ^ 2 + v ^ 2 + a ^ 2) ^ 2 - 4 * a ^ 2 * v ^ 2 =
          (u ^ 2 + a ^ 2 - v ^ 2) ^ 2 + 4 * u ^ 2 * v ^ 2 := by ring
      rw [hdiff]
      nlinarith [sq_nonneg (u ^ 2 + a ^ 2 - v ^ 2),
        mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  have hpq0 : 0 ≤ p + q := by linarith
  have h2L0 : 0 ≤ 2 * Real.sqrt (u ^ 2 + a ^ 2) := by positivity
  rw [← Real.sqrt_sq h2L0, ← Real.sqrt_sq hpq0]
  apply Real.sqrt_le_sqrt
  have h2 : (2 * Real.sqrt (u ^ 2 + a ^ 2)) ^ 2 = 4 * (u ^ 2 + a ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u ^ 2 + a ^ 2)]
    norm_num
  rw [h2]
  exact hkey

private lemma ellipse_scalar (r a u v : ℝ) (hu : r ^ 2 ≤ u ^ 2) :
    2 * Real.sqrt (r ^ 2 + a ^ 2) ≤
      Real.sqrt (u ^ 2 + (v - a) ^ 2) + Real.sqrt (u ^ 2 + (v + a) ^ 2) := by
  have h : r ^ 2 + a ^ 2 ≤ u ^ 2 + a ^ 2 := by linarith
  have h1 := Real.sqrt_le_sqrt h
  exact le_trans (by linarith : 2 * Real.sqrt (r ^ 2 + a ^ 2) ≤ 2 * Real.sqrt (u ^ 2 + a ^ 2))
    (ellipse_scalar_core u a v)

private lemma frame_ellipse {O X1 X2 R e f : Plane} {r a : ℝ}
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ho : ⟪e, f⟫ = 0)
    (hX1 : X1 - O = (2 * r) • e + a • f) (hX2 : X2 - O = (2 * r) • e - a • f)
    (hR : ‖R - O‖ ≤ r) :
    2 * Real.sqrt (r ^ 2 + a ^ 2) ≤ ‖R - X1‖ + ‖R - X2‖ := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg (R - O)) hR
  have hw := eq_ef_expansion he hf ho (w := R - O)
  set u := ⟪R - O, e⟫
  set v := ⟪R - O, f⟫
  have hw' : R - O = u • e + v • f := hw
  have hw_sq : ‖R - O‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [hw', norm_sq_ef_gen he hf ho]
  have hu2 : u ^ 2 ≤ r ^ 2 := by
    have h1 : u ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg v]
    have h2 : ‖R - O‖ ^ 2 ≤ r ^ 2 := by nlinarith [hR, norm_nonneg (R - O)]
    linarith
  have hu_le : u ≤ r := by
    have h := sq_le_sq.mp hu2
    rw [abs_of_nonneg hr0] at h
    exact (abs_le.mp h).2
  set U := 2 * r - u with hUdef
  have hUge : r ≤ U := by rw [hUdef]; linarith
  have hU2 : r ^ 2 ≤ U ^ 2 := by nlinarith
  have hR1 : R - X1 = (-U) • e + (v - a) • f := by
    have hsplit : R - X1 = (R - O) - (X1 - O) := by abel
    rw [hsplit, hw', hX1, hUdef]
    module
  have hR2 : R - X2 = (-U) • e + (v + a) • f := by
    have hsplit : R - X2 = (R - O) - (X2 - O) := by abel
    rw [hsplit, hw', hX2, hUdef]
    module
  have h1 : ‖R - X1‖ = Real.sqrt (U ^ 2 + (v - a) ^ 2) := by
    rw [← abs_of_nonneg (norm_nonneg (R - X1)), ← Real.sqrt_sq_eq_abs, hR1,
      norm_sq_ef_gen he hf ho]
    ring_nf
  have h2 : ‖R - X2‖ = Real.sqrt (U ^ 2 + (v + a) ^ 2) := by
    rw [← abs_of_nonneg (norm_nonneg (R - X2)), ← Real.sqrt_sq_eq_abs, hR2,
      norm_sq_ef_gen he hf ho]
    ring_nf
  rw [h1, h2]
  exact ellipse_scalar r a U v hU2


private lemma equilateral_swap (A B C : Plane) (heq : equilateral A B C) :
    equilateral A C B := by
  unfold equilateral at *
  constructor
  · rw [dist_comm A C, ← heq.2, dist_comm]
  · rw [dist_comm C B, ← heq.1, dist_comm]

private lemma ellipse_B (A B C R : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (hR : dist R B ≤ detectorRadius A B C) :
    2 * dist C (pPoint A B C) ≤ dist R A + dist R C := by
  have hR' : ‖R - B‖ ≤ Real.sqrt 3 / 4 * dist B C := by
    have h := hR
    rw [dist_eq_norm] at h
    simpa [detectorRadius] using h
  have hframe := frame_ellipse (O := B) (X1 := A) (X2 := C)
    (e := evec A B C) (f := fvec A C) (r := Real.sqrt 3 / 4 * dist B C)
    (a := dist B C / 2)
    (evec_norm A B C heq hs) (fvec_norm A B C heq hs) (evec_orth A B C heq)
    (A_sub_B A B C heq hs) (C_sub_B A B C heq hs) hR'
  have hLp : dist C (pPoint A B C) =
      Real.sqrt ((Real.sqrt 3 / 4 * dist B C) ^ 2 + (dist B C / 2) ^ 2) := by
    rw [← abs_of_nonneg (dist_nonneg : 0 ≤ dist C (pPoint A B C)),
      ← Real.sqrt_sq_eq_abs, Lp_sq A B C heq hs]
  simpa [hLp, dist_eq_norm] using hframe

private lemma ellipse_C (A B C R : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (hR : dist R C ≤ detectorRadius A B C) :
    2 * dist C (pPoint A B C) ≤ dist R A + dist R B := by
  have heq' : equilateral A C B := equilateral_swap A B C heq
  have hs' : 0 < dist C B := by rwa [dist_comm]
  have hR' : ‖R - C‖ ≤ Real.sqrt 3 / 4 * dist C B := by
    have h := hR
    rw [dist_eq_norm] at h
    have hd : dist C B = dist B C := dist_comm C B
    simpa [detectorRadius, hd] using h
  have hframe := frame_ellipse (O := C) (X1 := A) (X2 := B)
    (e := evec A C B) (f := fvec A B) (r := Real.sqrt 3 / 4 * dist C B)
    (a := dist C B / 2)
    (evec_norm A C B heq' hs') (fvec_norm A C B heq' hs') (evec_orth A C B heq')
    (A_sub_B A C B heq' hs') (C_sub_B A C B heq' hs') hR'
  have hLp : dist C (pPoint A B C) =
      Real.sqrt ((Real.sqrt 3 / 4 * dist C B) ^ 2 + (dist C B / 2) ^ 2) := by
    have hd : dist C B = dist B C := dist_comm C B
    rw [← abs_of_nonneg (dist_nonneg : 0 ≤ dist C (pPoint A B C)),
      ← Real.sqrt_sq_eq_abs, Lp_sq A B C heq hs, hd]
  simpa [hLp, dist_eq_norm] using hframe

private noncomputable def seg1 (A B C : Plane) (t : ℝ) : Plane :=
  A + (2 * t) • (pPoint A B C - A)

private noncomputable def seg2 (A B C : Plane) (t : ℝ) : Plane :=
  pPoint A B C + (2 * t - 1) • (qPoint A B C - pPoint A B C)

private lemma optimalPath_eq_seg (A B C : Plane) (t : ℝ) :
    optimalPath A B C t = if t ≤ (1 / 2 : ℝ) then seg1 A B C t else seg2 A B C t := rfl

private lemma continuous_seg1 (A B C : Plane) : Continuous (seg1 A B C) := by
  unfold seg1
  fun_prop

private lemma continuous_seg2 (A B C : Plane) : Continuous (seg2 A B C) := by
  unfold seg2
  fun_prop

private lemma continuous_optimalPath (A B C : Plane) : Continuous (optimalPath A B C) := by
  rw [show optimalPath A B C =
      fun t : ℝ => if t ≤ (1 / 2 : ℝ) then seg1 A B C t else seg2 A B C t from rfl]
  apply continuous_if_le continuous_id continuous_const
    (continuous_seg1 A B C).continuousOn (continuous_seg2 A B C).continuousOn
  intro t ht
  have ht' : t = 1 / 2 := ht
  rw [ht']
  simp [seg1, seg2]

private lemma optimalPath_zero (A B C : Plane) : optimalPath A B C 0 = A := by
  rw [optimalPath_eq_seg]
  simp [seg1]

private lemma optimalPath_half (A B C : Plane) :
    optimalPath A B C (1 / 2) = pPoint A B C := by
  rw [optimalPath_eq_seg]
  simp [seg1]

private lemma optimalPath_one (A B C : Plane) : optimalPath A B C 1 = qPoint A B C := by
  rw [optimalPath_eq_seg, ite_eq_right (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
  unfold seg2
  module

private lemma eVariationOn_segment (X Y : Plane) {c d : ℝ} (hcd : c < d) :
    eVariationOn (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X)) (Icc c d) = edist Y X := by
  have hdc : 0 < d - c := by linarith
  have hdcne : d - c ≠ 0 := ne_of_gt hdc
  have hfc : (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X)) c = X := by simp
  have hfd : (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X)) d = Y := by
    simp only [div_self hdcne, one_smul, add_sub_cancel]
  apply le_antisymm
  · let K : NNReal := ⟨‖Y - X‖ / (d - c), by positivity⟩
    have hlip : LipschitzOnWith K (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X))
        (Icc c d) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro t ht s hs
      have hdist : dist (X + ((t - c) / (d - c)) • (Y - X))
            (X + ((s - c) / (d - c)) • (Y - X))
          = |(t - s) / (d - c)| * ‖Y - X‖ := by
        rw [dist_eq_norm]
        have hsub : (X + ((t - c) / (d - c)) • (Y - X))
              - (X + ((s - c) / (d - c)) • (Y - X))
            = ((t - s) / (d - c)) • (Y - X) := by
          have hcoef : (t - c) / (d - c) - (s - c) / (d - c) = (t - s) / (d - c) := by
            field_simp
            ring
          rw [← hcoef]
          module
        rw [hsub, norm_smul, Real.norm_eq_abs]
      rw [hdist, Real.dist_eq]
      have hK : (K : ℝ) = ‖Y - X‖ / (d - c) := rfl
      rw [hK]
      have habs : |(t - s) / (d - c)| = |t - s| / (d - c) := by
        rw [abs_div, abs_of_pos hdc]
      rw [habs]
      have h1 : |t - s| / (d - c) * ‖Y - X‖ = ‖Y - X‖ / (d - c) * |t - s| := by ring
      rw [h1]
    have hvar := hlip.comp_eVariationOn_le (g := id) (s := Icc c d) (by intro x hx; exact hx)
    have hvar' : eVariationOn (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X)) (Icc c d)
        ≤ (K : ENNReal) * ENNReal.ofReal (d - c) := by
      simpa using hvar
    refine le_trans hvar' ?_
    have hK : (K : ENNReal) = ENNReal.ofReal (‖Y - X‖ / (d - c)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    rw [hK, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ‖Y - X‖ / (d - c))]
    have heq : ‖Y - X‖ / (d - c) * (d - c) = ‖Y - X‖ := by
      field_simp
    rw [heq, edist_dist, dist_eq_norm]
  · have h := eVariationOn.edist_le (fun t : ℝ => X + ((t - c) / (d - c)) • (Y - X))
      (s := Icc c d) (x := c) (y := d) ⟨le_rfl, le_of_lt hcd⟩ ⟨le_of_lt hcd, le_rfl⟩
    have hc' : X + ((c - c) / (d - c)) • (Y - X) = X := by simp
    have hd' : X + ((d - c) / (d - c)) • (Y - X) = Y := by
      rw [div_self hdcne, one_smul, add_sub_cancel]
    rw [hc', hd', edist_comm] at h
    exact h

private lemma eVariationOn_seg1 (A B C : Plane) :
    eVariationOn (seg1 A B C) (Icc 0 (1 / 2)) = edist (pPoint A B C) A := by
  have h := eVariationOn_segment A (pPoint A B C) (c := 0) (d := 1 / 2) (by norm_num)
  have hfun : Set.EqOn (seg1 A B C)
      (fun t : ℝ => A + ((t - 0) / ((1 / 2 : ℝ) - 0)) • (pPoint A B C - A))
      (Icc 0 (1 / 2)) := by
    intro t ht
    unfold seg1
    congr 1
    field_simp
    ring_nf
  rw [eVariationOn.congr hfun]
  exact h

private lemma eVariationOn_seg2 (A B C : Plane) :
    eVariationOn (seg2 A B C) (Icc (1 / 2) 1) = edist (qPoint A B C) (pPoint A B C) := by
  have h := eVariationOn_segment (pPoint A B C) (qPoint A B C) (c := 1 / 2) (d := 1) (by norm_num)
  have hfun : Set.EqOn (seg2 A B C)
      (fun t : ℝ => pPoint A B C + ((t - 1 / 2) / ((1 : ℝ) - 1 / 2)) •
        (qPoint A B C - pPoint A B C))
      (Icc (1 / 2) 1) := by
    intro t ht
    unfold seg2
    congr 1
    field_simp
    ring_nf
  rw [eVariationOn.congr hfun]
  exact h

private lemma pathLength_optimalPath (A B C : Plane) :
    pathLength (optimalPath A B C) = ENNReal.ofReal (optimalLength A B C) := by
  have hsplit : eVariationOn (optimalPath A B C) (Icc 0 (1 / 2))
      + eVariationOn (optimalPath A B C) (Icc (1 / 2) 1)
      = eVariationOn (optimalPath A B C) (Icc 0 1) := by
    have h := eVariationOn.Icc_add_Icc (f := optimalPath A B C) (s := Set.univ)
      (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (Set.mem_univ _)
    simpa using h
  have hleft : Set.EqOn (optimalPath A B C) (seg1 A B C) (Icc 0 (1 / 2)) := by
    intro t ht
    rw [optimalPath_eq_seg, ite_eq_left ht.2]
  have hright : Set.EqOn (optimalPath A B C) (seg2 A B C) (Icc (1 / 2) 1) := by
    intro t ht
    rw [optimalPath_eq_seg]
    by_cases h : t ≤ 1 / 2
    · have ht' : t = 1 / 2 := le_antisymm h ht.1
      subst ht'
      rw [ite_eq_left (le_refl (1 / 2 : ℝ))]
      simp [seg1, seg2]
    · rw [ite_eq_right h]
  rw [pathLength]
  rw [← hsplit]
  rw [eVariationOn.congr hleft, eVariationOn.congr hright]
  rw [eVariationOn_seg1, eVariationOn_seg2]
  rw [optimalLength]
  rw [edist_dist, edist_dist]
  rw [← ENNReal.ofReal_add (dist_nonneg : 0 ≤ dist (pPoint A B C) A)
    (dist_nonneg : 0 ≤ dist (qPoint A B C) (pPoint A B C))]
  congr 1
  rw [dist_comm (pPoint A B C) A, dist_comm (qPoint A B C) (pPoint A B C)]

private lemma edist_sum_le_eVariationOn (γ : ℝ → Plane) {a b : ℝ}
    (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    edist (γ 0) (γ a) + edist (γ a) (γ b) ≤ eVariationOn γ (Icc 0 1) := by
  have h1 : edist (γ 0) (γ a) ≤ eVariationOn γ (Icc 0 a) :=
    eVariationOn.edist_le γ (s := Icc 0 a) (x := 0) (y := a) ⟨le_rfl, h0a⟩ ⟨h0a, le_rfl⟩
  have h2 : edist (γ a) (γ b) ≤ eVariationOn γ (Icc a b) :=
    eVariationOn.edist_le γ (s := Icc a b) (x := a) (y := b) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hsplit : eVariationOn γ (Icc 0 a) + eVariationOn γ (Icc a b) =
      eVariationOn γ (Icc 0 b) := by
    have h := eVariationOn.Icc_add_Icc (f := γ) (s := Set.univ) (a := 0) (b := a) (c := b)
      (by linarith) hab (Set.mem_univ _)
    simpa using h
  have hmono : eVariationOn γ (Icc 0 b) ≤ eVariationOn γ (Icc 0 1) :=
    eVariationOn.mono γ (t := Icc 0 b) (s := Icc 0 1)
      (by intro x hx; exact ⟨hx.1, hx.2.trans hb1⟩)
  calc edist (γ 0) (γ a) + edist (γ a) (γ b)
      ≤ eVariationOn γ (Icc 0 a) + eVariationOn γ (Icc a b) := add_le_add h1 h2
    _ = eVariationOn γ (Icc 0 b) := hsplit
    _ ≤ eVariationOn γ (Icc 0 1) := hmono

private lemma ofReal_optimal_le_variation (A B C : Plane) (heq : equilateral A B C)
    (hs : 0 < dist B C) (γ : ℝ → Plane) (hγ0 : γ 0 = A) {a b : ℝ}
    (h0a : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hsum : 2 * dist C (pPoint A B C) - detectorRadius A B C ≤
      dist A (γ a) + dist (γ a) (γ b)) :
    ENNReal.ofReal (optimalLength A B C) ≤ eVariationOn γ (Icc 0 1) := by
  have hvar := edist_sum_le_eVariationOn γ h0a hab hb1
  have h1 : ENNReal.ofReal (2 * dist C (pPoint A B C) - detectorRadius A B C)
      ≤ ENNReal.ofReal (dist A (γ a) + dist (γ a) (γ b)) := ENNReal.ofReal_le_ofReal hsum
  have h2 : ENNReal.ofReal (dist A (γ a) + dist (γ a) (γ b))
      = edist (γ 0) (γ a) + edist (γ a) (γ b) := by
    rw [hγ0, edist_dist, edist_dist,
      ← ENNReal.ofReal_add (dist_nonneg : 0 ≤ dist A (γ a))
        (dist_nonneg : 0 ≤ dist (γ a) (γ b))]
  have h3 : ENNReal.ofReal (optimalLength A B C)
      = ENNReal.ofReal (2 * dist C (pPoint A B C) - detectorRadius A B C) := by
    rw [optimalLength_eq A B C heq hs]
    rfl
  calc ENNReal.ofReal (optimalLength A B C)
      = ENNReal.ofReal (2 * dist C (pPoint A B C) - detectorRadius A B C) := h3
    _ ≤ ENNReal.ofReal (dist A (γ a) + dist (γ a) (γ b)) := h1
    _ = edist (γ 0) (γ a) + edist (γ a) (γ b) := h2
    _ ≤ eVariationOn γ (Icc 0 1) := hvar

private lemma optimality_lower (A B C : Plane) (heq : equilateral A B C) (hs : 0 < dist B C)
    (γ : ℝ → Plane) (hγ : isCoveringPath A B C γ) :
    ENNReal.ofReal (optimalLength A B C) ≤ pathLength γ := by
  obtain ⟨hcont, hγ0, hcover⟩ := hγ
  have hBmem : B ∈ triangleRegion A B C :=
    subset_convexHull ℝ ({A, B, C} : Set Plane) (by simp)
  have hCmem : C ∈ triangleRegion A B C :=
    subset_convexHull ℝ ({A, B, C} : Set Plane) (by simp)
  obtain ⟨tB, htB, hdB⟩ := hcover B hBmem
  obtain ⟨tC, htC, hdC⟩ := hcover C hCmem
  by_cases hle : tB ≤ tC
  · have hRdist : dist (γ tB) B ≤ detectorRadius A B C := by
      rw [dist_comm]; exact hdB
    have hell : 2 * dist C (pPoint A B C) ≤ dist (γ tB) A + dist (γ tB) C :=
      ellipse_B A B C (γ tB) heq hs hRdist
    have htri : dist (γ tB) C ≤ dist (γ tB) (γ tC) + dist (γ tC) C :=
      dist_triangle (γ tB) (γ tC) C
    have hTC : dist (γ tC) C ≤ detectorRadius A B C := by
      rw [dist_comm]; exact hdC
    have hsum : 2 * dist C (pPoint A B C) - detectorRadius A B C ≤
        dist A (γ tB) + dist (γ tB) (γ tC) := by
      rw [dist_comm A (γ tB)]
      linarith
    have := ofReal_optimal_le_variation A B C heq hs γ hγ0 htB.1 hle htC.2 hsum
    simpa [pathLength] using this
  · have hlt : tC < tB := lt_of_not_ge hle
    have hRdist : dist (γ tC) C ≤ detectorRadius A B C := by
      rw [dist_comm]; exact hdC
    have hell : 2 * dist C (pPoint A B C) ≤ dist (γ tC) A + dist (γ tC) B :=
      ellipse_C A B C (γ tC) heq hs hRdist
    have htri : dist (γ tC) B ≤ dist (γ tC) (γ tB) + dist (γ tB) B :=
      dist_triangle (γ tC) (γ tB) B
    have hTB : dist (γ tB) B ≤ detectorRadius A B C := by
      rw [dist_comm]; exact hdB
    have hsum : 2 * dist C (pPoint A B C) - detectorRadius A B C ≤
        dist A (γ tC) + dist (γ tC) (γ tB) := by
      rw [dist_comm A (γ tC)]
      linarith
    have := ofReal_optimal_le_variation A B C heq hs γ hγ0 htC.1 (le_of_lt hlt) htB.2 hsum
    simpa [pathLength] using this

private lemma main_proof (A B C : Plane) (heq : equilateral A B C) (hd : 0 < dist A B) :
    isCoveringPath A B C (optimalPath A B C) ∧
      pathLength (optimalPath A B C) = ENNReal.ofReal (optimalLength A B C) ∧
        ∀ γ : ℝ → Plane, isCoveringPath A B C γ →
          ENNReal.ofReal (optimalLength A B C) ≤ pathLength γ := by
  have hs : 0 < dist B C := by rw [← heq.1]; exact hd
  refine ⟨?_, pathLength_optimalPath A B C, ?_⟩
  · refine ⟨continuous_optimalPath A B C, optimalPath_zero A B C, ?_⟩
    intro X hX
    rcases triangle_cover A B C X heq hs hX with hA | hP | hQ
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by simpa [optimalPath_zero A B C] using hA⟩
    · have hhalf : optimalPath A B C (1 / 2) = pPoint A B C := optimalPath_half A B C
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by rw [hhalf]; exact hP⟩
    · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [optimalPath_one A B C] using hQ⟩
  · intro γ hγ
    exact optimality_lower A B C heq hs γ hγ

/-- Complete proof of IMO 1973 Problem 4, assembling the covering path
admissibility, its total-variation length, and the optimality lower bound. -/
public theorem imo_1973_p4 : statement := by
  intro A B C heq hd
  exact main_proof A B C heq hd

end Imo1973P4
