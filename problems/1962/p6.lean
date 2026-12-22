/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1962/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1962P6` -> `Imo1962P6`; `public theorem main`
-> `public theorem imo_1962_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

namespace Imo1962P6

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `I` is strictly inside the triangle `ABC`. -/
@[expose] public def insideTriangle (I A B C : Plane) : Prop :=
  (0 < cross (B - A) (C - A) ∧
      0 < cross (B - A) (I - A) ∧
        0 < cross (C - B) (I - B) ∧
          0 < cross (A - C) (I - C)) ∨
    (cross (B - A) (C - A) < 0 ∧
      cross (B - A) (I - A) < 0 ∧
        cross (C - B) (I - B) < 0 ∧
          cross (A - C) (I - C) < 0)

/-- The distance from `P` to the line through `X` and `Y`. -/
@[expose] public noncomputable def distToLine (P X Y : Plane) : ℝ :=
  |cross (Y - X) (P - X)| / ‖Y - X‖

/-- The triangle `ABC` is non-degenerate and isosceles: at least two of its
three side lengths are equal. -/
@[expose] public def isosceles (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    (dist A B = dist A C ∨ dist A B = dist B C ∨ dist A C = dist B C)

/-- `O` is the circumcentre of `ABC`: it is equidistant from the three
vertices. -/
@[expose] public def isCircumcenter (O A B C : Plane) : Prop :=
  dist O A = dist O B ∧ dist O B = dist O C

/-- `I` is the incentre of the non-degenerate triangle `ABC`: it lies strictly
inside the triangle and is equidistant from the three side lines. -/
@[expose] public noncomputable def isIncenter (I A B C : Plane) : Prop :=
  noncollinear A B C ∧ insideTriangle I A B C ∧
    distToLine I A B = distToLine I B C ∧
      distToLine I B C = distToLine I C A

/-- Complete statement of IMO 1962 Problem 6.

For every isosceles triangle `ABC` with circumcentre `O` and incentre `I`, let
`r = OA` be its circumradius and `ρ = dist(I, AB)` its inradius. Then the
distance `d = OI` between the two centres satisfies
`d = √(r(r - 2ρ))`. The statement quantifies over all isosceles triangles and
over all points satisfying the circumcentre and incentre predicates, so it is
not restricted to a coordinate normalization. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C O I : Plane,
    isosceles A B C →
      isCircumcenter O A B C →
        isIncenter I A B C →
          dist O I =
            Real.sqrt (dist O A * (dist O A - 2 * distToLine I A B))

private lemma dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma distToLine_symm (P X Y : Plane) :
    distToLine P X Y = distToLine P Y X := by
  unfold distToLine cross
  have h1 : (X - Y) 0 * (P - Y) 1 - (X - Y) 1 * (P - Y) 0 =
      -((Y - X) 0 * (P - X) 1 - (Y - X) 1 * (P - X) 0) := by
    simp only [PiLp.sub_apply]
    ring
  rw [h1, abs_neg, norm_sub_rev]

private lemma noncollinear_swap_left (A B C : Plane) :
    noncollinear A B C → noncollinear B A C := by
  unfold noncollinear cross
  have h : (A - B) 0 * (C - B) 1 - (A - B) 1 * (C - B) 0 =
      -((B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0) := by
    simp only [PiLp.sub_apply]
    ring
  rw [h]
  exact neg_ne_zero.mpr

private lemma noncollinear_cycle (A B C : Plane) :
    noncollinear A B C → noncollinear C A B := by
  unfold noncollinear cross
  have h : (A - C) 0 * (B - C) 1 - (A - C) 1 * (B - C) 0 =
      (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 := by
    simp only [PiLp.sub_apply]
    ring
  rw [h]
  exact id

private lemma insideTriangle_swap_left (I A B C : Plane) :
    insideTriangle I A B C → insideTriangle I B A C := by
  unfold insideTriangle cross
  have h1 : (A - B) 0 * (C - B) 1 - (A - B) 1 * (C - B) 0 =
      -((B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0) := by
    simp only [PiLp.sub_apply]; ring
  have h2 : (A - B) 0 * (I - B) 1 - (A - B) 1 * (I - B) 0 =
      -((B - A) 0 * (I - A) 1 - (B - A) 1 * (I - A) 0) := by
    simp only [PiLp.sub_apply]; ring
  have h3 : (C - A) 0 * (I - A) 1 - (C - A) 1 * (I - A) 0 =
      -((A - C) 0 * (I - C) 1 - (A - C) 1 * (I - C) 0) := by
    simp only [PiLp.sub_apply]; ring
  have h4 : (B - C) 0 * (I - C) 1 - (B - C) 1 * (I - C) 0 =
      -((C - B) 0 * (I - B) 1 - (C - B) 1 * (I - B) 0) := by
    simp only [PiLp.sub_apply]; ring
  rw [h1, h2, h3, h4]
  rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
  · right; exact ⟨neg_lt_zero.mpr a, neg_lt_zero.mpr b, neg_lt_zero.mpr d, neg_lt_zero.mpr c⟩
  · left; exact ⟨neg_pos.mpr a, neg_pos.mpr b, neg_pos.mpr d, neg_pos.mpr c⟩

private lemma insideTriangle_cycle (I A B C : Plane) :
    insideTriangle I A B C → insideTriangle I C A B := by
  unfold insideTriangle cross
  have h1 : (A - C) 0 * (B - C) 1 - (A - C) 1 * (B - C) 0 =
      (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 := by
    simp only [PiLp.sub_apply]; ring
  rw [h1]
  rintro (⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
  · left; exact ⟨a, d, b, c⟩
  · right; exact ⟨a, d, b, c⟩

private lemma isCircumcenter_swap_left (O A B C : Plane) :
    isCircumcenter O A B C → isCircumcenter O B A C := by
  rintro ⟨h1, h2⟩
  exact ⟨h1.symm, h1.trans h2⟩

private lemma isCircumcenter_cycle (O A B C : Plane) :
    isCircumcenter O A B C → isCircumcenter O C A B := by
  rintro ⟨h1, h2⟩
  exact ⟨h2.symm.trans h1.symm, h1⟩

private lemma isIncenter_swap_left (I A B C : Plane) :
    isIncenter I A B C → isIncenter I B A C := by
  rintro ⟨hnc, hin, h1, h2⟩
  refine ⟨noncollinear_swap_left A B C hnc, insideTriangle_swap_left I A B C hin, ?_, ?_⟩
  · rw [distToLine_symm I B A, distToLine_symm I A C]
    exact h1.trans h2
  · rw [distToLine_symm I A C, distToLine_symm I C B]
    exact h2.symm

private lemma isIncenter_cycle (I A B C : Plane) :
    isIncenter I A B C → isIncenter I C A B := by
  rintro ⟨hnc, hin, h1, h2⟩
  exact ⟨noncollinear_cycle A B C hnc, insideTriangle_cycle I A B C hin,
    (h1.trans h2).symm, h1⟩

private lemma eq_proj_of_cross_zero {v0 v1 w0 w1 : ℝ} (hv : v0 ^ 2 + v1 ^ 2 ≠ 0)
    (hcr : v0 * w1 - v1 * w0 = 0) :
    w0 = ((w0 * v0 + w1 * v1) / (v0 ^ 2 + v1 ^ 2)) * v0 ∧
      w1 = ((w0 * v0 + w1 * v1) / (v0 ^ 2 + v1 ^ 2)) * v1 := by
  constructor
  · field_simp; linear_combination -v1 * hcr
  · field_simp; linear_combination v0 * hcr

private lemma pos_of_mul_same_sign {x y : ℝ}
    (h : (0 < 2 * x ∧ 0 < 2 * (y * x)) ∨ (2 * x < 0 ∧ 2 * (y * x) < 0)) : 0 < y := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have hx : 0 < x := by linarith
    have hyx : 0 < y * x := by linarith
    exact (mul_pos_iff_of_pos_right hx).mp hyx
  · have hx : x < 0 := by linarith
    have hyx : y * x < 0 := by linarith
    exact pos_of_mul_neg_left hyx (le_of_lt hx)

private lemma sq_sum_smul {α β v0 v1 : ℝ} :
    (α * v0 - β * v0) ^ 2 + (α * v1 - β * v1) ^ 2 = (α - β) ^ 2 * (v0 ^ 2 + v1 ^ 2) := by
  ring

private lemma solve_beta {a h l β : ℝ} (hh : h ≠ 0) (hl : l ≠ 0) (hal : a + l ≠ 0)
    (h_eq : (1 - β) * a * h / l = β * h) : β = a / (a + l) := by
  have h1 : (1 - β) * a * h = β * h * l := (div_eq_iff hl).mp h_eq
  have h2 : (1 - β) * a = β * l := mul_right_cancel₀ hh (by linarith)
  exact eq_div_of_mul_eq hal (by linarith)

private lemma lt_one_of_sub_mul_same_sign {x y : ℝ}
    (h : (0 < 2 * x ∧ 0 < (1 - y) * x) ∨ (2 * x < 0 ∧ (1 - y) * x < 0)) : y < 1 := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have : 0 < 1 - y := (mul_pos_iff_of_pos_right (by linarith)).mp h1
    linarith
  · have : 0 < 1 - y := pos_of_mul_neg_left h1 (le_of_lt (by linarith))
    linarith

private lemma euler_isosceles_alg {a h l : ℝ} (hh : h ≠ 0) (hal : a + l ≠ 0)
    (hl : l ^ 2 = a ^ 2 + h ^ 2) :
    ((h ^ 2 - a ^ 2) / (2 * h ^ 2) - a / (a + l)) ^ 2 * h ^ 2 =
      (l ^ 2 / (2 * h)) * (l ^ 2 / (2 * h) - 2 * (a * h / (a + l))) := by
  have h2_eq : h ^ 2 = l ^ 2 - a ^ 2 := by linarith
  have hnum1 : (h ^ 2 - a ^ 2) * (a + l) - 2 * a * h ^ 2 = l * (a + l) * (l - 2 * a) := by
    rw [h2_eq]; ring
  have hnum2 : l ^ 2 * (a + l) - 4 * a * h ^ 2 = (a + l) * (l - 2 * a) ^ 2 := by
    rw [h2_eq]; ring
  have hLHS : ((h ^ 2 - a ^ 2) / (2 * h ^ 2) - a / (a + l)) ^ 2 * h ^ 2 =
      l ^ 2 * (l - 2 * a) ^ 2 / (4 * h ^ 2) := by
    calc ((h ^ 2 - a ^ 2) / (2 * h ^ 2) - a / (a + l)) ^ 2 * h ^ 2
        = (((h ^ 2 - a ^ 2) * (a + l) - 2 * a * h ^ 2) / (2 * h ^ 2 * (a + l))) ^ 2 * h ^ 2 := by
          field_simp
      _ = (l * (a + l) * (l - 2 * a) / (2 * h ^ 2 * (a + l))) ^ 2 * h ^ 2 := by
          rw [hnum1]
      _ = l ^ 2 * (l - 2 * a) ^ 2 / (4 * h ^ 2) := by
          field_simp; ring
  have hRHS : (l ^ 2 / (2 * h)) * (l ^ 2 / (2 * h) - 2 * (a * h / (a + l))) =
      l ^ 2 * (l - 2 * a) ^ 2 / (4 * h ^ 2) := by
    calc (l ^ 2 / (2 * h)) * (l ^ 2 / (2 * h) - 2 * (a * h / (a + l)))
        = (l ^ 2 / (2 * h)) * ((l ^ 2 * (a + l) - 4 * a * h ^ 2) / (2 * h * (a + l))) := by
          field_simp; ring
      _ = (l ^ 2 / (2 * h)) * ((a + l) * (l - 2 * a) ^ 2 / (2 * h * (a + l))) := by
          rw [hnum2]
      _ = l ^ 2 * (l - 2 * a) ^ 2 / (4 * h ^ 2) := by
          field_simp; ring
  rw [hLHS, hRHS]

private lemma main_symm (A B C O I : Plane)
    (hABAC : dist A B = dist A C)
    (hnc : noncollinear A B C)
    (hO : isCircumcenter O A B C)
    (hI : isIncenter I A B C) :
    dist O I = Real.sqrt (dist O A * (dist O A - 2 * distToLine I A B)) := by
  set u0 : ℝ := (C 0 - B 0) / 2
  set u1 : ℝ := (C 1 - B 1) / 2
  set v0 : ℝ := A 0 - (B 0 + C 0) / 2
  set v1 : ℝ := A 1 - (B 1 + C 1) / 2
  have hABAC_sq : dist A B ^ 2 = dist A C ^ 2 := by rw [hABAC]
  rw [dist_sq_eq, dist_sq_eq] at hABAC_sq
  have huv_orth : u0 * v0 + u1 * v1 = 0 := by
    have : 4 * (u0 * v0 + u1 * v1) =
        ((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2) - ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) := by
      dsimp [u0, u1, v0, v1]; ring
    linarith
  set cr : ℝ := u0 * v1 - u1 * v0
  have hcr_ne : cr ≠ 0 := by
    intro h0
    apply hnc
    unfold cross
    have hcr_eq : (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 = 2 * cr := by
      simp only [PiLp.sub_apply]
      dsimp [cr, u0, u1, v0, v1]
      ring
    rw [hcr_eq, h0, mul_zero]
  set a2 : ℝ := u0 ^ 2 + u1 ^ 2
  set h2 : ℝ := v0 ^ 2 + v1 ^ 2
  have ha2h2 : a2 * h2 = cr ^ 2 := by
    have hcalc : a2 * h2 = cr ^ 2 + (u0 * v0 + u1 * v1) ^ 2 := by
      dsimp [a2, h2, cr]; ring
    rw [hcalc, huv_orth]; ring
  have ha2h2_pos : 0 < a2 * h2 := by
    rw [ha2h2]
    exact sq_pos_of_ne_zero hcr_ne
  have ha2_nonneg : 0 ≤ a2 := by dsimp [a2]; positivity
  have hh2_nonneg : 0 ≤ h2 := by dsimp [h2]; positivity
  have ha2_pos : 0 < a2 := by
    rcases eq_or_lt_of_le ha2_nonneg with h0 | hpos
    · rw [← h0, zero_mul] at ha2h2_pos; exact absurd ha2h2_pos (lt_irrefl 0)
    · exact hpos
  have hh2_pos : 0 < h2 := by
    rcases eq_or_lt_of_le hh2_nonneg with h0 | hpos
    · rw [← h0, mul_zero] at ha2h2_pos; exact absurd ha2h2_pos (lt_irrefl 0)
    · exact hpos
  set a : ℝ := Real.sqrt a2
  set h : ℝ := Real.sqrt h2
  set l : ℝ := dist A B
  have ha_pos : 0 < a := Real.sqrt_pos.mpr ha2_pos
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hh2_pos
  have ha_sq : a ^ 2 = a2 := Real.sq_sqrt ha2_nonneg
  have hh_sq : h ^ 2 = h2 := Real.sq_sqrt hh2_nonneg
  have hl_sq : l ^ 2 = a ^ 2 + h ^ 2 := by
    have hl_def : l ^ 2 = (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 := by
      dsimp [l]; exact dist_sq_eq A B
    have hcalc : (A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 =
        a2 + h2 + 2 * (u0 * v0 + u1 * v1) := by
      dsimp [a2, h2, u0, u1, v0, v1]; ring
    rw [hl_def, hcalc, huv_orth, ha_sq, hh_sq]; ring
  have hl_pos : 0 < l := by
    have hl_sq_pos : 0 < l ^ 2 := by rw [hl_sq]; positivity
    exact lt_of_le_of_ne dist_nonneg (fun h0 => by rw [← h0] at hl_sq_pos; norm_num at hl_sq_pos)
  -- Coordinates of O relative to midpoint M
  set o0 : ℝ := O 0 - (B 0 + C 0) / 2
  set o1 : ℝ := O 1 - (B 1 + C 1) / 2
  have ho_orth : o0 * u0 + o1 * u1 = 0 := by
    have hOBOC : dist O B ^ 2 = dist O C ^ 2 := by rw [hO.2]
    rw [dist_sq_eq, dist_sq_eq] at hOBOC
    have : 4 * (o0 * u0 + o1 * u1) =
        ((O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2) - ((O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2) := by
      dsimp [o0, o1, u0, u1]; ring
    linarith
  set α : ℝ := (o0 * v0 + o1 * v1) / h2
  have hocr : o0 * v1 - o1 * v0 = 0 := by
    have h_u0 : u0 * (o0 * v1 - o1 * v0) = 0 := by
      have : u0 * (o0 * v1 - o1 * v0) =
          v1 * (o0 * u0 + o1 * u1) - o1 * (u0 * v0 + u1 * v1) := by ring
      rw [this, ho_orth, huv_orth]; ring
    have h_u1 : u1 * (o0 * v1 - o1 * v0) = 0 := by
      have : u1 * (o0 * v1 - o1 * v0) =
          -v0 * (o0 * u0 + o1 * u1) + o0 * (u0 * v0 + u1 * v1) := by ring
      rw [this, ho_orth, huv_orth]; ring
    have h_a2 : a2 * (o0 * v1 - o1 * v0) = 0 := by
      dsimp [a2]
      calc (u0 ^ 2 + u1 ^ 2) * (o0 * v1 - o1 * v0)
          = u0 * (u0 * (o0 * v1 - o1 * v0)) + u1 * (u1 * (o0 * v1 - o1 * v0)) := by ring
        _ = 0 := by rw [h_u0, h_u1]; ring
    exact (mul_eq_zero.mp h_a2).resolve_left (ne_of_gt ha2_pos)
  obtain ⟨ho0, ho1⟩ := eq_proj_of_cross_zero (ne_of_gt hh2_pos) (by linarith [hocr] : v0 * o1 - v1 * o0 = 0)
  change o0 = α * v0 at ho0
  change o1 = α * v1 at ho1
  have hα_val : α = (h2 - a2) / (2 * h2) := by
    have hOAOB : dist O A ^ 2 = dist O B ^ 2 := by rw [hO.1]
    rw [dist_sq_eq, dist_sq_eq] at hOAOB
    have hOA_expr : (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 = (α - 1) ^ 2 * h2 := by
      have : (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 =
          (o0 - v0) ^ 2 + (o1 - v1) ^ 2 := by dsimp [o0, o1, v0, v1]; ring
      rw [this, ho0, ho1]
      dsimp [h2]; ring
    have hOB_expr : (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 = α ^ 2 * h2 + a2 := by
      have : (O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2 =
          (o0 + u0) ^ 2 + (o1 + u1) ^ 2 := by dsimp [o0, o1, u0, u1]; ring
      rw [this, ho0, ho1]
      dsimp [a2, h2]
      calc (α * v0 + u0) ^ 2 + (α * v1 + u1) ^ 2
          = α ^ 2 * (v0 ^ 2 + v1 ^ 2) + (u0 ^ 2 + u1 ^ 2) + 2 * α * (u0 * v0 + u1 * v1) := by ring
        _ = α ^ 2 * (v0 ^ 2 + v1 ^ 2) + (u0 ^ 2 + u1 ^ 2) := by rw [huv_orth]; ring
    rw [hOA_expr, hOB_expr] at hOAOB
    have hh2_ne : h2 ≠ 0 := ne_of_gt hh2_pos
    field_simp
    linarith
  have hOA_val : dist O A = l ^ 2 / (2 * h) := by
    have hOA_sq : dist O A ^ 2 = (l ^ 2 / (2 * h)) ^ 2 := by
      rw [dist_sq_eq]
      have : (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 = (α - 1) ^ 2 * h2 := by
        have : (O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 =
            (o0 - v0) ^ 2 + (o1 - v1) ^ 2 := by dsimp [o0, o1, v0, v1]; ring
        rw [this, ho0, ho1]
        dsimp [h2]; ring
      rw [this, hα_val, ← hh_sq, ← ha_sq, hl_sq]
      have hh_ne : h ≠ 0 := ne_of_gt hh_pos
      field_simp; ring
    have h_rhs_nonneg : 0 ≤ l ^ 2 / (2 * h) := by positivity
    rw [← Real.sqrt_sq dist_nonneg, hOA_sq, Real.sqrt_sq h_rhs_nonneg]
  -- Coordinates of I relative to midpoint M
  set w0 : ℝ := I 0 - (B 0 + C 0) / 2
  set w1 : ℝ := I 1 - (B 1 + C 1) / 2
  have hcr_AB_IA : cross (B - A) (I - A) =
      (u0 * v1 - u1 * v0) - (v0 * w1 - v1 * w0) - (u0 * w1 - u1 * w0) := by
    unfold cross
    simp only [PiLp.sub_apply]
    dsimp [u0, u1, v0, v1, w0, w1]
    ring
  have hcr_AC_IC : cross (A - C) (I - C) =
      (u0 * v1 - u1 * v0) + (v0 * w1 - v1 * w0) - (u0 * w1 - u1 * w0) := by
    unfold cross
    simp only [PiLp.sub_apply]
    dsimp [u0, u1, v0, v1, w0, w1]
    ring
  have hcr_AB_CA : cross (B - A) (C - A) = 2 * cr := by
    unfold cross
    simp only [PiLp.sub_apply]
    dsimp [cr, u0, u1, v0, v1]
    ring
  have hcr_CB_IB : cross (C - B) (I - B) = 2 * (u0 * w1 - u1 * w0) := by
    unfold cross
    simp only [PiLp.sub_apply]
    dsimp [u0, u1, w0, w1]
    ring
  have hd_AB_CA : distToLine I A B = distToLine I C A :=
    hI.2.2.1.trans hI.2.2.2
  have habs_AB_CA : |cross (B - A) (I - A)| = |cross (A - C) (I - C)| := by
    unfold distToLine at hd_AB_CA
    have hnorm_eq : ‖B - A‖ = ‖A - C‖ := by
      rw [← dist_eq_norm, dist_comm B A, ← dist_eq_norm]
      exact hABAC
    have hnorm_pos : 0 < ‖B - A‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact hl_pos
    rw [← hnorm_eq] at hd_AB_CA
    exact (div_left_inj₀ (ne_of_gt hnorm_pos)).mp hd_AB_CA
  have hcross_eq : cross (B - A) (I - A) = cross (A - C) (I - C) := by
    rcases hI.2.1 with ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩
    · rw [abs_of_pos h1, abs_of_pos h2] at habs_AB_CA; exact habs_AB_CA
    · rw [abs_of_neg h1, abs_of_neg h2] at habs_AB_CA; linarith
  have hw_cr : v0 * w1 - v1 * w0 = 0 := by
    linarith [hcr_AB_IA, hcr_AC_IC, hcross_eq]
  set β : ℝ := (w0 * v0 + w1 * v1) / h2
  obtain ⟨hw0, hw1⟩ := eq_proj_of_cross_zero (ne_of_gt hh2_pos) hw_cr
  change w0 = β * v0 at hw0
  change w1 = β * v1 at hw1
  have huw_eq : u0 * w1 - u1 * w0 = β * cr := by
    rw [hw0, hw1]; dsimp [cr]; ring
  have hβ_pos : 0 < β := by
    apply pos_of_mul_same_sign (x := cr) (y := β)
    rcases hI.2.1 with ⟨h0, _, h1, _⟩ | ⟨h0, _, h1, _⟩
    · rw [hcr_AB_CA] at h0
      rw [hcr_CB_IB, huw_eq] at h1
      exact Or.inl ⟨h0, h1⟩
    · rw [hcr_AB_CA] at h0
      rw [hcr_CB_IB, huw_eq] at h1
      exact Or.inr ⟨h0, h1⟩
  have hβ_lt_one : β < 1 := by
    have hAB_IA_eq : cross (B - A) (I - A) = (1 - β) * cr := by
      rw [hcr_AB_IA, hw_cr, huw_eq]; dsimp [cr]; ring
    apply lt_one_of_sub_mul_same_sign (x := cr) (y := β)
    rcases hI.2.1 with ⟨h0, h1, _, _⟩ | ⟨h0, h1, _, _⟩
    · rw [hcr_AB_CA] at h0
      rw [hAB_IA_eq] at h1
      exact Or.inl ⟨h0, h1⟩
    · rw [hcr_AB_CA] at h0
      rw [hAB_IA_eq] at h1
      exact Or.inr ⟨h0, h1⟩
  have habs_cr : |cr| = a * h := by
    have hcr_sq : cr ^ 2 = (a * h) ^ 2 := by
      rw [← ha2h2, ← ha_sq, ← hh_sq]; ring
    have hah_nonneg : 0 ≤ a * h := by positivity
    rw [← Real.sqrt_sq_eq_abs, hcr_sq, Real.sqrt_sq hah_nonneg]
  have hd_BC : distToLine I B C = β * h := by
    unfold distToLine
    rw [hcr_CB_IB, huw_eq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hβ_pos, habs_cr]
    have hnorm_CB : ‖C - B‖ = 2 * a := by
      have hsq : ‖C - B‖ ^ 2 = (2 * a) ^ 2 := by
        rw [norm_sq_eq]
        have : (C - B) 0 ^ 2 + (C - B) 1 ^ 2 = 4 * a2 := by
          simp only [PiLp.sub_apply]; dsimp [a2, u0, u1]; ring
        rw [this, ← ha_sq]; ring
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (by positivity)]
    rw [hnorm_CB]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    field_simp
  have hd_AB : distToLine I A B = (1 - β) * a * h / l := by
    unfold distToLine
    have hAB_IA_eq : cross (B - A) (I - A) = (1 - β) * cr := by
      rw [hcr_AB_IA, hw_cr, huw_eq]; dsimp [cr]; ring
    rw [hAB_IA_eq, abs_mul, abs_of_pos (sub_pos.mpr hβ_lt_one), habs_cr]
    have hnorm_BA : ‖B - A‖ = l := by
      dsimp [l]; rw [dist_comm, dist_eq_norm]
    rw [hnorm_BA]; ring
  have hβ_val : β = a / (a + l) := by
    have h_eq : distToLine I A B = distToLine I B C := hI.2.2.1
    rw [hd_AB, hd_BC] at h_eq
    exact solve_beta (ne_of_gt hh_pos) (ne_of_gt hl_pos) (ne_of_gt (add_pos ha_pos hl_pos)) h_eq
  have hd_AB_val : distToLine I A B = a * h / (a + l) := by
    rw [hI.2.2.1, hd_BC, hβ_val]; ring
  -- Now compare dist O I ^ 2 and r * (r - 2 * ρ)
  have h_sq_eq : dist O I ^ 2 = dist O A * (dist O A - 2 * distToLine I A B) := by
    have hOI_sq : dist O I ^ 2 = (α - β) ^ 2 * h ^ 2 := by
      rw [dist_sq_eq, hh_sq]
      have : (O 0 - I 0) ^ 2 + (O 1 - I 1) ^ 2 = (o0 - w0) ^ 2 + (o1 - w1) ^ 2 := by
        dsimp [o0, o1, w0, w1]; ring
      rw [this, ho0, ho1, hw0, hw1, sq_sum_smul]
    rw [hOI_sq, hα_val, hβ_val, hOA_val, hd_AB_val, ← ha_sq, ← hh_sq]
    exact @euler_isosceles_alg a h l (ne_of_gt hh_pos) (ne_of_gt (add_pos ha_pos hl_pos)) hl_sq
  rw [← Real.sqrt_sq dist_nonneg, h_sq_eq]

public theorem imo_1962_p6 : statement := by
  intro A B C O I hiso hO hI
  rcases hiso.2 with h | h | h
  · exact main_symm A B C O I h hiso.1 hO hI
  · have h' := main_symm B A C O I (by rw [dist_comm B A]; exact h)
      (noncollinear_swap_left A B C hiso.1)
      (isCircumcenter_swap_left O A B C hO)
      (isIncenter_swap_left I A B C hI)
    rw [hO.1, distToLine_symm I A B]
    exact h'
  · have h' := main_symm C A B O I (by rw [dist_comm C A, dist_comm C B]; exact h)
      (noncollinear_cycle A B C hiso.1)
      (isCircumcenter_cycle O A B C hO)
      (isIncenter_cycle I A B C hI)
    rw [hO.1, hO.2, hI.2.2.1, hI.2.2.2]
    exact h'

end Imo1962P6
