/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2010/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2010P2` -> `Imo2010P2`; `public theorem main`
-> `public theorem imo_2010_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Imo2010P2

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from `X` to the line through `P` and `Q`. For `P ≠ Q` this is
the usual line distance. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- Strict membership in the triangle with vertices `A`, `B`, `C`, expressed by
positive barycentric coordinates. For a non-degenerate triangle this is exactly
strict interior membership. -/
@[expose] public def strictlyInside (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `I` is the incentre of the non-degenerate triangle `ABC`: it lies strictly
inside the triangle and is equidistant from its three sidelines. -/
@[expose] public noncomputable def isIncenter (I A B C : Plane) : Prop :=
  noncollinear A B C ∧
    strictlyInside I A B C ∧
    0 < lineDist A B I ∧
    lineDist A B I = lineDist A C I ∧
    lineDist A C I = lineDist B C I

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- `R` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q R : Plane) : Prop :=
  ∃ t : ℝ, R = P + t • (Q - P)

/-- `F` lies on the open segment `BC`. This is the usual olympiad meaning of
"a point on the side `BC`"; the angle condition excludes the endpoints
anyway. -/
@[expose] public def onOpenSegment (B C F : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ F = B + t • (C - B)

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- The non-oriented angle at vertex `V` between the rays `VP` and `VQ`, i.e.
`∠PVQ`, in radians. -/
@[expose] public noncomputable def angleAt (V P Q : Plane) : ℝ :=
  InnerProductGeometry.angle (P - V) (Q - V)

/-- `D` and `E` lie strictly on the same side of the line through `B` and `C`.
For points on the circumcircle, together with `E ≠ B,C`, this says that `E`
lies on the same open arc `BC` as `D`. -/
@[expose] public def sameSideOfLine (B C D E : Plane) : Prop :=
  0 < cross (C - B) (D - B) * cross (C - B) (E - B)

/-- Complete statement of IMO 2010 Problem 2, in the coordinate model of the
Euclidean plane.

`ABC` is a non-collinear triangle with incentre `I` and circumcentre `O`. `D` is
the second intersection of line `AI` with the circumcircle. The point `E` lies
on the open arc `BDC` of the circumcircle, encoded by `dist O E = dist O A`,
`E ≠ B`, `E ≠ C`, and `E` lying on the same side of line `BC` as `D`. The point
`F` lies on the open segment `BC`, and the angle condition is
`∠BAF = ∠CAE < (1/2) ∠BAC`. Finally `G` is the midpoint of `IF`. The conclusion
is that there exists a point `X` lying on both lines `DG` and `EI` and on the
circumcircle. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C I O D E F G : Plane,
    noncollinear A B C →
    isIncenter I A B C →
    isCircumcenter O A B C →
    onLine A I D →
    D ≠ A →
    dist O D = dist O A →
    dist O E = dist O A →
    E ≠ B →
    E ≠ C →
    sameSideOfLine B C D E →
    onOpenSegment B C F →
    angleAt A B F = angleAt A C E →
    angleAt A C E < (1 / 2) * angleAt A B C →
    G = midpoint I F →
    ∃ X : Plane, onLine D G X ∧ onLine E I X ∧ dist O X = dist O A

/-! ### Proof helpers -/

private def mkP (x y : ℝ) : Plane := !₂[x, y]

@[simp] private lemma mkP_0 (x y : ℝ) : mkP x y 0 = x := rfl

@[simp] private lemma mkP_1 (x y : ℝ) : mkP x y 1 = y := rfl

private lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma inner_eq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_eq (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

private lemma norm_sq_mul_norm_sq (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (cross u v) ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, inner_eq, cross]
  ring

private lemma onLine_of_cross_eq_zero {P Q R : Plane} (hPQ : Q ≠ P)
    (hcross : cross (Q - P) (R - P) = 0) : onLine P Q R := by
  have hne : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hPQ (plane_ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  rcases hne with h0 | h1
  · refine ⟨(R 0 - P 0) / (Q 0 - P 0), plane_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      field_simp
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have hc : (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) = 0 := hcross
      field_simp
      linarith [hc]
  · refine ⟨(R 1 - P 1) / (Q 1 - P 1), plane_ext ?_ ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have hc : (Q 0 - P 0) * (R 1 - P 1) - (Q 1 - P 1) * (R 0 - P 0) = 0 := hcross
      field_simp
      linarith [hc]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      field_simp
      ring

/-! ### Similarity normalization -/

private def simLin (s c k ε : ℝ) (u : Plane) : Plane :=
  mkP (s * (c * u 0 - k * u 1)) (s * (ε * (k * u 0 + c * u 1)))

private def simMap (O : Plane) (s c k ε : ℝ) (P : Plane) : Plane :=
  simLin s c k ε (P - O)

private noncomputable def simInv (O : Plane) (s c k ε : ℝ) (Q : Plane) : Plane :=
  O + mkP (s⁻¹ * (c * Q 0 + k * (ε * Q 1))) (s⁻¹ * (-k * Q 0 + c * (ε * Q 1)))

private lemma simMap_sub (O : Plane) (s c k ε : ℝ) (P Q : Plane) :
    simMap O s c k ε P - simMap O s c k ε Q = simLin s c k ε (P - Q) := by
  apply plane_ext <;> simp [simMap, simLin] <;> ring

private lemma simMap_simInv (O : Plane) {s c k ε : ℝ} (hs : s ≠ 0)
    (hck : c ^ 2 + k ^ 2 = 1) (hε : ε = 1 ∨ ε = -1) (Q : Plane) :
    simMap O s c k ε (simInv O s c k ε Q) = Q := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  apply plane_ext
  · simp only [simMap, simLin, simInv, PiLp.add_apply, PiLp.sub_apply, mkP_0, mkP_1]
    have h1 : s * (c * (O 0 + s⁻¹ * (c * Q 0 + k * (ε * Q 1)) - O 0) -
        k * (O 1 + s⁻¹ * (-k * Q 0 + c * (ε * Q 1)) - O 1)) =
        (s * s⁻¹) * ((c ^ 2 + k ^ 2) * Q 0) := by ring
    rw [h1, mul_inv_cancel₀ hs, hck]
    ring
  · simp only [simMap, simLin, simInv, PiLp.add_apply, PiLp.sub_apply, mkP_0, mkP_1]
    have h1 : s * (ε * (k * (O 0 + s⁻¹ * (c * Q 0 + k * (ε * Q 1)) - O 0) +
        c * (O 1 + s⁻¹ * (-k * Q 0 + c * (ε * Q 1)) - O 1))) =
        (s * s⁻¹) * ((c ^ 2 + k ^ 2) * (ε ^ 2 * Q 1)) := by ring
    rw [h1, mul_inv_cancel₀ hs, hck, hε2]
    ring

private lemma simLin_inner (s c k ε : ℝ) (hck : c ^ 2 + k ^ 2 = 1)
    (hε : ε = 1 ∨ ε = -1) (u v : Plane) :
    inner ℝ (simLin s c k ε u) (simLin s c k ε v) = s ^ 2 * inner ℝ u v := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [inner_eq, inner_eq]
  simp only [simLin, mkP_0, mkP_1]
  have h : (s * (c * u 0 - k * u 1)) * (s * (c * v 0 - k * v 1)) +
      (s * (ε * (k * u 0 + c * u 1))) * (s * (ε * (k * v 0 + c * v 1))) =
      s ^ 2 * ((c ^ 2 + k ^ 2) * (u 0 * v 0 + u 1 * v 1) +
        (ε ^ 2 - 1) * (k * u 0 + c * u 1) * (k * v 0 + c * v 1)) := by ring
  rw [h, hck, hε2]
  ring

private lemma simLin_norm {s c k ε : ℝ} (hs : 0 < s) (hck : c ^ 2 + k ^ 2 = 1)
    (hε : ε = 1 ∨ ε = -1) (u : Plane) :
    ‖simLin s c k ε u‖ = s * ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _))]
  have h1 : ‖simLin s c k ε u‖ ^ 2 = inner ℝ (simLin s c k ε u) (simLin s c k ε u) := by
    rw [norm_sq_eq, inner_eq]; ring
  have h2 : ‖u‖ ^ 2 = inner ℝ u u := by rw [norm_sq_eq, inner_eq]; ring
  rw [h1, simLin_inner s c k ε hck hε u u, ← h2]
  ring

private lemma simMap_dist (O : Plane) {s c k ε : ℝ} (hs : 0 < s)
    (hck : c ^ 2 + k ^ 2 = 1) (hε : ε = 1 ∨ ε = -1) (P Q : Plane) :
    dist (simMap O s c k ε P) (simMap O s c k ε Q) = s * dist P Q := by
  rw [dist_eq_norm, dist_eq_norm, simMap_sub, simLin_norm hs hck hε]

private lemma simLin_cross (s c k ε : ℝ) (hck : c ^ 2 + k ^ 2 = 1) (u v : Plane) :
    cross (simLin s c k ε u) (simLin s c k ε v) = ε * s ^ 2 * cross u v := by
  simp only [cross, simLin, mkP_0, mkP_1]
  have h : (s * (c * u 0 - k * u 1)) * (s * (ε * (k * v 0 + c * v 1))) -
      (s * (ε * (k * u 0 + c * u 1))) * (s * (c * v 0 - k * v 1)) =
      ε * s ^ 2 * (c ^ 2 + k ^ 2) * (u 0 * v 1 - u 1 * v 0) := by ring
  rw [h, hck]
  ring

private lemma simMap_affine (O : Plane) (s c k ε : ℝ) {α β γ : ℝ} (hsum : α + β + γ = 1)
    (A B C : Plane) :
    simMap O s c k ε (α • A + β • B + γ • C) =
      α • simMap O s c k ε A + β • simMap O s c k ε B + γ • simMap O s c k ε C := by
  apply plane_ext <;> simp only [simMap, simLin, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.sub_apply, mkP_0, mkP_1]
  · linear_combination (s * (c * O 0 - k * O 1)) * hsum
  · linear_combination (s * (ε * (k * O 0 + c * O 1))) * hsum

private lemma simMap_onLine (O : Plane) (s c k ε : ℝ) {P Q R : Plane}
    (h : onLine P Q R) : onLine (simMap O s c k ε P) (simMap O s c k ε Q) (simMap O s c k ε R) := by
  rcases h with ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  apply plane_ext <;> simp [simMap, simLin] <;> ring

private lemma simMap_onLine_iff (O : Plane) {s c k ε : ℝ} (hs : s ≠ 0)
    (hck : c ^ 2 + k ^ 2 = 1) (hε : ε = 1 ∨ ε = -1) (P Q R : Plane) :
    onLine (simMap O s c k ε P) (simMap O s c k ε Q) (simMap O s c k ε R) ↔ onLine P Q R := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hL : simMap O s c k ε R = simMap O s c k ε (P + t • (Q - P)) := by
      rw [ht]
      apply plane_ext <;> simp [simMap, simLin] <;> ring
    have hinv := congrArg (simInv O s c k ε) hL
    have hinj : ∀ U : Plane, simInv O s c k ε (simMap O s c k ε U) = U := by
      intro U
      have hε2 : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
      apply plane_ext
      · simp only [simInv, simMap, simLin, PiLp.add_apply, PiLp.sub_apply, mkP_0, mkP_1]
        have h1 : O 0 + s⁻¹ * (c * (s * (c * (U 0 - O 0) - k * (U 1 - O 1))) +
            k * (ε * (s * (ε * (k * (U 0 - O 0) + c * (U 1 - O 1)))))) =
            O 0 + (s⁻¹ * s) * ((c ^ 2 + k ^ 2) * (U 0 - O 0) +
              (ε ^ 2 - 1) * k * (k * (U 0 - O 0) + c * (U 1 - O 1))) := by ring
        rw [h1, inv_mul_cancel₀ hs, hck, hε2]
        ring
      · simp only [simInv, simMap, simLin, PiLp.add_apply, PiLp.sub_apply, mkP_0, mkP_1]
        have h1 : O 1 + s⁻¹ * (-k * (s * (c * (U 0 - O 0) - k * (U 1 - O 1))) +
            c * (ε * (s * (ε * (k * (U 0 - O 0) + c * (U 1 - O 1)))))) =
            O 1 + (s⁻¹ * s) * ((c ^ 2 + k ^ 2) * (U 1 - O 1) +
              (ε ^ 2 - 1) * c * (k * (U 0 - O 0) + c * (U 1 - O 1))) := by ring
        rw [h1, inv_mul_cancel₀ hs, hck, hε2]
        ring
    rwa [hinj, hinj] at hinv
  · exact simMap_onLine O s c k ε

private lemma simMap_angleAt (O : Plane) {s c k ε : ℝ} (hs : 0 < s)
    (hck : c ^ 2 + k ^ 2 = 1) (hε : ε = 1 ∨ ε = -1) (V P Q : Plane) :
    angleAt (simMap O s c k ε V) (simMap O s c k ε P) (simMap O s c k ε Q) = angleAt V P Q := by
  unfold angleAt
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      simMap_sub, simMap_sub, simLin_inner s c k ε hck hε,
      simLin_norm hs hck hε, simLin_norm hs hck hε]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp

private lemma simMap_lineDist (O : Plane) {s c k ε : ℝ} (hs : 0 < s)
    (hck : c ^ 2 + k ^ 2 = 1) (hε : ε = 1 ∨ ε = -1) (P Q X : Plane) :
    lineDist (simMap O s c k ε P) (simMap O s c k ε Q) (simMap O s c k ε X) =
      s * lineDist P Q X := by
  unfold lineDist
  rw [simMap_sub, simMap_sub, simLin_cross s c k ε hck, simMap_dist O hs hck hε,
    abs_mul, abs_mul]
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs_abs : |s ^ 2| = s ^ 2 := abs_of_pos (sq_pos_of_pos hs)
  rw [hε_abs, hs_abs]
  have hs0 : s ≠ 0 := hs.ne'
  by_cases hPQ : dist P Q = 0
  · simp [hPQ]
  · field_simp

private lemma normalized_reduction
    (hmain : ∀ A B C I D E F G : Plane,
      0 < cross (B - A) (C - A) →
      isIncenter I A B C →
      ‖A‖ ^ 2 = 1 → ‖B‖ ^ 2 = 1 → ‖C‖ ^ 2 = 1 →
      onLine A I D →
      D = mkP (-1) 0 →
      D ≠ A →
      ‖E‖ ^ 2 = 1 →
      E ≠ B →
      E ≠ C →
      sameSideOfLine B C D E →
      onOpenSegment B C F →
      angleAt A B F = angleAt A C E →
      angleAt A C E < (1 / 2) * angleAt A B C →
      G = midpoint I F →
      ∃ X : Plane, onLine D G X ∧ onLine E I X ∧ ‖X‖ ^ 2 = 1) :
    statement := by
  intro A B C I O D E F G hABC hI hO hAID hDA hOD hOE hEB hEC hSS hF hAng1 hAng2 hG
  have hR_pos : 0 < dist O A := by
    by_contra hle
    push Not at hle
    have h0 : dist O A = 0 := le_antisymm hle dist_nonneg
    have hOA : O = A := dist_eq_zero.mp h0
    have hOB : O = B := dist_eq_zero.mp (hO.2.1.symm.trans h0)
    have hAB : A = B := hOA.symm.trans hOB
    apply hABC
    rw [hAB, sub_self, cross]
    simp
  set s := (dist O A)⁻¹
  have hs : 0 < s := inv_pos.mpr hR_pos
  set D1 := s • (D - O)
  have hD1_norm : D1 0 ^ 2 + D1 1 ^ 2 = 1 := by
    rw [← norm_sq_eq]
    have h1 : ‖D1‖ = s * dist O D := by
      simp only [D1, norm_smul, Real.norm_of_nonneg hs.le, dist_eq_norm, norm_sub_rev]
    rw [h1, hOD]
    simp only [s, inv_mul_cancel₀ hR_pos.ne', one_pow]
  set c := -(D1 0)
  set k := D1 1
  have hck : c ^ 2 + k ^ 2 = 1 := by
    simp only [c, k]
    linarith [hD1_norm]
  set ε : ℝ := if 0 < cross (B - A) (C - A) then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by
    dsimp [ε]
    split_ifs <;> [left; right] <;> rfl
  let L := simMap O s c k ε
  have hL_cross : 0 < cross (L B - L A) (L C - L A) := by
    rw [simMap_sub, simMap_sub, simLin_cross s c k ε hck]
    dsimp [ε]
    split_ifs with hpos
    · positivity
    · have hne : cross (B - A) (C - A) ≠ 0 := hABC
      have hneg : cross (B - A) (C - A) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      nlinarith [sq_pos_of_pos hs]
  have hL_noncol : noncollinear (L A) (L B) (L C) := ne_of_gt hL_cross
  have hL_I : isIncenter (L I) (L A) (L B) (L C) := by
    refine ⟨hL_noncol, ?_, ?_, ?_, ?_⟩
    · rcases hI.2.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      exact ⟨α, β, γ, hα, hβ, hγ, hsum, simMap_affine O s c k ε hsum A B C⟩
    · rw [simMap_lineDist O hs hck hε]
      exact mul_pos hs hI.2.2.1
    · rw [simMap_lineDist O hs hck hε, simMap_lineDist O hs hck hε, hI.2.2.2.1]
    · rw [simMap_lineDist O hs hck hε, simMap_lineDist O hs hck hε, hI.2.2.2.2]
  have hL_norm : ∀ P : Plane, dist O P = dist O A → ‖L P‖ ^ 2 = 1 := by
    intro P hP
    have h0 : L O = 0 := by apply plane_ext <;> simp [L, simMap, simLin]
    have hd : ‖L P‖ = dist (L O) (L P) := by rw [h0, dist_zero_left]
    rw [hd, simMap_dist O hs hck hε, hP]
    simp only [s, inv_mul_cancel₀ hR_pos.ne', one_pow]
  have hL_D : L D = mkP (-1) 0 := by
    apply plane_ext
    · simp only [L, simMap, simLin, mkP_0, c, k, D1, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have h1 : s * (-(s * (D 0 - O 0)) * (D 0 - O 0) - s * (D 1 - O 1) * (D 1 - O 1)) =
          -(D1 0 ^ 2 + D1 1 ^ 2) := by
        simp only [D1, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        ring
      rw [h1, hD1_norm]
    · simp only [L, simMap, simLin, mkP_1, c, k, D1, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
  have hL_inj : Function.Injective L := by
    intro P Q hPQ
    have hL0 : L P - L Q = 0 := sub_eq_zero.mpr hPQ
    have hnorm : s * dist P Q = 0 := by
      rw [← simMap_dist O hs hck hε, dist_eq_norm, hL0, norm_zero]
    have hd0 : dist P Q = 0 := (mul_eq_zero.mp hnorm).resolve_left hs.ne'
    exact dist_eq_zero.mp hd0
  have hL_SS : sameSideOfLine (L B) (L C) (L D) (L E) := by
    unfold sameSideOfLine
    rw [simMap_sub, simMap_sub, simMap_sub, simLin_cross s c k ε hck, simLin_cross s c k ε hck]
    have hε2 : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
    have h1 : (ε * s ^ 2 * cross (C - B) (D - B)) * (ε * s ^ 2 * cross (C - B) (E - B)) =
        ε ^ 2 * s ^ 4 * (cross (C - B) (D - B) * cross (C - B) (E - B)) := by ring
    rw [h1, hε2, one_mul]
    exact mul_pos (pow_pos hs 4) hSS
  have hL_F : onOpenSegment (L B) (L C) (L F) := by
    rcases hF with ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    apply plane_ext <;> simp [L, simMap, simLin] <;> ring
  have hL_G : L G = midpoint (L I) (L F) := by
    rw [hG]
    apply plane_ext <;> simp [L, simMap, simLin, midpoint] <;> ring
  obtain ⟨X', hX1, hX2, hX3⟩ := hmain (L A) (L B) (L C) (L I) (L D) (L E) (L F) (L G)
    hL_cross hL_I (hL_norm A rfl) (hL_norm B hO.2.1.symm)
    (hL_norm C (hO.2.2.symm.trans hO.2.1.symm))
    (simMap_onLine O s c k ε hAID) hL_D (hL_inj.ne hDA) (hL_norm E hOE)
    (hL_inj.ne hEB) (hL_inj.ne hEC) hL_SS hL_F
    (by rw [simMap_angleAt O hs hck hε, simMap_angleAt O hs hck hε, hAng1])
    (by rw [simMap_angleAt O hs hck hε, simMap_angleAt O hs hck hε]; exact hAng2)
    hL_G
  refine ⟨simInv O s c k ε X', ?_, ?_, ?_⟩
  · rw [← simMap_onLine_iff O hs.ne' hck hε, simMap_simInv O hs.ne' hck hε]
    exact hX1
  · rw [← simMap_onLine_iff O hs.ne' hck hε, simMap_simInv O hs.ne' hck hε]
    exact hX2
  · have h0 : L O = 0 := by apply plane_ext <;> simp [L, simMap, simLin]
    have hX_norm : ‖L (simInv O s c k ε X')‖ = 1 := by
      dsimp [L]
      rw [simMap_simInv O hs.ne' hck hε]
      have hsq : ‖X'‖ ^ 2 = 1 ^ 2 := by rw [hX3]; norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hd : dist (L O) (L (simInv O s c k ε X')) = 1 := by
      rw [h0, dist_zero_left, hX_norm]
    rw [simMap_dist O hs hck hε] at hd
    have h_eq : dist O (simInv O s c k ε X') = s⁻¹ := by
      calc dist O (simInv O s c k ε X')
          = s⁻¹ * (s * dist O (simInv O s c k ε X')) := by field_simp [hs.ne']
        _ = s⁻¹ * 1 := by rw [hd]
        _ = s⁻¹ := mul_one _
    rw [h_eq]
    simp [s]

/-! ### Stereographic parametrization -/

private noncomputable def pt (t : ℝ) : Plane :=
  mkP ((1 - t ^ 2) / (1 + t ^ 2)) (2 * t / (1 + t ^ 2))

private lemma pt_norm_sq (t : ℝ) : ‖pt t‖ ^ 2 = 1 := by
  rw [norm_sq_eq]
  simp only [pt, mkP_0, mkP_1]
  have h : 1 + t ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma of_unit_ne_neg_one {P : Plane} (hP : ‖P‖ ^ 2 = 1) (hD : P ≠ mkP (-1) 0) :
    ∃ t : ℝ, P = pt t := by
  rw [norm_sq_eq] at hP
  have h10 : 1 + P 0 ≠ 0 := by
    intro h
    have h0 : P 0 = -1 := by linarith
    have h1 : P 1 ^ 2 = 0 := by nlinarith [hP, h0]
    have h1' : P 1 = 0 := sq_eq_zero_iff.mp h1
    exact hD (plane_ext h0 h1')
  refine ⟨P 1 / (1 + P 0), plane_ext ?_ ?_⟩
  · simp only [pt, mkP_0]
    have hden : 1 + (P 1 / (1 + P 0)) ^ 2 = 2 / (1 + P 0) := by
      field_simp
      linarith [hP]
    have hnum : 1 - (P 1 / (1 + P 0)) ^ 2 = 2 * P 0 / (1 + P 0) := by
      field_simp
      linarith [hP]
    rw [hnum, hden]
    field_simp
  · simp only [pt, mkP_1]
    have hden : 1 + (P 1 / (1 + P 0)) ^ 2 = 2 / (1 + P 0) := by
      field_simp
      linarith [hP]
    rw [hden]
    field_simp

private lemma pt_inj {t₁ t₂ : ℝ} (h : pt t₁ = pt t₂) : t₁ = t₂ := by
  have h0 := congrArg (fun P => P 0) h
  have h1 := congrArg (fun P => P 1) h
  simp only [pt, mkP_0, mkP_1] at h0 h1
  have d1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have d2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have e0 : (1 - t₁ ^ 2) * (1 + t₂ ^ 2) = (1 + t₁ ^ 2) * (1 - t₂ ^ 2) := by
    field_simp at h0; exact h0
  have e1 : t₁ * (1 + t₂ ^ 2) = (1 + t₁ ^ 2) * t₂ := by
    field_simp at h1; exact h1
  have hsq : t₁ ^ 2 = t₂ ^ 2 := by linarith
  by_contra hne
  have hmul : (t₁ - t₂) * (1 - t₁ * t₂) = 0 := by linarith
  have h12 : 1 - t₁ * t₂ = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  have hsum : t₁ + t₂ = 0 := by
    have : (t₁ - t₂) * (t₁ + t₂) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  nlinarith [sq_nonneg t₁]

private lemma pt_sub_norm_sq (t₁ t₂ : ℝ) :
    ‖pt t₂ - pt t₁‖ ^ 2 = 4 * (t₂ - t₁) ^ 2 / ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  rw [norm_sq_eq]
  simp only [pt, PiLp.sub_apply, mkP_0, mkP_1]
  have d1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have d2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma pt_sub_norm (t₁ t₂ : ℝ) :
    ‖pt t₂ - pt t₁‖ = 2 * |t₂ - t₁| / Real.sqrt ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by
  have hden : 0 < Real.sqrt ((1 + t₁ ^ 2) * (1 + t₂ ^ 2)) := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (div_nonneg (by positivity) hden.le)]
  rw [pt_sub_norm_sq, div_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  ring

private lemma pt_sub_inner (t₁ t₂ t₃ : ℝ) :
    inner ℝ (pt t₂ - pt t₁) (pt t₃ - pt t₁) =
      4 * (t₂ - t₁) * (t₃ - t₁) * (1 + t₂ * t₃) /
        ((1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)) := by
  rw [inner_eq]
  simp only [pt, PiLp.sub_apply, mkP_0, mkP_1]
  have d1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have d2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have d3 : 1 + t₃ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma pt_sub_cross (t₁ t₂ t₃ : ℝ) :
    cross (pt t₂ - pt t₁) (pt t₃ - pt t₁) =
      4 * (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) /
        ((1 + t₁ ^ 2) * (1 + t₂ ^ 2) * (1 + t₃ ^ 2)) := by
  simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
  have d1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have d2 : 1 + t₂ ^ 2 ≠ 0 := by positivity
  have d3 : 1 + t₃ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma pt_neg_one_inner (a b : ℝ) :
    inner ℝ (pt a - mkP (-1) 0) (pt b - pt a) =
      -4 * b * (b - a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  rw [inner_eq]
  simp only [pt, PiLp.sub_apply, mkP_0, mkP_1]
  have d1 : 1 + a ^ 2 ≠ 0 := by positivity
  have d2 : 1 + b ^ 2 ≠ 0 := by positivity
  field_simp
  ring

private lemma pt_cross_pos {a b : ℝ} (h : 0 < cross (pt b - pt a) (pt (-b) - pt a)) :
    b = 0 ∨ (0 < b ↔ a ^ 2 < b ^ 2) := by
  rw [pt_sub_cross] at h
  have d : 0 < (1 + a ^ 2) * (1 + b ^ 2) * (1 + (-b) ^ 2) := by positivity
  have hnum : 0 < 4 * (b - a) * (-b - a) * (-b - b) := by
    by_contra hle
    push Not at hle
    exact (div_nonpos_of_nonpos_of_nonneg hle d.le).not_gt h
  have hnum2 : 0 < b * (b ^ 2 - a ^ 2) := by linarith
  right
  constructor
  · intro hb
    nlinarith
  · intro hab
    nlinarith

private lemma lineDist_symm (P Q X : Plane) : lineDist P Q X = lineDist Q P X := by
  unfold lineDist
  rw [dist_comm]
  have h : |cross (P - Q) (X - Q)| = |cross (Q - P) (X - P)| := by
    have hc : cross (P - Q) (X - Q) = - cross (Q - P) (X - P) := by
      simp only [cross, PiLp.sub_apply]
      ring
    rw [hc, abs_neg]
  rw [h]

private lemma cross_ne_zero_of_lineDist_pos {P Q X : Plane} (h : 0 < lineDist P Q X) :
    P ≠ Q := by
  intro hPQ
  subst hPQ
  simp [lineDist] at h

private lemma incenter_bisector_params {A B C I D : Plane}
    (hcross : 0 < cross (B - A) (C - A))
    (hI : isIncenter I A B C)
    (hA : ‖A‖ ^ 2 = 1) (hB : ‖B‖ ^ 2 = 1) (hC : ‖C‖ ^ 2 = 1)
    (hAID : onLine A I D) (hD : D = mkP (-1) 0) (hDA : D ≠ A) :
    ∃ a b : ℝ, 0 < b ∧ -b < a ∧ a < b ∧ A = pt a ∧ B = pt b ∧ C = pt (-b) ∧
      I = mkP (-1 + 2 / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)))
        (2 * a / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2))) := by
  subst hD
  have hDB : B ≠ mkP (-1) 0 := by
    intro hB'
    rcases hAID with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at ht; exact hDA ht
    have hIA : I - A = t⁻¹ • (B - A) := by
      have h1 : B - A = t • (I - A) := by rw [hB', ht]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have hc : cross (B - A) (I - A) = 0 := by
      rw [hIA]
      simp only [cross, PiLp.smul_apply, smul_eq_mul]
      ring
    have hld : lineDist A B I = 0 := by simp [lineDist, hc]
    linarith [hI.2.2.1]
  have hDC : C ≠ mkP (-1) 0 := by
    intro hC'
    rcases hAID with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at ht; exact hDA ht
    have hIA : I - A = t⁻¹ • (C - A) := by
      have h1 : C - A = t • (I - A) := by rw [hC', ht]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    have hc : cross (C - A) (I - A) = 0 := by
      rw [hIA]
      simp only [cross, PiLp.smul_apply, smul_eq_mul]
      ring
    have hld : lineDist A C I = 0 := by simp [lineDist, hc]
    linarith [hI.2.2.1, hI.2.2.2.1]
  obtain ⟨a, rfl⟩ := of_unit_ne_neg_one hA hDA.symm
  obtain ⟨b, rfl⟩ := of_unit_ne_neg_one hB hDB
  obtain ⟨c, rfl⟩ := of_unit_ne_neg_one hC hDC
  have hab_ne : a ≠ b := by
    intro h; subst h; rw [sub_self] at hcross; simp [cross] at hcross
  have hac_ne : a ≠ c := by
    intro h; subst h; rw [sub_self] at hcross; simp [cross] at hcross
  have hbc_ne : b ≠ c := by
    intro h; subst h
    have hc0 : cross (pt b - pt a) (pt b - pt a) = 0 := by
      simp only [cross, PiLp.sub_apply]; ring
    linarith
  have hAB_pos : 0 < ‖pt b - pt a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hab_ne (pt_inj h).symm))
  have hAC_pos : 0 < ‖pt c - pt a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hac_ne (pt_inj h).symm))
  rcases hI.2.1 with ⟨α, β, γ, hα, hβ, hγ, hsum, hI_eq⟩
  have hIA_eq : I - pt a = β • (pt b - pt a) + γ • (pt c - pt a) := by
    have h1 : α = 1 - β - γ := by linarith
    rw [hI_eq, h1]
    apply plane_ext <;> simp <;> ring
  have h_cross_AB : cross (pt b - pt a) (I - pt a) = γ * cross (pt b - pt a) (pt c - pt a) := by
    rw [hIA_eq]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h_cross_AC : cross (pt c - pt a) (I - pt a) = - (β * cross (pt b - pt a) (pt c - pt a)) := by
    rw [hIA_eq]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h_bisect : β * ‖pt b - pt a‖ = γ * ‖pt c - pt a‖ := by
    have hld := hI.2.2.2.1
    unfold lineDist at hld
    rw [dist_comm (pt a) (pt b), dist_comm (pt a) (pt c), dist_eq_norm, dist_eq_norm,
      h_cross_AB, h_cross_AC, abs_neg, abs_mul, abs_mul,
      abs_of_pos hγ, abs_of_pos hβ, abs_of_pos hcross] at hld
    have hc_ne : cross (pt b - pt a) (pt c - pt a) ≠ 0 := hcross.ne'
    field_simp at hld
    nlinarith
  set u := (‖pt b - pt a‖)⁻¹ • (pt b - pt a)
  set v := (‖pt c - pt a‖)⁻¹ • (pt c - pt a)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAB_pos.le)]
    exact inv_mul_cancel₀ hAB_pos.ne'
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAC_pos.le)]
    exact inv_mul_cancel₀ hAC_pos.ne'
  have hIA_uv : I - pt a = (β * ‖pt b - pt a‖) • (u + v) := by
    rw [hIA_eq]
    have hb_eq : β • (pt b - pt a) = (β * ‖pt b - pt a‖) • u := by
      simp only [u, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hAB_pos.ne', mul_one]
    have hc_eq : γ • (pt c - pt a) = (β * ‖pt b - pt a‖) • v := by
      simp only [v, smul_smul, h_bisect]
      rw [mul_assoc, mul_inv_cancel₀ hAC_pos.ne', mul_one]
    rw [hb_eq, hc_eq, smul_add]
  have h_orth : inner ℝ (pt a - mkP (-1) 0) (u - v) = 0 := by
    rcases hAID with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at ht; exact hDA ht
    have hDA_uv : pt a - mkP (-1) 0 = (-t * (β * ‖pt b - pt a‖)) • (u + v) := by
      have h1 : mkP (-1) 0 - pt a = t • (I - pt a) := by rw [ht]; abel
      rw [← neg_sub (mkP (-1) 0) (pt a), h1, hIA_uv, smul_smul, ← neg_smul]
      ring_nf
    rw [hDA_uv, inner_smul_left]
    have huv : inner ℝ (u + v) (u - v) = 0 := by
      rw [inner_add_left, inner_sub_right, inner_sub_right]
      have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
      have hv2 : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
      rw [hu2, hv2, real_inner_comm v u]
      ring
    rw [huv, mul_zero]
  have h_inner_eq : inner ℝ (pt a - mkP (-1) 0) (pt b - pt a) / ‖pt b - pt a‖ =
      inner ℝ (pt a - mkP (-1) 0) (pt c - pt a) / ‖pt c - pt a‖ := by
    have h1 : inner ℝ (pt a - mkP (-1) 0) u = inner ℝ (pt a - mkP (-1) 0) v := by
      have hsub := h_orth
      rw [inner_sub_right, sub_eq_zero] at hsub
      exact hsub
    simpa [u, v, inner_smul_right, div_eq_inv_mul] using h1
  rw [pt_neg_one_inner, pt_neg_one_inner, pt_sub_norm, pt_sub_norm] at h_inner_eq
  have h_simp : b * (b - a) / (|b - a| * Real.sqrt (1 + b ^ 2)) =
      c * (c - a) / (|c - a| * Real.sqrt (1 + c ^ 2)) := by
    have ha1 : 1 + a ^ 2 ≠ 0 := by positivity
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have hc1 : 1 + c ^ 2 ≠ 0 := by positivity
    have hab0 : |b - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab_ne.symm)
    have hac0 : |c - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hac_ne.symm)
    have hsq_ab : Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) = Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2) :=
      Real.sqrt_mul (by positivity) _
    have hsq_ac : Real.sqrt ((1 + a ^ 2) * (1 + c ^ 2)) = Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + c ^ 2) :=
      Real.sqrt_mul (by positivity) _
    rw [hsq_ab, hsq_ac] at h_inner_eq
    have hsa : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    have hsb : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    have hsc : Real.sqrt (1 + c ^ 2) ≠ 0 := by positivity
    have h1 : (-4 * b * (b - a) / ((1 + a ^ 2) * (1 + b ^ 2))) /
        (2 * |b - a| / (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2))) =
        (-2 / Real.sqrt (1 + a ^ 2)) * (b * (b - a) / (|b - a| * Real.sqrt (1 + b ^ 2))) := by
      field_simp
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    have h2 : (-4 * c * (c - a) / ((1 + a ^ 2) * (1 + c ^ 2))) /
        (2 * |c - a| / (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + c ^ 2))) =
        (-2 / Real.sqrt (1 + a ^ 2)) * (c * (c - a) / (|c - a| * Real.sqrt (1 + c ^ 2))) := by
      field_simp
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring
    rw [h1, h2] at h_inner_eq
    exact mul_left_cancel₀ (by positivity) h_inner_eq
  have hbc_sq : b ^ 2 = c ^ 2 := by
    have hsq := congrArg (· ^ 2) h_simp
    have hab0 : |b - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab_ne.symm)
    have hac0 : |c - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hac_ne.symm)
    have hsb : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    have hsc : Real.sqrt (1 + c ^ 2) ≠ 0 := by positivity
    have hb_lhs : (b * (b - a) / (|b - a| * Real.sqrt (1 + b ^ 2))) ^ 2 = b ^ 2 / (1 + b ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hba0 : b - a ≠ 0 := sub_ne_zero.mpr hab_ne.symm
      field_simp
    have hc_rhs : (c * (c - a) / (|c - a| * Real.sqrt (1 + c ^ 2))) ^ 2 = c ^ 2 / (1 + c ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      have hca0 : c - a ≠ 0 := sub_ne_zero.mpr hac_ne.symm
      field_simp
    rw [hb_lhs, hc_rhs] at hsq
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have hc1 : 1 + c ^ 2 ≠ 0 := by positivity
    field_simp at hsq
    linarith
  have hc_eq : c = -b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hbc_sq with h | h
    · exact absurd h hbc_ne
    · linarith
  subst hc_eq
  have hb0 : b ≠ 0 := by
    intro h0; subst h0; exact hbc_ne (by ring)
  have hab_lt : a ^ 2 < b ^ 2 := by
    have h1 : (b - a) / |b - a| = (b + a) / |b + a| := by
      have hsb : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
      have hnegb : 1 + (-b) ^ 2 = 1 + b ^ 2 := by ring
      rw [hnegb] at h_simp
      have h2 : (-b) * (-b - a) / (|-b - a| * Real.sqrt (1 + b ^ 2)) =
          b * (b + a) / (|b + a| * Real.sqrt (1 + b ^ 2)) := by
        have habs : |-b - a| = |b + a| := by
          have : -b - a = -(b + a) := by ring
          rw [this, abs_neg]
        rw [habs]
        ring
      rw [h2] at h_simp
      have h3 : (b / Real.sqrt (1 + b ^ 2)) * ((b - a) / |b - a|) =
          (b / Real.sqrt (1 + b ^ 2)) * ((b + a) / |b + a|) := by
        linear_combination h_simp
      exact mul_left_cancel₀ (div_ne_zero hb0 hsb) h3
    have hba0 : |b - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hab_ne.symm)
    have hpa0 : |b + a| ≠ 0 := abs_ne_zero.mpr (by intro h; apply hac_ne; linarith)
    have h2 : (b - a) * |b + a| = (b + a) * |b - a| := by
      field_simp at h1
      linarith
    have h_abs_ba : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hab_ne.symm)
    have h_abs_pa : 0 < |b + a| := abs_pos.mpr (by intro h; apply hac_ne; linarith)
    have hpos : 0 < (b - a) * (b + a) := by
      rcases le_or_gt 0 (b - a) with hba | hba
      · have hba_pos : 0 < b - a := lt_of_le_of_ne hba (sub_ne_zero.mpr hab_ne.symm).symm
        have hpa_pos : 0 < b + a := by nlinarith [h2, h_abs_pa, h_abs_ba, hba_pos]
        exact mul_pos hba_pos hpa_pos
      · have hpa_neg : b + a < 0 := by nlinarith [h2, h_abs_pa, h_abs_ba, hba]
        exact mul_pos_of_neg_of_neg hba hpa_neg
    linarith
  have hb_pos : 0 < b := by
    rcases pt_cross_pos hcross with h0 | hiff
    · exact absurd h0 hb0
    · exact hiff.mpr hab_lt
  have ha_lo : -b < a := by nlinarith
  have ha_hi : a < b := by nlinarith
  -- Now solve for I coordinates
  have hI_line : ∃ s : ℝ, I = mkP (-1 + s) (a * s) := by
    rcases hAID with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro h0; subst h0; simp at ht; exact hDA ht
    have hI_sub : I - mkP (-1) 0 = (1 - t⁻¹) • (pt a - mkP (-1) 0) := by
      have h1 : mkP (-1) 0 - pt a = t • (I - pt a) := by rw [ht]; abel
      have h2 : I - pt a = t⁻¹ • (mkP (-1) 0 - pt a) := by
        rw [h1, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      rw [show I - mkP (-1) 0 = (I - pt a) + (pt a - mkP (-1) 0) by abel, h2]
      have h3 : mkP (-1) 0 - pt a = -(pt a - mkP (-1) 0) := by abel
      rw [h3, smul_neg, ← neg_smul]
      module
    refine ⟨(2 / (1 + a ^ 2)) * (1 - t⁻¹), plane_ext ?_ ?_⟩
    · have h0 := congrArg (fun P => P 0) hI_sub
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt, mkP_0] at h0 ⊢
      have ha1 : 1 + a ^ 2 ≠ 0 := by positivity
      field_simp at h0 ⊢
      linarith only [h0]
    · have h1 := congrArg (fun P => P 1) hI_sub
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pt, mkP_1] at h1 ⊢
      have ha1 : 1 + a ^ 2 ≠ 0 := by positivity
      field_simp at h1 ⊢
      linarith only [h1]
  rcases hI_line with ⟨s, hI_eq_s⟩
  have hA0 : (pt b) 0 < (pt a) 0 := by
    simp only [pt, mkP_0]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (1 - a ^ 2) * (1 + b ^ 2) - (1 - b ^ 2) * (1 + a ^ 2) = 2 * (b ^ 2 - a ^ 2) := by ring
    linarith only [hdiff, hab_lt]
  have hI0_eq : I 0 = α * (pt a) 0 + (β + γ) * (pt b) 0 := by
    rw [hI_eq]
    have hB0 : (pt (-b)) 0 = (pt b) 0 := by simp [pt]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hB0]
    ring
  have hI0_lo : (pt b) 0 < I 0 := by
    rw [hI0_eq]
    have h1 : α * (pt a) 0 + (β + γ) * (pt b) 0 - (pt b) 0 = α * ((pt a) 0 - (pt b) 0) := by
      linear_combination ((pt b) 0) * hsum
    have h2 : 0 < α * ((pt a) 0 - (pt b) 0) := mul_pos hα (sub_pos.mpr hA0)
    linarith only [h1, h2]
  have hI0_hi : I 0 < (pt a) 0 := by
    rw [hI0_eq]
    have h1 : (pt a) 0 - (α * (pt a) 0 + (β + γ) * (pt b) 0) = (β + γ) * ((pt a) 0 - (pt b) 0) := by
      linear_combination (-(pt a) 0) * hsum
    have h2 : 0 < (β + γ) * ((pt a) 0 - (pt b) 0) := mul_pos (add_pos hβ hγ) (sub_pos.mpr hA0)
    linarith only [h1, h2]
  have hs_lo : 2 / (1 + b ^ 2) < s := by
    rw [hI_eq_s] at hI0_lo
    simp only [pt, mkP_0] at hI0_lo
    have hb1 : 0 < 1 + b ^ 2 := by positivity
    field_simp at hI0_lo ⊢
    linarith only [hI0_lo]
  have hs_hi : s < 2 / (1 + a ^ 2) := by
    rw [hI_eq_s] at hI0_hi
    simp only [pt, mkP_0] at hI0_hi
    have ha1 : 0 < 1 + a ^ 2 := by positivity
    field_simp at hI0_hi ⊢
    linarith only [hI0_hi]
  have h_ld_BC : lineDist (pt b) (pt (-b)) I = s - 2 / (1 + b ^ 2) := by
    unfold lineDist
    rw [hI_eq_s, dist_eq_norm, norm_sub_rev, pt_sub_norm]
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have hnum : cross (pt (-b) - pt b) (mkP (-1 + s) (a * s) - pt b) =
        (4 * b / (1 + b ^ 2)) * (s - 2 / (1 + b ^ 2)) := by
      simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
      field_simp
      ring
    have hden : 2 * |-b - b| / Real.sqrt ((1 + b ^ 2) * (1 + (-b) ^ 2)) = 4 * b / (1 + b ^ 2) := by
      have h1 : |-b - b| = 2 * b := by
        have : -b - b = -(2 * b) := by ring
        rw [this, abs_neg, abs_of_pos (by linarith only [hb_pos])]
      have h2 : (1 + b ^ 2) * (1 + (-b) ^ 2) = (1 + b ^ 2) ^ 2 := by ring
      rw [h1, h2, Real.sqrt_sq (by positivity)]
      ring
    rw [hnum, hden, abs_mul]
    rw [abs_of_pos (by positivity), abs_of_pos (sub_pos.mpr hs_lo)]
    field_simp
  have h_ld_AB : lineDist (pt a) (pt b) I =
      (2 / (1 + a ^ 2) - s) * Real.sqrt (1 + a ^ 2) / Real.sqrt (1 + b ^ 2) := by
    unfold lineDist
    rw [hI_eq_s, dist_eq_norm, norm_sub_rev, pt_sub_norm]
    have ha1 : 1 + a ^ 2 ≠ 0 := by positivity
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have hnum : cross (pt b - pt a) (mkP (-1 + s) (a * s) - pt a) =
        (2 * (b - a) / (1 + b ^ 2)) * (2 / (1 + a ^ 2) - s) := by
      simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
      field_simp
      ring
    have hden : 2 * |b - a| / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) =
        2 * (b - a) / (Real.sqrt (1 + a ^ 2) * Real.sqrt (1 + b ^ 2)) := by
      rw [abs_of_pos (sub_pos.mpr ha_hi), Real.sqrt_mul (by positivity)]
    rw [hnum, hden, abs_mul, abs_of_pos (div_pos (by linarith only [ha_hi]) (by positivity)),
      abs_of_pos (sub_pos.mpr hs_hi)]
    have hsa : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    have hsb : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hs_eq : s = 2 / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
    have heq : lineDist (pt a) (pt b) I = lineDist (pt b) (pt (-b)) I :=
      hI.2.2.2.1.trans hI.2.2.2.2
    rw [h_ld_AB, h_ld_BC] at heq
    set ra := Real.sqrt (1 + a ^ 2)
    set rb := Real.sqrt (1 + b ^ 2)
    have hsa : ra ≠ 0 := by dsimp [ra]; positivity
    have hsb : rb ≠ 0 := by dsimp [rb]; positivity
    have h_sum_pos : ra + rb ≠ 0 := by
      have : 0 < ra := by dsimp [ra]; positivity
      have : 0 < rb := by dsimp [rb]; positivity
      linarith
    have ha_sq : 1 + a ^ 2 = ra ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hb_sq : 1 + b ^ 2 = rb ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [ha_sq, hb_sq] at heq
    have ha2 : ra ^ 2 ≠ 0 := pow_ne_zero 2 hsa
    have hb2 : rb ^ 2 ≠ 0 := pow_ne_zero 2 hsb
    field_simp at heq
    have hprod : s * (ra + rb) * ra * rb = 2 * (ra + rb) := by linarith only [heq]
    have h1 : s * (ra + rb) = 2 / ra + 2 / rb := by
      field_simp
      linarith only [hprod]
    have h2 : (2 / ra + 2 / rb) / (ra + rb) = 2 / (ra * rb) := by
      field_simp
      ring
    rw [← h1, mul_div_cancel_right₀ _ h_sum_pos] at h2
    rw [Real.sqrt_mul (by positivity)]
    exact h2
  refine ⟨a, b, hb_pos, ha_lo, ha_hi, rfl, rfl, rfl, ?_⟩
  rw [hI_eq_s, hs_eq]
  apply plane_ext
  · simp only [mkP_0]
  · simp only [mkP_1]; ring

private lemma e_ne_neg_one {a b : ℝ} (hb : 0 < b) (ha1 : -b < a) (ha2 : a < b)
    {E : Plane} (hAng : angleAt (pt a) (pt (-b)) E < (1 / 2) * angleAt (pt a) (pt b) (pt (-b))) :
    E ≠ mkP (-1) 0 := by
  intro hE
  subst hE
  set θ := angleAt (pt a) (pt (-b)) (mkP (-1) 0)
  set φ := angleAt (pt a) (pt b) (pt (-b))
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hφ_le : φ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hhalf_nonneg : 0 ≤ (1 / 2) * φ := by
    have : 0 ≤ φ := InnerProductGeometry.angle_nonneg _ _
    linarith
  have hhalf_le : (1 / 2) * φ ≤ Real.pi / 2 := by linarith
  have hcos_lt : Real.cos ((1 / 2) * φ) < Real.cos θ := by
    apply Real.strictAntiOn_cos
    · exact ⟨hθ0, by linarith [Real.pi_pos]⟩
    · exact ⟨hhalf_nonneg, by linarith [Real.pi_pos]⟩
    · exact hAng
  have hcos_half_nonneg : 0 ≤ Real.cos ((1 / 2) * φ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf_le⟩
  have hcos_sq : Real.cos ((1 / 2) * φ) ^ 2 < Real.cos θ ^ 2 := by
    nlinarith [hcos_lt, hcos_half_nonneg]
  have hcos_φ_lt : Real.cos φ < 2 * Real.cos θ ^ 2 - 1 := by
    have h2 : φ = 2 * ((1 / 2) * φ) := by ring
    rw [h2, Real.cos_two_mul]
    linarith
  have hcos_φ : Real.cos φ = (b ^ 2 - 1) / (1 + b ^ 2) := by
    unfold φ angleAt
    rw [InnerProductGeometry.cos_angle, pt_sub_inner, pt_sub_norm, pt_sub_norm]
    have ha_sq : 1 + a ^ 2 ≠ 0 := by positivity
    have hb_sq : 1 + b ^ 2 ≠ 0 := by positivity
    have hba_pos : 0 < b - a := sub_pos.mpr ha2
    have hpa_pos : 0 < b + a := by linarith
    have hab1 : |b - a| = b - a := abs_of_pos hba_pos
    have hab2 : |-b - a| = b + a := by
      have : -b - a = -(b + a) := by ring
      rw [this, abs_neg, abs_of_pos hpa_pos]
    rw [hab1, hab2]
    have hsq : Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) =
        Real.sqrt ((1 + a ^ 2) * (1 + (-b) ^ 2)) := by ring_nf
    rw [← hsq]
    have hsr : Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hcos_θ : Real.cos θ = b / Real.sqrt (1 + b ^ 2) := by
    unfold θ angleAt
    rw [InnerProductGeometry.cos_angle]
    have h_in : inner ℝ (pt (-b) - pt a) (mkP (-1) 0 - pt a) =
        4 * b * (b + a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      have h := pt_neg_one_inner a (-b)
      have h1 : inner ℝ (pt (-b) - pt a) (mkP (-1) 0 - pt a) =
          - inner ℝ (pt a - mkP (-1) 0) (pt (-b) - pt a) := by
        rw [real_inner_comm]
        have : mkP (-1) 0 - pt a = -(pt a - mkP (-1) 0) := by abel
        rw [this, inner_neg_left]
      rw [h1, h]
      ring
    have h_n1 : ‖pt (-b) - pt a‖ = 2 * (b + a) / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by
      rw [pt_sub_norm]
      have hpa_pos : 0 < b + a := by linarith
      have hab2 : |-b - a| = b + a := by
        have : -b - a = -(b + a) := by ring
        rw [this, abs_neg, abs_of_pos hpa_pos]
      rw [hab2]
      ring_nf
    have h_n2 : ‖mkP (-1) 0 - pt a‖ = 2 / Real.sqrt (1 + a ^ 2) := by
      have hsq : ‖mkP (-1) 0 - pt a‖ ^ 2 = (2 / Real.sqrt (1 + a ^ 2)) ^ 2 := by
        rw [norm_sq_eq, div_pow, Real.sq_sqrt (by positivity)]
        simp only [pt, PiLp.sub_apply, mkP_0, mkP_1]
        have ha_sq : 1 + a ^ 2 ≠ 0 := by positivity
        field_simp
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [h_in, h_n1, h_n2, Real.sqrt_mul (by positivity)]
    have hpa_ne : b + a ≠ 0 := by linarith
    have ha_sq : 1 + a ^ 2 ≠ 0 := by positivity
    have hb_sq : 1 + b ^ 2 ≠ 0 := by positivity
    have hsa : Real.sqrt (1 + a ^ 2) ≠ 0 := by positivity
    have hsb : Real.sqrt (1 + b ^ 2) ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hcos_φ, hcos_θ, div_pow, Real.sq_sqrt (by positivity)] at hcos_φ_lt
  have hb_sq : 1 + b ^ 2 ≠ 0 := by positivity
  have h_eq : (b ^ 2 - 1) / (1 + b ^ 2) = 2 * (b ^ 2 / (1 + b ^ 2)) - 1 := by
    field_simp
    ring
  linarith

private lemma f_from_angle {a b e : ℝ} (hb : 0 < b) (ha1 : -b < a) (ha2 : a < b)
    (he : b ^ 2 < e ^ 2) {F : Plane} (hF : onOpenSegment (pt b) (pt (-b)) F)
    (hAng : angleAt (pt a) (pt b) F = angleAt (pt a) (pt (-b)) (pt e)) :
    F = mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * ((b ^ 2 - a * e) / (a - e)) / (1 + b ^ 2)) := by
  have hae : a ≠ e := by
    intro h; subst h; nlinarith
  have h_ae_ne : a - e ≠ 0 := sub_ne_zero.mpr hae
  have hba_pos : 0 < b - a := sub_pos.mpr ha2
  have hpa_pos : 0 < b + a := by linarith
  have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
  have ha1_sq : 1 + a ^ 2 ≠ 0 := by positivity
  have he1_sq : 1 + e ^ 2 ≠ 0 := by positivity
  rcases hF with ⟨t, ht0, ht1, rfl⟩
  set f := (1 - 2 * t) * b
  have hf_eq : pt b + t • (pt (-b) - pt b) =
      mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * f / (1 + b ^ 2)) := by
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, pt, mkP_0]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, pt, mkP_1, f]
      ring
  rw [hf_eq]
  have hf_lo : -b < f := by nlinarith
  have hf_hi : f < b := by nlinarith
  set f0 := (b ^ 2 - a * e) / (a - e)
  set F0 := mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * f0 / (1 + b ^ 2))
  set F1 := mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * f / (1 + b ^ 2))
  have hf0_bounds : -b < f0 ∧ f0 < b := by
    have hprod : (b - f0) * (b + f0) = (b ^ 2 - a ^ 2) * (e ^ 2 - b ^ 2) / (a - e) ^ 2 := by
      simp only [f0]
      field_simp
      ring
    have hprod_pos : 0 < (b - f0) * (b + f0) := by
      rw [hprod]
      have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
      have h2 : 0 < e ^ 2 - b ^ 2 := by linarith
      have h3 : 0 < (a - e) ^ 2 := sq_pos_of_ne_zero h_ae_ne
      positivity
    have hsum_pos : (b - f0) + (b + f0) = 2 * b := by ring
    rcases le_or_gt b f0 with hle | hlt
    · have h1 : b - f0 ≤ 0 := by linarith
      have h2 : 0 < b + f0 := by linarith
      nlinarith
    · have h2 : 0 < b + f0 := by
        by_contra hle2
        push Not at hle2
        nlinarith [sub_pos.mpr hlt]
      exact ⟨by linarith, hlt⟩
  have hF0_ray : F0 - pt a = (((pt a) 0 - (pt b) 0) / ((pt a) 0 - (pt (-e)) 0)) • (pt (-e) - pt a) := by
    have hea_sq : e ^ 2 - a ^ 2 ≠ 0 := by nlinarith
    have hden_eq : (pt a) 0 - (pt (-e)) 0 = 2 * (e ^ 2 - a ^ 2) / ((1 + a ^ 2) * (1 + e ^ 2)) := by
      simp only [pt, mkP_0]
      field_simp
      ring
    rw [hden_eq]
    apply plane_ext
    · simp only [F0, pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_0]
      field_simp
      ring
    · simp only [F0, f0, pt, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkP_0, mkP_1]
      field_simp
      ring
  have hlam_pos : 0 < ((pt a) 0 - (pt b) 0) / ((pt a) 0 - (pt (-e)) 0) := by
    have h1 : 0 < (pt a) 0 - (pt b) 0 := by
      simp only [pt, mkP_0]
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 0 < (pt a) 0 - (pt (-e)) 0 := by
      simp only [pt, mkP_0]
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact div_pos h1 h2
  have hcos_F0 : inner ℝ (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖) =
      inner ℝ (pt (-b) - pt a) (pt e - pt a) / (‖pt (-b) - pt a‖ * ‖pt e - pt a‖) := by
    set lam := ((pt a) 0 - (pt b) 0) / ((pt a) 0 - (pt (-e)) 0)
    have hF0_cos : inner ℝ (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖) =
        inner ℝ (pt b - pt a) (pt (-e) - pt a) / (‖pt b - pt a‖ * ‖pt (-e) - pt a‖) := by
      rw [hF0_ray, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have hlam_ne : lam ≠ 0 := hlam_pos.ne'
      field_simp
    rw [hF0_cos, pt_sub_inner, pt_sub_inner, pt_sub_norm, pt_sub_norm, pt_sub_norm, pt_sub_norm]
    have hab1 : |b - a| = b - a := abs_of_pos hba_pos
    have hab2 : |-b - a| = b + a := by
      have : -b - a = -(b + a) := by ring
      rw [this, abs_neg, abs_of_pos hpa_pos]
    rw [hab1, hab2]
    have he_cases : (e + a) * (e - a) > 0 := by nlinarith
    have hsign : (-e - a) / |-e - a| = -(e - a) / |e - a| := by
      rcases lt_or_gt_of_ne (by intro h; apply hae; linarith : e ≠ a) with hea | hea
      · have he_neg : e < -b := by nlinarith
        have h1 : 0 < -e - a := by linarith
        have h2 : e - a < 0 := by linarith
        rw [abs_of_pos h1, abs_of_neg h2]
        field_simp
      · have he_pos : b < e := by nlinarith
        have h1 : -e - a < 0 := by linarith
        have h2 : 0 < e - a := by linarith
        have h1_ne : -e - a ≠ 0 := h1.ne
        have h2_ne : e - a ≠ 0 := h2.ne'
        rw [abs_of_neg h1, abs_of_pos h2]
        field_simp
    have h1 : 1 + (-e) ^ 2 = 1 + e ^ 2 := by ring
    have h2 : 1 + (-b) ^ 2 = 1 + b ^ 2 := by ring
    have hsa : Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) ≠ 0 := by positivity
    have hsb : Real.sqrt ((1 + a ^ 2) * (1 + (-b) ^ 2)) ≠ 0 := by positivity
    have hse1 : Real.sqrt ((1 + a ^ 2) * (1 + (-e) ^ 2)) ≠ 0 := by positivity
    have hse2 : Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2)) ≠ 0 := by positivity
    have h_ea0 : |e - a| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hae.symm)
    have h_nea0 : |-e - a| ≠ 0 := abs_ne_zero.mpr (by intro h; nlinarith)
    have h_sq1 : Real.sqrt ((1 + a ^ 2) * (1 + (-b) ^ 2)) =
        Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) := by rw [h2]
    have h_sq2 : Real.sqrt ((1 + a ^ 2) * (1 + (-e) ^ 2)) =
        Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2)) := by rw [h1]
    rw [h_sq1, h_sq2]
    have hL : (4 * (b - a) * (-e - a) * (1 + b * -e) /
          ((1 + a ^ 2) * (1 + b ^ 2) * (1 + (-e) ^ 2))) /
        ((2 * (b - a) / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2))) *
          (2 * |-e - a| / Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2)))) =
        ((-e - a) / |-e - a|) * (1 - b * e) *
          (Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) * Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2))) /
          ((1 + a ^ 2) * (1 + b ^ 2) * (1 + e ^ 2)) := by
      rw [h1]
      have hba_ne : b - a ≠ 0 := hba_pos.ne'
      field_simp
      ring
    have hR : (4 * (-b - a) * (e - a) * (1 + -b * e) /
          ((1 + a ^ 2) * (1 + (-b) ^ 2) * (1 + e ^ 2))) /
        ((2 * (b + a) / Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2))) *
          (2 * |e - a| / Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2)))) =
        (-(e - a) / |e - a|) * (1 - b * e) *
          (Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2)) * Real.sqrt ((1 + a ^ 2) * (1 + e ^ 2))) /
          ((1 + a ^ 2) * (1 + b ^ 2) * (1 + e ^ 2)) := by
      rw [h2]
      have hpa_ne : b + a ≠ 0 := hpa_pos.ne'
      have hnb : -b - a = -(b + a) := by ring
      rw [hnb]
      field_simp
      ring
    rw [hL, hR, hsign]
  have hcos_eq : inner ℝ (pt b - pt a) (F1 - pt a) / (‖pt b - pt a‖ * ‖F1 - pt a‖) =
      inner ℝ (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖) := by
    rw [hcos_F0]
    have h := congrArg Real.cos hAng
    unfold angleAt at h
    rw [hf_eq] at h
    rwa [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle] at h
  have hcross_pos : ∀ g : ℝ, g < b →
      0 < cross (pt b - pt a) (mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * g / (1 + b ^ 2)) - pt a) := by
    intro g hg
    have hc : cross (pt b - pt a) (mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * g / (1 + b ^ 2)) - pt a) =
        4 * (b ^ 2 - a ^ 2) * (b - g) / ((1 + a ^ 2) * (1 + b ^ 2) ^ 2) := by
      simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
      field_simp
      ring
    rw [hc]
    have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have h2 : 0 < b - g := sub_pos.mpr hg
    positivity
  have hc1_pos : 0 < cross (pt b - pt a) (F1 - pt a) := hcross_pos f hf_hi
  have hc0_pos : 0 < cross (pt b - pt a) (F0 - pt a) := hcross_pos f0 hf0_bounds.2
  have hBA_pos : 0 < ‖pt b - pt a‖ := by
    rw [pt_sub_norm, abs_of_pos hba_pos]
    positivity
  have hF1_pos : 0 < ‖F1 - pt a‖ := by
    by_contra hle
    push Not at hle
    have h0 : F1 - pt a = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [h0] at hc1_pos
    simp [cross] at hc1_pos
  have hF0_pos : 0 < ‖F0 - pt a‖ := by
    by_contra hle
    push Not at hle
    have h0 : F0 - pt a = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    rw [h0] at hc0_pos
    simp [cross] at hc0_pos
  have hcross_eq : cross (pt b - pt a) (F1 - pt a) / (‖pt b - pt a‖ * ‖F1 - pt a‖) =
      cross (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖) := by
    have h1 : (cross (pt b - pt a) (F1 - pt a) / (‖pt b - pt a‖ * ‖F1 - pt a‖)) ^ 2 =
        1 - (inner ℝ (pt b - pt a) (F1 - pt a) / (‖pt b - pt a‖ * ‖F1 - pt a‖)) ^ 2 := by
      have hnm := norm_sq_mul_norm_sq (pt b - pt a) (F1 - pt a)
      have hden : ‖pt b - pt a‖ * ‖F1 - pt a‖ ≠ 0 := mul_ne_zero hBA_pos.ne' hF1_pos.ne'
      field_simp
      linarith [hnm]
    have h0 : (cross (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖)) ^ 2 =
        1 - (inner ℝ (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖)) ^ 2 := by
      have hnm := norm_sq_mul_norm_sq (pt b - pt a) (F0 - pt a)
      have hden : ‖pt b - pt a‖ * ‖F0 - pt a‖ ≠ 0 := mul_ne_zero hBA_pos.ne' hF0_pos.ne'
      field_simp
      linarith [hnm]
    have hsq : (cross (pt b - pt a) (F1 - pt a) / (‖pt b - pt a‖ * ‖F1 - pt a‖)) ^ 2 =
        (cross (pt b - pt a) (F0 - pt a) / (‖pt b - pt a‖ * ‖F0 - pt a‖)) ^ 2 := by
      rw [h1, h0, hcos_eq]
    exact (sq_eq_sq₀ (div_nonneg hc1_pos.le (mul_nonneg hBA_pos.le hF1_pos.le))
      (div_nonneg hc0_pos.le (mul_nonneg hBA_pos.le hF0_pos.le))).mp hsq
  -- From equal inner and equal cross with pt b - pt a ≠ 0, deduce F1 - pt a and F0 - pt a are proportional
  have h_in_cross : ‖F0 - pt a‖ * inner ℝ (pt b - pt a) (F1 - pt a) =
      ‖F1 - pt a‖ * inner ℝ (pt b - pt a) (F0 - pt a) ∧
      ‖F0 - pt a‖ * cross (pt b - pt a) (F1 - pt a) =
      ‖F1 - pt a‖ * cross (pt b - pt a) (F0 - pt a) := by
    have hBA_ne : ‖pt b - pt a‖ ≠ 0 := hBA_pos.ne'
    have hF1_ne : ‖F1 - pt a‖ ≠ 0 := hF1_pos.ne'
    have hF0_ne : ‖F0 - pt a‖ ≠ 0 := hF0_pos.ne'
    constructor
    · field_simp at hcos_eq
      linarith
    · field_simp at hcross_eq
      linarith
  set w := pt b - pt a
  set u := F1 - pt a
  set v := F0 - pt a
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hBA_pos.ne'
  have h_vec : ‖v‖ • u = ‖u‖ • v := by
    have h1 : ‖w‖ ^ 2 * (‖v‖ * u 0 - ‖u‖ * v 0) = 0 := by
      have hid : ‖w‖ ^ 2 * (‖v‖ * u 0 - ‖u‖ * v 0) =
          w 0 * (‖v‖ * inner ℝ w u - ‖u‖ * inner ℝ w v) -
          w 1 * (‖v‖ * cross w u - ‖u‖ * cross w v) := by
        rw [norm_sq_eq, inner_eq, inner_eq, cross, cross]
        ring
      rw [hid, h_in_cross.1, h_in_cross.2]
      ring
    have h2 : ‖w‖ ^ 2 * (‖v‖ * u 1 - ‖u‖ * v 1) = 0 := by
      have hid : ‖w‖ ^ 2 * (‖v‖ * u 1 - ‖u‖ * v 1) =
          w 1 * (‖v‖ * inner ℝ w u - ‖u‖ * inner ℝ w v) +
          w 0 * (‖v‖ * cross w u - ‖u‖ * cross w v) := by
        rw [norm_sq_eq, inner_eq, inner_eq, cross, cross]
        ring
      rw [hid, h_in_cross.1, h_in_cross.2]
      ring
    have h0' : ‖v‖ * u 0 - ‖u‖ * v 0 = 0 := (mul_eq_zero.mp h1).resolve_left hw2
    have h1' : ‖v‖ * u 1 - ‖u‖ * v 1 = 0 := (mul_eq_zero.mp h2).resolve_left hw2
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul]; linarith
    · simp only [PiLp.smul_apply, smul_eq_mul]; linarith
  have hu0 : u 0 = v 0 := by
    simp only [u, v, F1, F0, PiLp.sub_apply, mkP_0]
  have hu0_ne : u 0 ≠ 0 := by
    simp only [u, F1, pt, PiLp.sub_apply, mkP_0]
    have hdiff : (1 - b ^ 2) / (1 + b ^ 2) - (1 - a ^ 2) / (1 + a ^ 2) =
        2 * (a ^ 2 - b ^ 2) / ((1 + b ^ 2) * (1 + a ^ 2)) := by
      field_simp
      ring
    rw [hdiff]
    have h1 : a ^ 2 - b ^ 2 ≠ 0 := by nlinarith
    exact div_ne_zero (mul_ne_zero two_ne_zero h1) (mul_ne_zero hb1 ha1_sq)
  have hnorm_eq : ‖v‖ = ‖u‖ := by
    have h0 := congrArg (fun P => P 0) h_vec
    simp only [PiLp.smul_apply, smul_eq_mul, hu0] at h0
    exact mul_right_cancel₀ (by rwa [hu0] at hu0_ne) h0
  have hu_eq_v : u = v := by
    rw [hnorm_eq] at h_vec
    exact smul_right_injective Plane hF1_pos.ne' h_vec
  have hF_eq : F1 = F0 := by
    calc F1 = u + pt a := by simp [u]
      _ = v + pt a := by rw [hu_eq_v]
      _ = F0 := by simp [v]
  exact hF_eq

private lemma final_collinearity {a b e : ℝ} (hb : 0 < b) (ha1 : -b < a) (ha2 : a < b)
    (he : b ^ 2 < e ^ 2) :
    let r := Real.sqrt ((1 + a ^ 2) * (1 + b ^ 2))
    let I := mkP (-1 + 2 / r) (2 * a / r)
    let E := pt e
    let F := mkP ((1 - b ^ 2) / (1 + b ^ 2)) (2 * ((b ^ 2 - a * e) / (a - e)) / (1 + b ^ 2))
    let G := midpoint I F
    let D := mkP (-1) 0
    ∃ X : Plane, onLine D G X ∧ onLine E I X ∧ ‖X‖ ^ 2 = 1 := by
  intro r I E F G D
  have ha_sq : a ^ 2 < b ^ 2 := by nlinarith
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr2 : r ^ 2 = (1 + a ^ 2) * (1 + b ^ 2) := Real.sq_sqrt (by positivity)
  have hr_lt : r < 1 + b ^ 2 := by
    have h1 : r ^ 2 < (1 + b ^ 2) ^ 2 := by
      rw [hr2]
      nlinarith [sq_nonneg b]
    nlinarith
  have hI_norm_lt : ‖I‖ ^ 2 < 1 := by
    rw [norm_sq_eq]
    simp only [I, mkP_0, mkP_1]
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have h_eq : (-1 + 2 / r) ^ 2 + (2 * a / r) ^ 2 =
        1 - 4 * (1 + b ^ 2 - r) / (r * (1 + b ^ 2)) := by
      have h1 : (-1 + 2 / r) ^ 2 + (2 * a / r) ^ 2 = 1 - 4 / r + 4 * (1 + a ^ 2) / r ^ 2 := by
        field_simp
        ring
      rw [h1, hr2]
      field_simp
      ring
    rw [h_eq]
    have hpos : 0 < 4 * (1 + b ^ 2 - r) / (r * (1 + b ^ 2)) := by
      have : 0 < 1 + b ^ 2 - r := sub_pos.mpr hr_lt
      positivity
    linarith
  have hIE_ne : I - E ≠ 0 := by
    intro h
    have h1 : I = E := sub_eq_zero.mp h
    rw [h1, pt_norm_sq] at hI_norm_lt
    linarith
  have hIE_norm2 : ‖I - E‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hIE_ne)
  have hGD_ne : G ≠ D := by
    intro h
    have h0 := congrArg (fun P => P 0) h
    simp only [G, D, midpoint, I, F, PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, mkP_0] at h0
    have h_pos1 : 0 < 2 / r := by positivity
    have h_pos2 : 0 < 2 / (1 + b ^ 2) := by positivity
    have hF0 : (1 - b ^ 2) / (1 + b ^ 2) = -1 + 2 / (1 + b ^ 2) := by
      have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hF0] at h0
    linarith
  set tX := -2 * inner ℝ E (I - E) / ‖I - E‖ ^ 2
  set X := E + tX • (I - E)
  refine ⟨X, onLine_of_cross_eq_zero hGD_ne ?_, ⟨tX, rfl⟩, ?_⟩
  · have hae : a - e ≠ 0 := by
      intro h; apply ha_sq.not_ge; have : a = e := sub_eq_zero.mp h; subst this; exact he.le
    have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
    have he1 : 1 + e ^ 2 ≠ 0 := by positivity
    have hnorm_expanded : ‖I - E‖ ^ 2 =
        ((-1 + 2 / r) - (1 - e ^ 2) / (1 + e ^ 2)) ^ 2 +
          (2 * a / r - 2 * e / (1 + e ^ 2)) ^ 2 := by
      rw [norm_sq_eq]
      simp only [I, E, pt, PiLp.sub_apply, mkP_0, mkP_1]
    have h_in_expanded : inner ℝ E (I - E) =
        ((1 - e ^ 2) / (1 + e ^ 2)) * ((-1 + 2 / r) - (1 - e ^ 2) / (1 + e ^ 2)) +
          (2 * e / (1 + e ^ 2)) * (2 * a / r - 2 * e / (1 + e ^ 2)) := by
      rw [inner_eq]
      simp only [I, E, pt, PiLp.sub_apply, mkP_0, mkP_1]
    have hcross_eq : cross (G - D) (X - D) =
        cross (G - D) (E - D) - (2 * inner ℝ E (I - E) / ‖I - E‖ ^ 2) * cross (G - D) (I - E) := by
      simp only [X, tX, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    rw [hcross_eq]
    have hnum_eq : ‖I - E‖ ^ 2 * cross (G - D) (E - D) -
        2 * inner ℝ E (I - E) * cross (G - D) (I - E) = 0 := by
      rw [hnorm_expanded, h_in_expanded]
      simp only [G, D, midpoint, I, F, E, pt, cross, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.sub_apply, mkP_0, mkP_1]
      field_simp
      ring_nf
      simp only [hr2]
      ring
    field_simp
    linear_combination hnum_eq
  · have hE2 : ‖E‖ ^ 2 = 1 := pt_norm_sq e
    have h_calc : ‖X‖ ^ 2 = ‖E‖ ^ 2 + 2 * tX * inner ℝ E (I - E) + tX ^ 2 * ‖I - E‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, inner_eq]
      simp only [X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      ring
    rw [h_calc, hE2]
    dsimp [tX]
    field_simp
    ring

/-- Main theorem: IMO 2010 Problem 2. -/
public theorem imo_2010_p2 : statement := by
  apply normalized_reduction
  intro A B C I D E F G hcross hI hA hB hC hAID hD hDA hE hEB hEC hSS hF hAng1 hAng2 hG
  obtain ⟨a, b, hb, ha1, ha2, rfl, rfl, rfl, rfl⟩ :=
    incenter_bisector_params hcross hI hA hB hC hAID hD hDA
  have hE_ne : E ≠ mkP (-1) 0 := e_ne_neg_one hb ha1 ha2 hAng2
  obtain ⟨e, rfl⟩ := of_unit_ne_neg_one hE hE_ne
  have he_sq : b ^ 2 < e ^ 2 := by
    unfold sameSideOfLine at hSS
    rw [hD] at hSS
    have hc1 : cross (pt (-b) - pt b) (mkP (-1) 0 - pt b) = -8 * b / (1 + b ^ 2) ^ 2 := by
      simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
      have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have hc2 : cross (pt (-b) - pt b) (pt e - pt b) =
        8 * b * (b ^ 2 - e ^ 2) / ((1 + b ^ 2) ^ 2 * (1 + e ^ 2)) := by
      simp only [cross, pt, PiLp.sub_apply, mkP_0, mkP_1]
      have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
      have he1 : 1 + e ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    rw [hc1, hc2] at hSS
    have hnum : 0 < (-8 * b) * (8 * b * (b ^ 2 - e ^ 2)) := by
      have hden : 0 < (1 + b ^ 2) ^ 2 * ((1 + b ^ 2) ^ 2 * (1 + e ^ 2)) := by positivity
      have hb1 : 1 + b ^ 2 ≠ 0 := by positivity
      have he1 : 1 + e ^ 2 ≠ 0 := by positivity
      have hprod : (-8 * b / (1 + b ^ 2) ^ 2) *
          (8 * b * (b ^ 2 - e ^ 2) / ((1 + b ^ 2) ^ 2 * (1 + e ^ 2))) =
          (-8 * b) * (8 * b * (b ^ 2 - e ^ 2)) /
            ((1 + b ^ 2) ^ 2 * ((1 + b ^ 2) ^ 2 * (1 + e ^ 2))) := by
        field_simp
      rw [hprod] at hSS
      by_contra hle
      push Not at hle
      exact (div_nonpos_of_nonpos_of_nonneg hle hden.le).not_gt hSS
    nlinarith [sq_pos_of_pos hb]
  have hF_eq := f_from_angle hb ha1 ha2 he_sq hF hAng1
  subst hF_eq
  rw [hG, hD]
  exact final_collinearity hb ha1 ha2 he_sq

end Imo2010P2
