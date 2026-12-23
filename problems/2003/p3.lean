/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2003/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2003P3` -> `Imo2003P3`; `public theorem main`
-> `public theorem imo_2003_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

open scoped InnerProductSpace RealInnerProductSpace

namespace Imo2003P3

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The signed orientation of the ordered triple `A, B, C`. -/
@[expose] public def orient (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- The angle at the first argument `V` between the rays `V → A` and `V → B`.
Thus `angleAt B A C` is the interior angle at `B` of the hexagon. -/
@[expose] public noncomputable def angleAt (V A B : Plane) : ℝ :=
  InnerProductGeometry.angle (A - V) (B - V)

/-- The hexagon `A B C D E F` is strictly convex and counter-clockwise:
for every directed side, the other four vertices lie strictly to its left.
The conditions are listed for the six sides `AB, BC, CD, DE, EF, FA`. -/
@[expose] public def convexHexagonCCW (A B C D E F : Plane) : Prop :=
  (0 < orient A B C ∧ 0 < orient A B D ∧ 0 < orient A B E ∧ 0 < orient A B F) ∧
  (0 < orient B C D ∧ 0 < orient B C E ∧ 0 < orient B C F ∧ 0 < orient B C A) ∧
  (0 < orient C D E ∧ 0 < orient C D F ∧ 0 < orient C D A ∧ 0 < orient C D B) ∧
  (0 < orient D E F ∧ 0 < orient D E A ∧ 0 < orient D E B ∧ 0 < orient D E C) ∧
  (0 < orient E F A ∧ 0 < orient E F B ∧ 0 < orient E F C ∧ 0 < orient E F D) ∧
  (0 < orient F A B ∧ 0 < orient F A C ∧ 0 < orient F A D ∧ 0 < orient F A E)

/-- The hexagon `A B C D E F` is a strictly convex hexagon with vertices in
the stated cyclic order, in either orientation. The clockwise case is
handled by reading the vertices in the reverse order. -/
@[expose] public def convexHexagon (A B C D E F : Plane) : Prop :=
  convexHexagonCCW A B C D E F ∨ convexHexagonCCW A F E D C B

/-- The condition on the three pairs of opposite sides: the distance between
the midpoints of each pair is `√3 / 2` times the sum of the two side
lengths. The opposite pairs are `AB` with `DE`, `BC` with `EF`, and `CD`
with `FA`. -/
@[expose] public noncomputable def oppositeMidpointCondition
    (A B C D E F : Plane) : Prop :=
  dist (midpoint A B) (midpoint D E) =
      Real.sqrt 3 / 2 * (dist A B + dist D E) ∧
    dist (midpoint B C) (midpoint E F) =
      Real.sqrt 3 / 2 * (dist B C + dist E F) ∧
    dist (midpoint C D) (midpoint F A) =
      Real.sqrt 3 / 2 * (dist C D + dist F A)

/-- All six interior angles of the hexagon are equal. The consecutive
equalities list the angles at `B, C, D, E, F, A`. -/
@[expose] public noncomputable def equiangular (A B C D E F : Plane) : Prop :=
  angleAt B A C = angleAt C B D ∧
    angleAt C B D = angleAt D C E ∧
    angleAt D C E = angleAt E D F ∧
    angleAt E D F = angleAt F E A ∧
    angleAt F E A = angleAt A F B

/-- Complete statement of IMO 2003 Problem 3, in the coordinate model of the
Euclidean plane.

`A B C D E F` is a strictly convex hexagon in cyclic order (the reverse
orientation is allowed); the midpoints of each pair of opposite sides satisfy
the stated distance condition; the conclusion is that all six interior
angles are equal. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E F : Plane,
    convexHexagon A B C D E F →
    oppositeMidpointCondition A B C D E F →
    equiangular A B C D E F

/-! ### Proof-stage auxiliary lemmas -/

private lemma dot_eq_inner (u v : Plane) : dot u v = ⟪u, v⟫_ℝ := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma orient_pos_sub_ne {P Q R : Plane} (h : 0 < orient P Q R) : Q - P ≠ 0 := by
  intro hq
  have hQP : Q = P := sub_eq_zero.mp hq
  have : orient P Q R = 0 := by
    rw [hQP]
    simp [orient, cross]
  linarith

private lemma orient_pos_sub_ne' {P Q R : Plane} (h : 0 < orient P Q R) : P - Q ≠ 0 := by
  have hqp : Q - P ≠ 0 := orient_pos_sub_ne h
  intro hpq
  apply hqp
  rw [show Q - P = -(P - Q) by abel, hpq, neg_zero]

private lemma side_vec_ne_zero (A B C D E F : Plane)
    (h : convexHexagon A B C D E F) :
    B - A ≠ 0 ∧ C - B ≠ 0 ∧ D - C ≠ 0 ∧
      E - D ≠ 0 ∧ F - E ≠ 0 ∧ A - F ≠ 0 := by
  rcases h with h | h
  · have hABC : 0 < orient A B C := h.1.1
    have hBCD : 0 < orient B C D := h.2.1.1
    have hCDE : 0 < orient C D E := h.2.2.1.1
    have hDEF : 0 < orient D E F := h.2.2.2.1.1
    have hEFA : 0 < orient E F A := h.2.2.2.2.1.1
    have hFAB : 0 < orient F A B := h.2.2.2.2.2.1
    exact ⟨orient_pos_sub_ne hABC, orient_pos_sub_ne hBCD,
      orient_pos_sub_ne hCDE, orient_pos_sub_ne hDEF,
      orient_pos_sub_ne hEFA, orient_pos_sub_ne hFAB⟩
  · have hAFE : 0 < orient A F E := h.1.1
    have hFED : 0 < orient F E D := h.2.1.1
    have hEDC : 0 < orient E D C := h.2.2.1.1
    have hDCB : 0 < orient D C B := h.2.2.2.1.1
    have hCBA : 0 < orient C B A := h.2.2.2.2.1.1
    have hBAF : 0 < orient B A F := h.2.2.2.2.2.1
    exact ⟨orient_pos_sub_ne' hBAF, orient_pos_sub_ne' hCBA,
      orient_pos_sub_ne' hDCB, orient_pos_sub_ne' hEDC,
      orient_pos_sub_ne' hFED, orient_pos_sub_ne' hAFE⟩

private lemma mid1 (A B C D E F : Plane) :
    (((D - C) - (A - F)) - ((F - E) - (C - B)))
      = (2 : ℝ) • (midpoint D E - midpoint A B) := by
  ext i
  fin_cases i <;> simp [midpoint] <;> ring

private lemma mid2 (A B C D E F : Plane) :
    (((F - E) - (C - B)) - ((B - A) - (E - D)))
      = (2 : ℝ) • (midpoint F A - midpoint C D) := by
  ext i
  fin_cases i <;> simp [midpoint] <;> ring

private lemma mid3 (A B C D E F : Plane) :
    (((B - A) - (E - D)) - ((D - C) - (A - F)))
      = (2 : ℝ) • (midpoint B C - midpoint E F) := by
  ext i
  fin_cases i <;> simp [midpoint] <;> ring

private lemma angle_pos_smul_pos_smul {u v : Plane} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) :
    InnerProductGeometry.angle (r • u) (s • v) = InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle_smul_left_of_pos u (s • v) hr,
    InnerProductGeometry.angle_smul_right_of_pos u v hs]

private lemma angle_neg_smul_neg_smul {u v : Plane} {r s : ℝ}
    (hr : r < 0) (hs : s < 0) :
    InnerProductGeometry.angle (r • u) (s • v) = InnerProductGeometry.angle u v := by
  rw [InnerProductGeometry.angle_smul_left_of_neg u (s • v) hr,
    InnerProductGeometry.angle_smul_right_of_neg (-u) v hs,
    InnerProductGeometry.angle_neg_neg]

private lemma angle_eq_of_ratio {u v u' v' : Plane}
    (h : ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) = ⟪u', v'⟫_ℝ / (‖u'‖ * ‖v'‖)) :
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' := by
  unfold InnerProductGeometry.angle
  rw [h]

private lemma key_algebra (x y z : Plane)
    (hsum : x + y + z = 0)
    (h1 : ‖y - z‖ ^ 2 = 3 * ‖x‖ ^ 2)
    (h2 : ‖z - x‖ ^ 2 = 3 * ‖y‖ ^ 2) :
    ‖x‖ = ‖y‖ ∧ ‖y‖ = ‖z‖ ∧ ⟪x, y⟫_ℝ = -(1 / 2) * ‖x‖ ^ 2 ∧
      ⟪y, z⟫_ℝ = -(1 / 2) * ‖y‖ ^ 2 ∧ ⟪z, x⟫_ℝ = -(1 / 2) * ‖z‖ ^ 2 := by
  have hz : z = -(x + y) := by
    rw [eq_neg_iff_add_eq_zero, ← hsum]
    abel
  have hyz : y - z = x + (2 : ℝ) • y := by
    rw [hz]
    module
  have hzx : z - x = -((2 : ℝ) • x + y) := by
    rw [hz]
    module
  have hnx : ‖x + (2 : ℝ) • y‖ ^ 2 = ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + 4 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), inner_smul_right]
    ring
  have hny : ‖(2 : ℝ) • x + y‖ ^ 2 = 4 * ‖x‖ ^ 2 + 4 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), inner_smul_left]
    norm_num
    ring
  have e1 : ‖x + (2 : ℝ) • y‖ ^ 2 = 3 * ‖x‖ ^ 2 := by
    rw [← hyz]
    exact h1
  have e2 : ‖(2 : ℝ) • x + y‖ ^ 2 = 3 * ‖y‖ ^ 2 := by
    have h := h2
    rw [hzx, norm_neg] at h
    exact h
  rw [hnx] at e1
  rw [hny] at e2
  have hXY : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by nlinarith [e1, e2]
  have hD : ⟪x, y⟫_ℝ = -(1 / 2) * ‖x‖ ^ 2 := by nlinarith [e1, hXY]
  have hXeqY : ‖x‖ = ‖y‖ := by
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith [hXY, hx0, hy0]
  have hZ : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hz, norm_neg, norm_add_sq_real]
    nlinarith [hXY, hD]
  have hYeqZ : ‖y‖ = ‖z‖ := by
    have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hYeqZsq : ‖y‖ ^ 2 = ‖z‖ ^ 2 := by rw [← hXY, hZ]
    nlinarith [hYeqZsq, hy0, hz0]
  have hyz_dot : ⟪y, z⟫_ℝ = -(1 / 2) * ‖y‖ ^ 2 := by
    rw [hz, inner_neg_right, inner_add_right, real_inner_comm x y,
      real_inner_self_eq_norm_sq]
    nlinarith [hXY, hD]
  have hzx_dot : ⟪z, x⟫_ℝ = -(1 / 2) * ‖z‖ ^ 2 := by
    conv_lhs => rw [hz]
    rw [inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm x y]
    nlinarith [hXY, hD, hZ]
  exact ⟨hXeqY, hYeqZ, hD, hyz_dot, hzx_dot⟩


private lemma neg_smul_of_norm_sub_eq {u v : Plane} (hu : u ≠ 0)
    (h : ‖u‖ + ‖v‖ = ‖u - v‖) : v = -(‖v‖ / ‖u‖) • u := by
  have h' : ‖u + (-v)‖ = ‖u‖ + ‖(-v)‖ := by
    rw [norm_neg, ← sub_eq_add_neg]
    exact h.symm
  have hcol := (norm_add_eq_iff_real).mp h'
  rw [norm_neg, smul_neg] at hcol
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : (‖v‖ / ‖u‖) • u = -v := by
    calc (‖v‖ / ‖u‖) • u = (‖u‖⁻¹ * ‖v‖) • u := by rw [div_eq_inv_mul, mul_comm]
      _ = ‖u‖⁻¹ • (‖v‖ • u) := by rw [mul_smul]
      _ = ‖u‖⁻¹ • (-(‖u‖ • v)) := by rw [hcol]
      _ = -((‖u‖⁻¹ * ‖u‖) • v) := by rw [smul_neg, smul_smul]
      _ = -v := by rw [inv_mul_cancel₀ (ne_of_gt hunorm), one_smul]
  have h2 := congrArg Neg.neg h1.symm
  simpa using h2

public theorem imo_2003_p3 : statement := by
  intro A B C D E F hconv hcond
  obtain ⟨hA, hB, hC, hD, hE, hF⟩ := side_vec_ne_zero A B C D E F hconv
  let a := B - A
  let b := C - B
  let c := D - C
  let d := E - D
  let e := F - E
  let f := A - F
  let x := a - d
  let y := c - f
  let z := e - b
  have ha : a ≠ 0 := hA
  have hb : b ≠ 0 := hB
  have hc : c ≠ 0 := hC
  have hd : d ≠ 0 := hD
  have he : e ≠ 0 := hE
  have hf : f ≠ 0 := hF
  -- midpoint identities
  have hid1 : y - z = (2 : ℝ) • (midpoint D E - midpoint A B) := by
    simpa [a, b, c, d, e, f, x, y, z] using mid1 A B C D E F
  have hid2 : z - x = (2 : ℝ) • (midpoint F A - midpoint C D) := by
    simpa [a, b, c, d, e, f, x, y, z] using mid2 A B C D E F
  have hid3 : x - y = (2 : ℝ) • (midpoint B C - midpoint E F) := by
    simpa [a, b, c, d, e, f, x, y, z] using mid3 A B C D E F
  -- norm equalities from the midpoint condition
  have hnorm1 : ‖y - z‖ = Real.sqrt 3 * (‖a‖ + ‖d‖) := by
    have hAB : dist A B = ‖a‖ := by rw [dist_comm, dist_eq_norm]
    have hDE : dist D E = ‖d‖ := by rw [dist_comm, dist_eq_norm]
    have h := hcond.1
    rw [hAB, hDE] at h
    have hdmid : ‖midpoint D E - midpoint A B‖ = Real.sqrt 3 / 2 * (‖a‖ + ‖d‖) := by
      rw [← dist_eq_norm, dist_comm]
      exact h
    rw [hid1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdmid]
    ring
  have hnorm2 : ‖z - x‖ = Real.sqrt 3 * (‖c‖ + ‖f‖) := by
    have hCD : dist C D = ‖c‖ := by rw [dist_comm, dist_eq_norm]
    have hFA : dist F A = ‖f‖ := by rw [dist_comm, dist_eq_norm]
    have h := hcond.2.2
    rw [hCD, hFA] at h
    have hdmid : ‖midpoint F A - midpoint C D‖ = Real.sqrt 3 / 2 * (‖c‖ + ‖f‖) := by
      rw [← dist_eq_norm, dist_comm]
      exact h
    rw [hid2, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdmid]
    ring
  have hnorm3 : ‖x - y‖ = Real.sqrt 3 * (‖b‖ + ‖e‖) := by
    have hBC : dist B C = ‖b‖ := by rw [dist_comm, dist_eq_norm]
    have hEF : dist E F = ‖e‖ := by rw [dist_comm, dist_eq_norm]
    have h := hcond.2.1
    rw [hBC, hEF] at h
    have hdmid : ‖midpoint B C - midpoint E F‖ = Real.sqrt 3 / 2 * (‖b‖ + ‖e‖) := by
      rw [← dist_eq_norm]
      exact h
    rw [hid3, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdmid]
    ring
  have hsqrt3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have htri_ad : ‖x‖ ≤ ‖a‖ + ‖d‖ := by
    have hx' : x = a - d := rfl
    rw [hx']
    exact norm_sub_le a d
  have htri_cf : ‖y‖ ≤ ‖c‖ + ‖f‖ := by
    have hy' : y = c - f := rfl
    rw [hy']
    exact norm_sub_le c f
  have htri_be : ‖z‖ ≤ ‖b‖ + ‖e‖ := by
    have hz' : z = e - b := rfl
    rw [hz']
    have h := norm_sub_le e b
    linarith
  have hsq1 : 3 * ‖x‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
    have hle : Real.sqrt 3 * ‖x‖ ≤ ‖y - z‖ := by
      rw [hnorm1]
      exact mul_le_mul_of_nonneg_left htri_ad (le_of_lt hsqrt3pos)
    calc 3 * ‖x‖ ^ 2 = (Real.sqrt 3 * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hsq2 : 3 * ‖y‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
    have hle : Real.sqrt 3 * ‖y‖ ≤ ‖z - x‖ := by
      rw [hnorm2]
      exact mul_le_mul_of_nonneg_left htri_cf (le_of_lt hsqrt3pos)
    calc 3 * ‖y‖ ^ 2 = (Real.sqrt 3 * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ ‖z - x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hsq3 : 3 * ‖z‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hle : Real.sqrt 3 * ‖z‖ ≤ ‖x - y‖ := by
      rw [hnorm3]
      exact mul_le_mul_of_nonneg_left htri_be (le_of_lt hsqrt3pos)
    calc 3 * ‖z‖ ^ 2 = (Real.sqrt 3 * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
  have hident : ‖y - z‖ ^ 2 + ‖z - x‖ ^ 2 + ‖x - y‖ ^ 2
      = 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) - ‖x + y + z‖ ^ 2 := by
    have hxyz : ‖x + y + z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2
        + 2 * (⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ + ⟪y, z⟫_ℝ) := by
      rw [show x + y + z = x + (y + z) by abel, norm_add_sq_real, norm_add_sq_real,
        inner_add_right]
      ring
    rw [norm_sub_sq_real y z, norm_sub_sq_real z x, norm_sub_sq_real x y,
      real_inner_comm x z, hxyz]
    ring
  have hsum_ineq : 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2)
      ≤ ‖y - z‖ ^ 2 + ‖z - x‖ ^ 2 + ‖x - y‖ ^ 2 := by
    linarith [hsq1, hsq2, hsq3]
  have hnorm_le : ‖x + y + z‖ ^ 2 ≤ 0 := by
    linarith [hident, hsum_ineq]
  have hnorm_nonneg : 0 ≤ ‖x + y + z‖ ^ 2 := by positivity
  have hsum_zero : x + y + z = 0 := by
    have hsqzero : ‖x + y + z‖ ^ 2 = 0 := le_antisymm hnorm_le hnorm_nonneg
    have h0 : 0 ≤ ‖x + y + z‖ := norm_nonneg _
    have hnormzero : ‖x + y + z‖ = 0 := by nlinarith [hsqzero, h0]
    exact norm_eq_zero.mp hnormzero
  have hsum_eq : ‖y - z‖ ^ 2 + ‖z - x‖ ^ 2 + ‖x - y‖ ^ 2
      = 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
    rw [hident, hsum_zero]
    simp
  have hsq1_eq : ‖y - z‖ ^ 2 = 3 * ‖x‖ ^ 2 := by
    linarith [hsq1, hsq2, hsq3, hsum_eq]
  have hsq2_eq : ‖z - x‖ ^ 2 = 3 * ‖y‖ ^ 2 := by
    linarith [hsq1, hsq2, hsq3, hsum_eq]
  have hsq3_eq : ‖x - y‖ ^ 2 = 3 * ‖z‖ ^ 2 := by
    linarith [hsq1, hsq2, hsq3, hsum_eq]
  have hEqad : ‖a‖ + ‖d‖ = ‖a - d‖ := by
    have h1 : ‖y - z‖ = Real.sqrt 3 * (‖a‖ + ‖d‖) := hnorm1
    have h2 : ‖y - z‖ ^ 2 = 3 * ‖x‖ ^ 2 := hsq1_eq
    have h3 : ‖y - z‖ ^ 2 = 3 * (‖a‖ + ‖d‖) ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hx' : ‖x‖ = ‖a - d‖ := by dsimp [x]
    have h4 : 3 * (‖a‖ + ‖d‖) ^ 2 = 3 * ‖a - d‖ ^ 2 := by
      rw [← h3, h2, hx']
    have h5 : (‖a‖ + ‖d‖) ^ 2 = ‖a - d‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp h5
  have hEqbe : ‖b‖ + ‖e‖ = ‖b - e‖ := by
    have h1 : ‖x - y‖ = Real.sqrt 3 * (‖b‖ + ‖e‖) := hnorm3
    have h2 : ‖x - y‖ ^ 2 = 3 * ‖z‖ ^ 2 := hsq3_eq
    have h3 : ‖x - y‖ ^ 2 = 3 * (‖b‖ + ‖e‖) ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hz' : ‖z‖ = ‖b - e‖ := by
      have hzneg : z = -(b - e) := by dsimp [z]; abel
      rw [hzneg, norm_neg]
    have h4 : 3 * (‖b‖ + ‖e‖) ^ 2 = 3 * ‖b - e‖ ^ 2 := by
      rw [← h3, h2, hz']
    have h5 : (‖b‖ + ‖e‖) ^ 2 = ‖b - e‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp h5
  have hEqcf : ‖c‖ + ‖f‖ = ‖c - f‖ := by
    have h1 : ‖z - x‖ = Real.sqrt 3 * (‖c‖ + ‖f‖) := hnorm2
    have h2 : ‖z - x‖ ^ 2 = 3 * ‖y‖ ^ 2 := hsq2_eq
    have h3 : ‖z - x‖ ^ 2 = 3 * (‖c‖ + ‖f‖) ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hy' : ‖y‖ = ‖c - f‖ := by dsimp [y]
    have h4 : 3 * (‖c‖ + ‖f‖) ^ 2 = 3 * ‖c - f‖ ^ 2 := by
      rw [← h3, h2, hy']
    have h5 : (‖c‖ + ‖f‖) ^ 2 = ‖c - f‖ ^ 2 := by linarith
    exact (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp h5
  have hd_eq : d = -(‖d‖ / ‖a‖) • a := neg_smul_of_norm_sub_eq ha hEqad
  have he_eq : e = -(‖e‖ / ‖b‖) • b := neg_smul_of_norm_sub_eq hb hEqbe
  have hf_eq : f = -(‖f‖ / ‖c‖) • c := neg_smul_of_norm_sub_eq hc hEqcf
  let lam : ℝ := ‖d‖ / ‖a‖
  let mu : ℝ := ‖e‖ / ‖b‖
  let nu : ℝ := ‖f‖ / ‖c‖
  have hd_eq' : d = -lam • a := hd_eq
  have he_eq' : e = -mu • b := he_eq
  have hf_eq' : f = -nu • c := hf_eq
  have hlam_pos : 0 < lam := div_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr ha)
  have hmu_pos : 0 < mu := div_pos (norm_pos_iff.mpr he) (norm_pos_iff.mpr hb)
  have hnu_pos : 0 < nu := div_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hc)
  have hx_eq : x = (1 + lam) • a := by
    dsimp [x]
    rw [hd_eq']
    module
  have hy_eq : y = (1 + nu) • c := by
    dsimp [y]
    rw [hf_eq']
    module
  have hz_eq : z = -(1 + mu) • b := by
    dsimp [z]
    rw [he_eq']
    module
  have h1lam_pos : 0 < 1 + lam := by linarith
  have h1mu_pos : 0 < 1 + mu := by linarith
  have h1nu_pos : 0 < 1 + nu := by linarith
  have hx_ne : x ≠ 0 := by
    rw [hx_eq]
    exact smul_ne_zero_iff.mpr ⟨(by positivity : (1 + lam) ≠ 0), ha⟩
  have hy_ne : y ≠ 0 := by
    rw [hy_eq]
    exact smul_ne_zero_iff.mpr ⟨(by positivity : (1 + nu) ≠ 0), hc⟩
  have hz_ne : z ≠ 0 := by
    rw [hz_eq]
    have hneg : -(1 + mu) ≠ 0 := by
      have hlt : -(1 + mu) < 0 := by linarith
      exact ne_of_lt hlt
    exact smul_ne_zero_iff.mpr ⟨hneg, hb⟩
  obtain ⟨hxynorm, hyznorm, hxy_dot, hyz_dot, hzx_dot⟩ :=
    key_algebra x y z hsum_zero hsq1_eq hsq2_eq
  have hxnorm_ne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
  have hynorm_ne : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy_ne
  have hznorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
  have hxznorm : ‖x‖ = ‖z‖ := hxynorm.trans hyznorm
  have hratio_xy : ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) = -1 / 2 := by
    rw [hxy_dot, ← hxynorm]
    field_simp [hxnorm_ne]
  have hratio_yz : ⟪y, z⟫_ℝ / (‖y‖ * ‖z‖) = -1 / 2 := by
    rw [hyz_dot, ← hyznorm]
    field_simp [hynorm_ne]
  have hratio_zx : ⟪z, x⟫_ℝ / (‖z‖ * ‖x‖) = -1 / 2 := by
    rw [hzx_dot, ← hxznorm]
    field_simp [hznorm_ne]
  have hang_xy_yz : InnerProductGeometry.angle x y = InnerProductGeometry.angle y z :=
    angle_eq_of_ratio (by rw [hratio_xy, hratio_yz])
  have hang_yz_zx : InnerProductGeometry.angle y z = InnerProductGeometry.angle z x :=
    angle_eq_of_ratio (by rw [hratio_yz, hratio_zx])
  -- angle relations
  have ha_x : a = (1 + lam)⁻¹ • x := by
    rw [hx_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt h1lam_pos), one_smul]
  have hc_y : c = (1 + nu)⁻¹ • y := by
    rw [hy_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt h1nu_pos), one_smul]
  have hb_z : b = (-(1 + mu)⁻¹) • z := by
    rw [hz_eq, smul_smul]
    have hcoef : (-(1 + mu)⁻¹) * (-(1 + mu)) = 1 := by
      rw [neg_mul_neg]
      exact inv_mul_cancel₀ (ne_of_gt h1mu_pos)
    rw [hcoef, one_smul]
  have hd_x : d = (-(lam / (1 + lam))) • x := by
    rw [hd_eq', ha_x, smul_smul, div_eq_mul_inv]
    rw [show -lam * (1 + lam)⁻¹ = -(lam * (1 + lam)⁻¹) by ring]
  have he_z : e = (mu / (1 + mu)) • z := by
    rw [he_eq', hb_z, smul_smul, div_eq_mul_inv]
    rw [show (-mu) * (-(1 + mu)⁻¹) = mu * (1 + mu)⁻¹ by ring]
  have hf_y : f = (-(nu / (1 + nu))) • y := by
    rw [hf_eq', hc_y, smul_smul, div_eq_mul_inv]
    rw [show -nu * (1 + nu)⁻¹ = -(nu * (1 + nu)⁻¹) by ring]
  have hBCz : C - B = (-(1 + mu)⁻¹) • z := hb_z
  have hDCy : D - C = (1 + nu)⁻¹ • y := hc_y
  have hEDx : E - D = (-(lam / (1 + lam))) • x := hd_x
  have hFEz : F - E = (mu / (1 + mu)) • z := he_z
  have hAFy : A - F = (-(nu / (1 + nu))) • y := hf_y
  have hBAx : B - A = (1 + lam)⁻¹ • x := ha_x
  have hABx : A - B = (-(1 + lam)⁻¹) • x := by
    have h : A - B = -a := by dsimp [a]; abel
    rw [h, ha_x]
    module
  have hCBz : B - C = ((1 + mu)⁻¹) • z := by
    have h : B - C = -b := by dsimp [b]; abel
    rw [h, hb_z]
    module
  have hCDy : C - D = (-(1 + nu)⁻¹) • y := by
    have h : C - D = -c := by dsimp [c]; abel
    rw [h, hc_y]
    module
  have hDEx : D - E = (lam / (1 + lam)) • x := by
    have h : D - E = -d := by dsimp [d]; abel
    rw [h, hd_x]
    module
  have hEFz : E - F = (-(mu / (1 + mu))) • z := by
    have h : E - F = -e := by dsimp [e]; abel
    rw [h, he_z]
    module
  have hFAy : F - A = (nu / (1 + nu)) • y := by
    have h : F - A = -f := by dsimp [f]; abel
    rw [h, hf_y]
    module
  have hAngB : angleAt B A C = InnerProductGeometry.angle x y := by
    have h1 : (-(1 + lam)⁻¹) < 0 := by
      have hpos : 0 < (1 + lam)⁻¹ := inv_pos.mpr h1lam_pos
      linarith
    have h2 : (-(1 + mu)⁻¹) < 0 := by
      have hpos : 0 < (1 + mu)⁻¹ := inv_pos.mpr h1mu_pos
      linarith
    calc angleAt B A C = InnerProductGeometry.angle (A - B) (C - B) := rfl
      _ = InnerProductGeometry.angle ((-(1 + lam)⁻¹) • x) ((-(1 + mu)⁻¹) • z) := by
            rw [hABx, hBCz]
      _ = InnerProductGeometry.angle x z := angle_neg_smul_neg_smul h1 h2
      _ = InnerProductGeometry.angle x y := by
            rw [InnerProductGeometry.angle_comm x z, ← hang_yz_zx, ← hang_xy_yz]
  have hAngC : angleAt C B D = InnerProductGeometry.angle x y := by
    have h1 : 0 < (1 + mu)⁻¹ := inv_pos.mpr h1mu_pos
    have h2 : 0 < (1 + nu)⁻¹ := inv_pos.mpr h1nu_pos
    calc angleAt C B D = InnerProductGeometry.angle (B - C) (D - C) := rfl
      _ = InnerProductGeometry.angle (((1 + mu)⁻¹) • z) (((1 + nu)⁻¹) • y) := by
            rw [hCBz, hDCy]
      _ = InnerProductGeometry.angle z y := angle_pos_smul_pos_smul h1 h2
      _ = InnerProductGeometry.angle x y := by
            rw [InnerProductGeometry.angle_comm z y, ← hang_xy_yz]
  have hAngD : angleAt D C E = InnerProductGeometry.angle x y := by
    have h1 : (-(1 + nu)⁻¹) < 0 := by
      have hpos : 0 < (1 + nu)⁻¹ := inv_pos.mpr h1nu_pos
      linarith
    have h2 : -(lam / (1 + lam)) < 0 := by
      have hpos : 0 < lam / (1 + lam) := div_pos hlam_pos h1lam_pos
      linarith
    calc angleAt D C E = InnerProductGeometry.angle (C - D) (E - D) := rfl
      _ = InnerProductGeometry.angle ((-(1 + nu)⁻¹) • y) ((-(lam / (1 + lam))) • x) := by
            rw [hCDy, hEDx]
      _ = InnerProductGeometry.angle y x := angle_neg_smul_neg_smul h1 h2
      _ = InnerProductGeometry.angle x y := InnerProductGeometry.angle_comm y x
  have hAngE : angleAt E D F = InnerProductGeometry.angle x y := by
    have h1 : 0 < lam / (1 + lam) := div_pos hlam_pos h1lam_pos
    have h2 : 0 < mu / (1 + mu) := div_pos hmu_pos h1mu_pos
    calc angleAt E D F = InnerProductGeometry.angle (D - E) (F - E) := rfl
      _ = InnerProductGeometry.angle ((lam / (1 + lam)) • x) ((mu / (1 + mu)) • z) := by
            rw [hDEx, hFEz]
      _ = InnerProductGeometry.angle x z := angle_pos_smul_pos_smul h1 h2
      _ = InnerProductGeometry.angle x y := by
            rw [InnerProductGeometry.angle_comm x z, ← hang_yz_zx, ← hang_xy_yz]
  have hAngF : angleAt F E A = InnerProductGeometry.angle x y := by
    have h1 : -(mu / (1 + mu)) < 0 := by
      have hpos : 0 < mu / (1 + mu) := div_pos hmu_pos h1mu_pos
      linarith
    have h2 : -(nu / (1 + nu)) < 0 := by
      have hpos : 0 < nu / (1 + nu) := div_pos hnu_pos h1nu_pos
      linarith
    calc angleAt F E A = InnerProductGeometry.angle (E - F) (A - F) := rfl
      _ = InnerProductGeometry.angle ((-(mu / (1 + mu))) • z) ((-(nu / (1 + nu))) • y) := by
            rw [hEFz, hAFy]
      _ = InnerProductGeometry.angle z y := angle_neg_smul_neg_smul h1 h2
      _ = InnerProductGeometry.angle x y := by
            rw [InnerProductGeometry.angle_comm z y, ← hang_xy_yz]
  have hAngA : angleAt A F B = InnerProductGeometry.angle x y := by
    have h1 : 0 < nu / (1 + nu) := div_pos hnu_pos h1nu_pos
    have h2 : 0 < (1 + lam)⁻¹ := inv_pos.mpr h1lam_pos
    calc angleAt A F B = InnerProductGeometry.angle (F - A) (B - A) := rfl
      _ = InnerProductGeometry.angle ((nu / (1 + nu)) • y) ((1 + lam)⁻¹ • x) := by
            rw [hFAy, hBAx]
      _ = InnerProductGeometry.angle y x := angle_pos_smul_pos_smul h1 h2
      _ = InnerProductGeometry.angle x y := InnerProductGeometry.angle_comm y x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hAngB, hAngC]
  · rw [hAngC, hAngD]
  · rw [hAngD, hAngE]
  · rw [hAngE, hAngF]
  · rw [hAngF, hAngA]

end Imo2003P3
