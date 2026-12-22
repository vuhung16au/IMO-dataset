/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1998/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1998P1` -> `Imo1998P1`; `public theorem main`
-> `public theorem imo_1998_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

open scoped RealInnerProductSpace

namespace Imo1998P1

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar dot product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The signed turn at `B` along the ordered triple `A,B,C`. -/
@[expose] public def turn (A B C : Plane) : ℝ :=
  cross (B - A) (C - B)

/-- `ABCD` is a strictly convex quadrilateral in the given cyclic order.
The orientation is either counterclockwise (all turns positive) or clockwise
(all turns negative). -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  (0 < turn A B C ∧ 0 < turn B C D ∧ 0 < turn C D A ∧ 0 < turn D A B) ∨
    (turn A B C < 0 ∧ turn B C D < 0 ∧ turn C D A < 0 ∧ turn D A B < 0)

/-- `P` lies strictly inside the convex quadrilateral `ABCD`: it is strictly
on the same side of each side line as the opposite vertex. This is the
strict-interior half-plane criterion for a strictly convex quadrilateral. -/
@[expose] public def strictlyInsideQuadrilateral
    (A B C D P : Plane) : Prop :=
  (0 < cross (B - A) (P - A) ∧ 0 < cross (C - B) (P - B) ∧
      0 < cross (D - C) (P - C) ∧ 0 < cross (A - D) (P - D)) ∨
    (cross (B - A) (P - A) < 0 ∧ cross (C - B) (P - B) < 0 ∧
      cross (D - C) (P - C) < 0 ∧ cross (A - D) (P - D) < 0)

/-- Four points are concyclic when some point is equidistant from all four. -/
@[expose] public def cyclic (A B C D : Plane) : Prop :=
  ∃ O : Plane,
    dist O A = dist O B ∧ dist O B = dist O C ∧ dist O C = dist O D

/-- Twice the (unsigned) area of triangle `ABP`. -/
@[expose] public def twiceArea (A B P : Plane) : ℝ :=
  |cross (B - A) (P - A)|

/-- Complete statement of IMO 1998 Problem 1 in the coordinate model of the
Euclidean plane.

`convexQuadrilateral A B C D` encodes strict convexity and the cyclic order of
the vertices. The diagonal condition is `AC ⟂ BD`, encoded by
`dot (C - A) (D - B) = 0`; the opposite sides `AB` and `DC` are not parallel,
encoded by `cross (B - A) (C - D) ≠ 0`. The point `P` is the intersection of
the perpendicular bisectors of `AB` and `DC`: `PA = PB` and `PC = PD`.
Because the two opposite sides are not parallel, these perpendicular
bisectors meet in a unique point, so these equalities determine `P`. The
hypothesis that `P` is inside `ABCD` is `strictlyInsideQuadrilateral`.
`cyclic A B C D` means that the four vertices lie on a circle.
`twiceArea A B P = twiceArea C D P` is equality of the areas of triangles
`ABP` and `CDP` (the common factor `1/2` cancels). The conclusion is the
required equivalence. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D P : Plane,
    convexQuadrilateral A B C D →
    dot (C - A) (D - B) = 0 →
    cross (B - A) (C - D) ≠ 0 →
    dist P A = dist P B →
    dist P C = dist P D →
    strictlyInsideQuadrilateral A B C D P →
    (cyclic A B C D ↔ twiceArea A B P = twiceArea C D P)

/-! ### Proof-stage auxiliary lemmas -/

private lemma inner_eq_dot (u v : Plane) : ⟪u, v⟫ = dot u v := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, dot]
  ring

private lemma dot_self_eq_norm_sq (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [← inner_eq_dot u u]
  exact real_inner_self_eq_norm_sq u

private lemma dist_sq_dot (X Y : Plane) : dist X Y ^ 2 = dot (Y - X) (Y - X) := by
  rw [dist_eq_norm, norm_sub_rev, ← real_inner_self_eq_norm_sq, inner_eq_dot]

private lemma cross_smul_smul (c d : ℝ) (u v : Plane) :
    cross (c • u) (d • v) = c * d * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_edge_inside (X Y P : Plane) :
    cross (Y - X) (P - X) = cross (X - P) (Y - P) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma dot_sq_add_cross_sq (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  simp only [dot, cross]
  ring

private def cplx (X : Plane) : ℂ := ⟨X 0, X 1⟩

private lemma cplx_dot (u v : Plane) : ((star (cplx u)) * cplx v).re = dot u v := by
  simp [cplx, dot, Complex.mul_re, Complex.conj_re, Complex.conj_im]

private lemma cplx_cross (u v : Plane) : ((star (cplx u)) * cplx v).im = cross u v := by
  simp [cplx, cross, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma unit_star_mul (X : ℂ) (hX : Complex.normSq X = 1) : star X * X = 1 := by
  have hm := Complex.mul_conj X
  rw [hX] at hm
  rw [mul_comm]
  simpa using hm

private lemma unit_mul_star (X : ℂ) (hX : Complex.normSq X = 1) : X * star X = 1 := by
  have hm := Complex.mul_conj X
  rw [hX] at hm
  simpa using hm

private lemma cplx_normSq (u : Plane) (hu : ‖u‖ = 1) : Complex.normSq (cplx u) = 1 := by
  have h : dot u u = 1 := by rw [dot_self_eq_norm_sq, hu]; norm_num
  have h2 : Complex.normSq (cplx u) = dot u u := by
    simp [cplx, dot, Complex.normSq_apply]
  rw [h2]; exact h

private lemma cstar_mul (z w : ℂ) : star (z * w) = star z * star w := by
  simp only [Complex.star_def]
  exact map_mul (starRingEnd ℂ) z w

private lemma cadd_star (z : ℂ) : z + star z = ↑(2 * z.re) := by
  simpa only [Complex.star_def] using Complex.add_conj z

private lemma cross_identity {u v w t : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) :
    (dot u v + dot w t) * (cross v w + cross t u) +
      (dot v w + dot t u) * (cross u v + cross w t) = 0 := by
  let U : ℂ := cplx u
  let V : ℂ := cplx v
  let W : ℂ := cplx w
  let T : ℂ := cplx t
  let a : ℂ := star U * V
  let b : ℂ := star V * W
  let c : ℂ := star W * T
  let d : ℂ := star T * U
  have hU1 : U * star U = 1 := unit_mul_star U (cplx_normSq u hu)
  have hU2 : star U * U = 1 := unit_star_mul U (cplx_normSq u hu)
  have hV1 : V * star V = 1 := unit_mul_star V (cplx_normSq v hv)
  have hV2 : star V * V = 1 := unit_star_mul V (cplx_normSq v hv)
  have hW1 : W * star W = 1 := unit_mul_star W (cplx_normSq w hw)
  have hW2 : star W * W = 1 := unit_star_mul W (cplx_normSq w hw)
  have hT1 : T * star T = 1 := unit_mul_star T (cplx_normSq t ht)
  have hT2 : star T * T = 1 := unit_star_mul T (cplx_normSq t ht)
  have ha : a * star a = 1 := by
    change (star U * V) * star (star U * V) = 1
    rw [cstar_mul]
    simp only [star_star]
    calc (star U * V) * (U * star V) = (star U * U) * (V * star V) := by ring
      _ = 1 := by rw [hU2, hV1]; norm_num
  have hb : b * star b = 1 := by
    change (star V * W) * star (star V * W) = 1
    rw [cstar_mul]
    simp only [star_star]
    calc (star V * W) * (V * star W) = (star V * V) * (W * star W) := by ring
      _ = 1 := by rw [hV2, hW1]; norm_num
  have hc : c * star c = 1 := by
    change (star W * T) * star (star W * T) = 1
    rw [cstar_mul]
    simp only [star_star]
    calc (star W * T) * (W * star T) = (star W * W) * (T * star T) := by ring
      _ = 1 := by rw [hW2, hT1]; norm_num
  have hd : d * star d = 1 := by
    change (star T * U) * star (star T * U) = 1
    rw [cstar_mul]
    simp only [star_star]
    calc (star T * U) * (T * star U) = (star T * T) * (U * star U) := by ring
      _ = 1 := by rw [hT2, hU1]; norm_num
  have hprod : a * b * c * d = 1 := by
    dsimp [a, b, c, d]
    calc (star U * V) * (star V * W) * (star W * T) * (star T * U)
        = (star U * U) * (V * star V) * (W * star W) * (T * star T) := by ring
      _ = 1 := by rw [hU2, hV1, hW1, hT1]; norm_num
  have hab_star : (a * b) * star (a * b) = 1 := by
    rw [cstar_mul]
    calc a * b * (star a * star b) = (a * star a) * (b * star b) := by ring
      _ = 1 := by rw [ha, hb]; norm_num
  have hab_ne : a * b ≠ 0 := by
    intro h
    rw [h] at hab_star
    norm_num at hab_star
  have hcd1 : (a * b) * (c * d) = 1 := by
    rw [show (a * b) * (c * d) = a * b * c * d by ring, hprod]
  have hcd : c * d = star (a * b) := mul_left_cancel₀ hab_ne (by rw [hcd1, hab_star])
  have had_star : (a * d) * star (a * d) = 1 := by
    rw [cstar_mul]
    calc a * d * (star a * star d) = (a * star a) * (d * star d) := by ring
      _ = 1 := by rw [ha, hd]; norm_num
  have had_ne : a * d ≠ 0 := by
    intro h
    rw [h] at had_star
    norm_num at had_star
  have hbc1 : (a * d) * (b * c) = 1 := by
    rw [show (a * d) * (b * c) = a * b * c * d by ring, hprod]
  have hstar_ad : star (a * d) = b * c :=
    mul_left_cancel₀ had_ne (by rw [had_star, hbc1])
  have had : a * d = star (b * c) := by rw [← hstar_ad, star_star]
  have hreal : (a + c) * (b + d) = ↑(2 * (a * b).re + 2 * (a * d).re) := by
    calc (a + c) * (b + d) = a * b + a * d + c * b + c * d := by ring
      _ = a * b + a * d + b * c + star (a * b) := by rw [mul_comm c b, hcd]
      _ = a * b + star (a * b) + (a * d + star (a * d)) := by rw [hstar_ad]; ring
      _ = ↑(2 * (a * b).re) + ↑(2 * (a * d).re) := by
          rw [cadd_star, cadd_star]
      _ = ↑(2 * (a * b).re + 2 * (a * d).re) := by push_cast; ring
  have him : ((a + c) * (b + d)).im = 0 := by
    rw [hreal]
    simp
  have ha_re : a.re = dot u v := by
    dsimp [a, U, V]
    exact cplx_dot u v
  have ha_im : a.im = cross u v := by
    dsimp [a, U, V]
    exact cplx_cross u v
  have hb_re : b.re = dot v w := by
    dsimp [b, V, W]
    exact cplx_dot v w
  have hb_im : b.im = cross v w := by
    dsimp [b, V, W]
    exact cplx_cross v w
  have hc_re : c.re = dot w t := by
    dsimp [c, W, T]
    exact cplx_dot w t
  have hc_im : c.im = cross w t := by
    dsimp [c, W, T]
    exact cplx_cross w t
  have hd_re : d.re = dot t u := by
    dsimp [d, T, U]
    exact cplx_dot t u
  have hd_im : d.im = cross t u := by
    dsimp [d, T, U]
    exact cplx_cross t u
  have hMim : ((a + c) * (b + d)).im =
      (dot u v + dot w t) * (cross v w + cross t u) +
        (cross u v + cross w t) * (dot v w + dot t u) := by
    rw [Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, ha_re, ha_im, hb_re, hb_im, hc_re, hc_im, hd_re, hd_im]
  rw [hMim] at him
  linarith

private lemma core_sum_pos (A1 A2 C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (h1 : A1 ^ 2 + C1 ^ 2 = 1) (h2 : A2 ^ 2 + C2 ^ 2 = 1)
    (hA : 0 < A1 + A2) : 0 < A1 * C2 + A2 * C1 := by
  by_cases hA1 : 0 ≤ A1
  · by_cases hA2 : 0 ≤ A2
    · rcases lt_or_eq_of_le hA1 with hA1pos | hA1zero
      · have h1' : 0 < A1 * C2 := mul_pos hA1pos hC2
        have h2' : 0 ≤ A2 * C1 := mul_nonneg hA2 (le_of_lt hC1)
        linarith
      · have hA2pos : 0 < A2 := by linarith
        have h1' : 0 < A2 * C1 := mul_pos hA2pos hC1
        have h2' : 0 ≤ A1 * C2 := by rw [← hA1zero]; simp
        linarith
    · have hA2neg : A2 < 0 := lt_of_not_ge hA2
      set D := -A2 with hD
      have hDpos : 0 < D := by dsimp [D]; linarith
      have hA1gt : D < A1 := by dsimp [D]; linarith
      have hsq : A1 ^ 2 > A2 ^ 2 := by nlinarith [hA1gt, hDpos]
      have hC1sq : C1 ^ 2 < C2 ^ 2 := by nlinarith [h1, h2, hsq]
      have hC1lt : C1 < C2 := by nlinarith [hC1sq, hC1, hC2]
      have hlow : D * C1 < D * C2 := mul_lt_mul_of_pos_left hC1lt hDpos
      have hhigh : D * C2 < A1 * C2 := mul_lt_mul_of_pos_right hA1gt hC2
      have hSpos : 0 < A1 * C2 - D * C1 := by linarith
      have hSeq : A1 * C2 + A2 * C1 = A1 * C2 - D * C1 := by dsimp [D]; ring
      rw [hSeq]; exact hSpos
  · have hA1neg : A1 < 0 := lt_of_not_ge hA1
    have hA2pos : 0 < A2 := by linarith
    set D := -A1 with hD
    have hDpos : 0 < D := by dsimp [D]; linarith
    have hA2gt : D < A2 := by dsimp [D]; linarith
    have hsq : A2 ^ 2 > A1 ^ 2 := by nlinarith [hA2gt, hDpos]
    have hC2sq : C2 ^ 2 < C1 ^ 2 := by nlinarith [h1, h2, hsq]
    have hC2lt : C2 < C1 := by nlinarith [hC2sq, hC1, hC2]
    have hlow : D * C2 < D * C1 := mul_lt_mul_of_pos_left hC2lt hDpos
    have hhigh : D * C1 < A2 * C1 := mul_lt_mul_of_pos_right hA2gt hC1
    have hSpos : 0 < A2 * C1 - D * C2 := by linarith
    have hSeq : A1 * C2 + A2 * C1 = A2 * C1 - D * C2 := by dsimp [D]; ring
    rw [hSeq]; exact hSpos

private lemma sign_core_pos (A1 A2 C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2)
    (h1 : A1 ^ 2 + C1 ^ 2 = 1) (h2 : A2 ^ 2 + C2 ^ 2 = 1) :
    (A1 + A2 = 0 ↔ A1 * C2 + A2 * C1 = 0) ∧
      (A1 + A2 ≠ 0 → 0 < (A1 + A2) * (A1 * C2 + A2 * C1)) := by
  have hpos_sum : 0 < A1 + A2 → 0 < A1 * C2 + A2 * C1 :=
    fun h => core_sum_pos A1 A2 C1 C2 hC1 hC2 h1 h2 h
  have hneg_sum : A1 + A2 < 0 → A1 * C2 + A2 * C1 < 0 := by
    intro h
    have h1' : (-A1) ^ 2 + C1 ^ 2 = 1 := by nlinarith [h1]
    have h2' : (-A2) ^ 2 + C2 ^ 2 = 1 := by nlinarith [h2]
    have hpos := core_sum_pos (-A1) (-A2) C1 C2 hC1 hC2 h1' h2' (by linarith)
    linarith
  constructor
  · constructor
    · intro hA
      have hA2 : A2 = -A1 := by linarith
      have hA1sq : A1 ^ 2 = A2 ^ 2 := by rw [hA2]; ring
      have hsq : C1 ^ 2 = C2 ^ 2 := by linarith
      have hCeq : C1 = C2 := by
        have h : (C1 - C2) * (C1 + C2) = 0 := by nlinarith [hsq]
        rcases mul_eq_zero.mp h with h' | h'
        · linarith
        · linarith
      rw [hA2, hCeq]; ring
    · intro hS
      by_contra hA
      rcases lt_or_gt_of_ne hA with hneg | hpos
      · have hSneg := hneg_sum hneg
        linarith
      · have hSpos := hpos_sum hpos
        linarith
  · intro hAne
    rcases lt_or_gt_of_ne hAne with hneg | hpos
    · have hSneg := hneg_sum hneg
      nlinarith
    · have hSpos := hpos_sum hpos
      nlinarith

private lemma key_algebra
    {A1 A2 B1 B2 C1 C2 C3 C4 k σ : ℝ}
    (hσ2 : σ * σ = 1)
    (hC1 : 0 < σ * C1) (hC2 : 0 < σ * C2) (hC3 : 0 < σ * C3) (hC4 : 0 < σ * C4)
    (h1 : A1 ^ 2 + C1 ^ 2 = 1) (h2 : A2 ^ 2 + C2 ^ 2 = 1)
    (h3 : B1 ^ 2 + C3 ^ 2 = 1) (h4 : B2 ^ 2 + C4 ^ 2 = 1)
    (hid : (A1 + A2) * (C3 + C4) + (B1 + B2) * (C1 + C2) = 0)
    (hperp : A1 + k ^ 2 * A2 = k * (B1 + B2))
    (hk : 0 < k) :
    (k = 1 ↔ C1 = k ^ 2 * C2) := by
  let C1' : ℝ := σ * C1
  let C2' : ℝ := σ * C2
  let C3' : ℝ := σ * C3
  let C4' : ℝ := σ * C4
  have hσsq : σ ^ 2 = 1 := by rw [sq, hσ2]
  have hC1' : 0 < C1' := hC1
  have hC2' : 0 < C2' := hC2
  have hC3' : 0 < C3' := hC3
  have hC4' : 0 < C4' := hC4
  have h1' : A1 ^ 2 + C1' ^ 2 = 1 := by
    dsimp [C1']; rw [mul_pow, hσsq, one_mul]; exact h1
  have h2' : A2 ^ 2 + C2' ^ 2 = 1 := by
    dsimp [C2']; rw [mul_pow, hσsq, one_mul]; exact h2
  have h3' : B1 ^ 2 + C3' ^ 2 = 1 := by
    dsimp [C3']; rw [mul_pow, hσsq, one_mul]; exact h3
  have h4' : B2 ^ 2 + C4' ^ 2 = 1 := by
    dsimp [C4']; rw [mul_pow, hσsq, one_mul]; exact h4
  have hid' : (A1 + A2) * (C3' + C4') + (B1 + B2) * (C1' + C2') = 0 := by
    calc (A1 + A2) * (C3' + C4') + (B1 + B2) * (C1' + C2')
        = σ * ((A1 + A2) * (C3 + C4) + (B1 + B2) * (C1 + C2)) := by
          dsimp [C1', C2', C3', C4']; ring
      _ = 0 := by rw [hid, mul_zero]
  have harea_iff : C1 = k ^ 2 * C2 ↔ C1' = k ^ 2 * C2' := by
    constructor
    · intro h; dsimp [C1', C2']; rw [h]; ring
    · intro h
      calc C1 = (σ * σ) * C1 := by rw [hσ2, one_mul]
        _ = σ * C1' := by dsimp [C1']; ring
        _ = σ * (k ^ 2 * C2') := by rw [h]
        _ = k ^ 2 * (σ * C2') := by ring
        _ = k ^ 2 * (σ * (σ * C2)) := by dsimp [C2']
        _ = k ^ 2 * ((σ * σ) * C2) := by ring
        _ = k ^ 2 * C2 := by rw [hσ2, one_mul]
  have hPpos : 0 < C1' + C2' := by linarith
  have hQpos : 0 < C3' + C4' := by linarith
  have hsign := sign_core_pos A1 A2 C1' C2' hC1' hC2' h1' h2'
  constructor
  · intro hk1
    have hAB : A1 + A2 = B1 + B2 := by
      have h := hperp
      rw [hk1] at h
      simpa using h
    have hA0 : A1 + A2 = 0 := by
      have hsum : 0 < (C1' + C2') + (C3' + C4') := by linarith
      have h : (A1 + A2) * (C3' + C4') + (A1 + A2) * (C1' + C2') = 0 := by
        have hh := hid'
        rw [← hAB] at hh
        exact hh
      have h' : (A1 + A2) * ((C1' + C2') + (C3' + C4')) = 0 := by
        rw [mul_add]; linarith [h]
      rcases mul_eq_zero.mp h' with hzero | hsumzero
      · exact hzero
      · linarith
    have hA2 : A2 = -A1 := by linarith
    have hA1sq : A1 ^ 2 = A2 ^ 2 := by rw [hA2]; ring
    have hsq : C1' ^ 2 = C2' ^ 2 := by linarith
    have hC'eq : C1' = C2' := by
      have hdiff : C1' ^ 2 - C2' ^ 2 = 0 := by linarith
      have hprod : (C1' - C2') * (C1' + C2') = 0 := by
        calc (C1' - C2') * (C1' + C2') = C1' ^ 2 - C2' ^ 2 := by ring
          _ = 0 := hdiff
      rcases mul_eq_zero.mp hprod with hsub | hsum'
      · linarith
      · linarith
    rw [hk1]
    have hC1k : C1 = k ^ 2 * C2 := harea_iff.mpr (by
      rw [hk1]; norm_num; exact hC'eq)
    rw [hk1] at hC1k
    simpa using hC1k
  · intro hC1k
    have hC'eq : C1' = k ^ 2 * C2' := harea_iff.mp hC1k
    have hA0 : A1 + A2 = 0 := by
      by_contra hAne
      have hPne : C1' + C2' ≠ 0 := ne_of_gt hPpos
      have hBformula : (B1 + B2) = -((A1 + A2) * (C3' + C4')) / (C1' + C2') := by
        field_simp [hPne]
        linarith [hid']
      have hABneg : (A1 + A2) * (B1 + B2) < 0 := by
        rw [hBformula]
        have hnum : 0 < (A1 + A2) ^ 2 * (C3' + C4') :=
          mul_pos (pow_two_pos_of_ne_zero hAne) hQpos
        have hdiv : 0 < (A1 + A2) ^ 2 * (C3' + C4') / (C1' + C2') := div_pos hnum hPpos
        have hrewrite : (A1 + A2) * (-((A1 + A2) * (C3' + C4')) / (C1' + C2')) =
            -((A1 + A2) ^ 2 * (C3' + C4') / (C1' + C2')) := by ring
        rw [hrewrite]
        linarith
      have hSval : A1 * C2' + A2 * C1' = k * C2' * (B1 + B2) := by
        calc A1 * C2' + A2 * C1' = C2' * (A1 + k ^ 2 * A2) := by rw [hC'eq]; ring
          _ = C2' * (k * (B1 + B2)) := by rw [hperp]
          _ = k * C2' * (B1 + B2) := by ring
      have hneg : (A1 + A2) * (A1 * C2' + A2 * C1') < 0 := by
        rw [hSval]
        have hrewrite : (A1 + A2) * (k * C2' * (B1 + B2)) =
            k * C2' * ((A1 + A2) * (B1 + B2)) := by ring
        rw [hrewrite]
        exact mul_neg_of_pos_of_neg (mul_pos hk hC2') hABneg
      have hSpos : 0 < (A1 + A2) * (A1 * C2' + A2 * C1') := hsign.2 hAne
      linarith
    have hA2 : A2 = -A1 := by linarith
    have hB0 : B1 + B2 = 0 := by
      have h := hid'
      rw [hA0, zero_mul, zero_add] at h
      rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · linarith [hPpos]
    have hperp0 : A1 + k ^ 2 * A2 = 0 := by
      rw [hB0] at hperp
      simpa using hperp
    have hA1eq : A1 * (1 - k ^ 2) = 0 := by
      have h := hperp0
      rw [hA2] at h
      linear_combination h
    rcases mul_eq_zero.mp hA1eq with hA1zero | hk2
    · have hA2zero : A2 = 0 := by linarith
      have hC1sq : C1' ^ 2 = 1 := by
        rw [hA1zero] at h1'
        simpa using h1'
      have hC2sq : C2' ^ 2 = 1 := by
        rw [hA2zero] at h2'
        simpa using h2'
      have hC1one : C1' = 1 := by
        rcases sq_eq_one_iff.mp hC1sq with h | h
        · exact h
        · linarith
      have hC2one : C2' = 1 := by
        rcases sq_eq_one_iff.mp hC2sq with h | h
        · exact h
        · linarith
      have hk2eq : k ^ 2 = 1 := by
        rw [hC1one, hC2one] at hC'eq
        simpa using hC'eq.symm
      rcases sq_eq_one_iff.mp hk2eq with h | h
      · exact h
      · linarith
    · have hk2eq : k ^ 2 = 1 := by linarith
      rcases sq_eq_one_iff.mp hk2eq with h | h
      · exact h
      · linarith

private lemma neg_of_pos_mul_neg {a b : ℝ} (ha : 0 < a) (h : a * b < 0) : b < 0 := by
  by_contra hb
  have hb' : 0 ≤ b := le_of_not_gt hb
  have : 0 ≤ a * b := mul_nonneg (le_of_lt ha) hb'
  linarith

private lemma eq_zero_of_dot_eq_zero_of_dot_eq_zero {x U V : Plane}
    (hdet : cross U V ≠ 0) (hU : dot x U = 0) (hV : dot x V = 0) : x = 0 := by
  have hx0 : x 0 = 0 := by
    have h : x 0 * cross U V = 0 := by
      have h1 : x 0 * U 0 + x 1 * U 1 = 0 := hU
      have h2 : x 0 * V 0 + x 1 * V 1 = 0 := hV
      have h3 : (x 0 * U 0 + x 1 * U 1) * V 1 - (x 0 * V 0 + x 1 * V 1) * U 1 = 0 := by
        rw [h1, h2]; ring
      have h4 : (x 0 * U 0 + x 1 * U 1) * V 1 - (x 0 * V 0 + x 1 * V 1) * U 1 =
          x 0 * cross U V := by
        simp only [cross]; ring
      rw [h4] at h3; exact h3
    exact (mul_eq_zero.mp h).resolve_right hdet
  have hx1 : x 1 = 0 := by
    have h : x 1 * cross U V = 0 := by
      have h1 : x 0 * U 0 + x 1 * U 1 = 0 := hU
      have h2 : x 0 * V 0 + x 1 * V 1 = 0 := hV
      have h3 : (x 0 * V 0 + x 1 * V 1) * U 0 - (x 0 * U 0 + x 1 * U 1) * V 0 = 0 := by
        rw [h1, h2]; ring
      have h4 : (x 0 * V 0 + x 1 * V 1) * U 0 - (x 0 * U 0 + x 1 * U 1) * V 0 =
          x 1 * cross U V := by
        simp only [cross]; ring
      rw [h4] at h3; exact h3
    exact (mul_eq_zero.mp h).resolve_right hdet
  ext i
  fin_cases i
  · exact hx0
  · exact hx1

public theorem imo_1998_p1 : statement := by
  intro A B C D P hconv hperp hpar hPA hPC hinside
  let a : Plane := A - P
  let b : Plane := B - P
  let c : Plane := C - P
  let d : Plane := D - P
  have hcross : (0 < cross a b ∧ 0 < cross b c ∧ 0 < cross c d ∧ 0 < cross d a) ∨
      (cross a b < 0 ∧ cross b c < 0 ∧ cross c d < 0 ∧ cross d a < 0) := by
    have h := hinside
    unfold strictlyInsideQuadrilateral at h
    have hc1 : cross (B - A) (P - A) = cross a b := by
      dsimp [a, b]; rw [cross_edge_inside]
    have hc2 : cross (C - B) (P - B) = cross b c := by
      dsimp [b, c]; rw [cross_edge_inside]
    have hc3 : cross (D - C) (P - C) = cross c d := by
      dsimp [c, d]; rw [cross_edge_inside]
    have hc4 : cross (A - D) (P - D) = cross d a := by
      dsimp [d, a]; rw [cross_edge_inside]
    rw [hc1, hc2, hc3, hc4] at h
    exact h
  have ha_ne : a ≠ 0 := by
    intro h0
    rcases hcross with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
    · rw [h0] at h1; simp [cross] at h1
    · rw [h0] at h1; simp [cross] at h1
  have hc_ne : c ≠ 0 := by
    intro h0
    rcases hcross with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
    · rw [h0] at h3; simp [cross] at h3
    · rw [h0] at h3; simp [cross] at h3
  set r : ℝ := ‖a‖ with hr
  set s : ℝ := ‖c‖ with hs
  have hrpos : 0 < r := by rw [hr]; exact norm_pos_iff.mpr ha_ne
  have hspos : 0 < s := by rw [hs]; exact norm_pos_iff.mpr hc_ne
  have hdist_a_norm : dist P A = ‖a‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hdist_b_norm : dist P B = ‖b‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hdist_c_norm : dist P C = ‖c‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hdist_d_norm : dist P D = ‖d‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hnorm_ab : ‖a‖ = ‖b‖ := by
    have h := hPA
    rw [hdist_a_norm, hdist_b_norm] at h
    exact h
  have hnorm_cd : ‖c‖ = ‖d‖ := by
    have h := hPC
    rw [hdist_c_norm, hdist_d_norm] at h
    exact h
  have hdist_a : dist P A = r := by rw [hdist_a_norm, ← hr]
  have hdist_b : dist P B = r := by rw [hdist_b_norm, ← hnorm_ab, ← hr]
  have hdist_c : dist P C = s := by rw [hdist_c_norm, ← hs]
  have hdist_d : dist P D = s := by rw [hdist_d_norm, ← hnorm_cd, ← hs]
  let u : Plane := r⁻¹ • a
  let v : Plane := r⁻¹ • b
  let w : Plane := s⁻¹ • c
  let t : Plane := s⁻¹ • d
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, ← hr, inv_mul_cancel₀ hrpos.ne']
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, ← hnorm_ab, ← hr,
      inv_mul_cancel₀ hrpos.ne']
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hspos, ← hs, inv_mul_cancel₀ hspos.ne']
  have ht : ‖t‖ = 1 := by
    dsimp [t]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hspos, ← hnorm_cd, ← hs,
      inv_mul_cancel₀ hspos.ne']
  have ha_eq : a = r • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  have hb_eq : b = r • v := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
  have hc_eq : c = s • w := by
    dsimp [w]
    rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hd_eq : d = s • t := by
    dsimp [t]
    rw [smul_smul, mul_inv_cancel₀ hspos.ne', one_smul]
  have hcross_ab : cross a b = (r * r) * cross u v := by
    rw [ha_eq, hb_eq, cross_smul_smul]
  have hcross_bc : cross b c = (r * s) * cross v w := by
    rw [hb_eq, hc_eq, cross_smul_smul]
  have hcross_cd : cross c d = (s * s) * cross w t := by
    rw [hc_eq, hd_eq, cross_smul_smul]
  have hcross_da : cross d a = (s * r) * cross t u := by
    rw [hd_eq, ha_eq, cross_smul_smul]
  let C1 : ℝ := cross u v
  let C2 : ℝ := cross w t
  let C3 : ℝ := cross v w
  let C4 : ℝ := cross t u
  have hCpos : (0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4) ∨
      (C1 < 0 ∧ C2 < 0 ∧ C3 < 0 ∧ C4 < 0) := by
    rcases hcross with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := h1; rw [hcross_ab] at this
        exact (mul_pos_iff_of_pos_left (mul_pos hrpos hrpos)).mp this
      · have := h3; rw [hcross_cd] at this
        exact (mul_pos_iff_of_pos_left (mul_pos hspos hspos)).mp this
      · have := h2; rw [hcross_bc] at this
        exact (mul_pos_iff_of_pos_left (mul_pos hrpos hspos)).mp this
      · have := h4; rw [hcross_da] at this
        exact (mul_pos_iff_of_pos_left (mul_pos hspos hrpos)).mp this
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := h1; rw [hcross_ab] at this
        exact neg_of_pos_mul_neg (mul_pos hrpos hrpos) this
      · have := h3; rw [hcross_cd] at this
        exact neg_of_pos_mul_neg (mul_pos hspos hspos) this
      · have := h2; rw [hcross_bc] at this
        exact neg_of_pos_mul_neg (mul_pos hrpos hspos) this
      · have := h4; rw [hcross_da] at this
        exact neg_of_pos_mul_neg (mul_pos hspos hrpos) this
  have hu_self : dot u u = 1 := by rw [dot_self_eq_norm_sq, hu]; norm_num
  have hv_self : dot v v = 1 := by rw [dot_self_eq_norm_sq, hv]; norm_num
  have hw_self : dot w w = 1 := by rw [dot_self_eq_norm_sq, hw]; norm_num
  have ht_self : dot t t = 1 := by rw [dot_self_eq_norm_sq, ht]; norm_num
  let A1 : ℝ := dot u v
  let A2 : ℝ := dot w t
  let B1 : ℝ := dot v w
  let B2 : ℝ := dot t u
  have hunit1 : A1 ^ 2 + C1 ^ 2 = 1 := by
    have h := dot_sq_add_cross_sq u v
    dsimp [A1, C1] at h ⊢
    rw [hu_self, hv_self] at h
    simpa using h
  have hunit2 : A2 ^ 2 + C2 ^ 2 = 1 := by
    have h := dot_sq_add_cross_sq w t
    dsimp [A2, C2] at h ⊢
    rw [hw_self, ht_self] at h
    simpa using h
  have hunit3 : B1 ^ 2 + C3 ^ 2 = 1 := by
    have h := dot_sq_add_cross_sq v w
    dsimp [B1, C3] at h ⊢
    rw [hv_self, hw_self] at h
    simpa using h
  have hunit4 : B2 ^ 2 + C4 ^ 2 = 1 := by
    have h := dot_sq_add_cross_sq t u
    dsimp [B2, C4] at h ⊢
    rw [ht_self, hu_self] at h
    simpa using h
  have hid : (A1 + A2) * (C3 + C4) + (B1 + B2) * (C1 + C2) = 0 := by
    have h := cross_identity hu hv hw ht
    simpa [A1, A2, B1, B2, C1, C2, C3, C4] using h
  have hCA : C - A = s • w - r • u := by
    have h : C - A = c - a := by dsimp [c, a]; abel
    rw [h, hc_eq, ha_eq]
  have hDB : D - B = s • t - r • v := by
    have h : D - B = d - b := by dsimp [d, b]; abel
    rw [h, hd_eq, hb_eq]
  have hperp' : dot (s • w - r • u) (s • t - r • v) = 0 := by
    rw [← hCA, ← hDB]; exact hperp
  have hperp_expand : s * s * A2 + r * r * A1 - r * s * (B1 + B2) = 0 := by
    have hdot : dot (s • w - r • u) (s • t - r • v) =
        s * s * A2 + r * r * A1 - r * s * (B1 + B2) := by
      simp only [dot, A1, A2, B1, B2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rwa [hdot] at hperp'
  let k : ℝ := s / r
  have hk : 0 < k := div_pos hspos hrpos
  have hsk : s = k * r := by
    dsimp [k]
    rw [div_mul_cancel₀ _ hrpos.ne']
  have hperp_k : A1 + k ^ 2 * A2 = k * (B1 + B2) := by
    have h := hperp_expand
    rw [hsk] at h
    have hfac : r ^ 2 * (A1 + k ^ 2 * A2 - k * (B1 + B2)) = 0 := by
      linear_combination h
    have hr2ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hrpos.ne'
    have hz := (mul_eq_zero.mp hfac).resolve_left hr2ne
    linarith
  have hABarea : twiceArea A B P = r * r * |C1| := by
    have hca : cross (B - A) (P - A) = cross a b := by
      dsimp [a, b]; rw [cross_edge_inside]
    unfold twiceArea
    rw [hca, hcross_ab, abs_mul, abs_of_pos (mul_pos hrpos hrpos)]
  have hCDarea : twiceArea C D P = s * s * |C2| := by
    have hcd : cross (D - C) (P - C) = cross c d := by
      dsimp [c, d]; rw [cross_edge_inside]
    unfold twiceArea
    rw [hcd, hcross_cd, abs_mul, abs_of_pos (mul_pos hspos hspos)]
  let σ : ℝ := if 0 < C1 then 1 else -1
  have hσ2 : σ * σ = 1 := by
    by_cases h : 0 < C1
    · simp [σ, h]
    · simp [σ, h]
  have hσpos_all : 0 < σ * C1 ∧ 0 < σ * C2 ∧ 0 < σ * C3 ∧ 0 < σ * C4 := by
    rcases hCpos with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · have hσ1 : σ = 1 := by simp [σ, h1]
      rw [hσ1]
      simpa using And.intro h1 (And.intro h2 (And.intro h3 h4))
    · have hnot : ¬ 0 < C1 := by linarith
      have hσ1 : σ = -1 := by simp [σ, hnot]
      rw [hσ1]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [neg_one_mul]; linarith)
  have hσabs1 : |C1| = σ * C1 := by
    rcases hCpos with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩
    · have hσ1 : σ = 1 := by simp [σ, h1]
      rw [hσ1, abs_of_pos h1]; ring
    · have hnot : ¬ 0 < C1 := by linarith
      have hσ1 : σ = -1 := by simp [σ, hnot]
      rw [hσ1, abs_of_neg h1]; ring
  have hσabs2 : |C2| = σ * C2 := by
    rcases hCpos with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
    · have hσ1 : σ = 1 := by simp [σ, h1]
      rw [hσ1, abs_of_pos h2]; ring
    · have hnot : ¬ 0 < C1 := by linarith
      have hσ1 : σ = -1 := by simp [σ, hnot]
      rw [hσ1, abs_of_neg h2]; ring
  have harea_iff : twiceArea A B P = twiceArea C D P ↔ C1 = k ^ 2 * C2 := by
    rw [hABarea, hCDarea]
    have hsk2 : s * s = k ^ 2 * (r * r) := by rw [hsk]; ring
    rw [hsk2, hσabs1, hσabs2]
    have hr2pos : 0 < r * r := mul_pos hrpos hrpos
    have hr2ne : r * r ≠ 0 := ne_of_gt hr2pos
    constructor
    · intro h
      have h' : r * r * (σ * C1) = r * r * (k ^ 2 * (σ * C2)) := by
        linear_combination h
      have h'' : σ * C1 = k ^ 2 * (σ * C2) := mul_left_cancel₀ hr2ne h'
      calc C1 = (σ * σ) * C1 := by rw [hσ2, one_mul]
        _ = σ * (σ * C1) := by ring
        _ = σ * (k ^ 2 * (σ * C2)) := by rw [h'']
        _ = k ^ 2 * C2 * (σ * σ) := by ring
        _ = k ^ 2 * C2 := by rw [hσ2, mul_one]
    · intro h
      have h'' : σ * C1 = k ^ 2 * (σ * C2) := by
        calc σ * C1 = σ * (k ^ 2 * C2) := by rw [h]
          _ = k ^ 2 * (σ * C2) := by ring
      have h' : r * r * (σ * C1) = r * r * (k ^ 2 * (σ * C2)) := by rw [h'']
      linear_combination h'
  have hcyc_rs : cyclic A B C D ↔ r = s := by
    constructor
    · rintro ⟨O, hOA, hOB, hOC⟩
      let x : Plane := O - P
      have hsqAB : dot (a - x) (a - x) = dot (b - x) (b - x) := by
        have h := congrArg (fun t : ℝ => t ^ 2) hOA
        simp only [dist_sq_dot] at h
        have hA : A - O = a - x := by dsimp [a, x]; abel
        have hB : B - O = b - x := by dsimp [b, x]; abel
        rwa [hA, hB] at h
      have hdota : dot a a = dot b b := by
        rw [dot_self_eq_norm_sq, dot_self_eq_norm_sq, hnorm_ab]
      have hdot1 : dot x (b - a) = 0 := by
        have hdiff : dot (a - x) (a - x) - dot (b - x) (b - x) = 0 := by linarith
        have hexpr : dot (a - x) (a - x) - dot (b - x) (b - x) =
            dot a a - dot b b + 2 * dot x (b - a) := by
          simp only [dot, PiLp.sub_apply]; ring
        rw [hexpr] at hdiff
        linarith
      have hsqCD : dot (c - x) (c - x) = dot (d - x) (d - x) := by
        have h := congrArg (fun t : ℝ => t ^ 2) hOC
        simp only [dist_sq_dot] at h
        have hC : C - O = c - x := by dsimp [c, x]; abel
        have hD : D - O = d - x := by dsimp [d, x]; abel
        rwa [hC, hD] at h
      have hdotc : dot c c = dot d d := by
        rw [dot_self_eq_norm_sq, dot_self_eq_norm_sq, hnorm_cd]
      have hdot2 : dot x (d - c) = 0 := by
        have hdiff : dot (c - x) (c - x) - dot (d - x) (d - x) = 0 := by linarith
        have hexpr : dot (c - x) (c - x) - dot (d - x) (d - x) =
            dot c c - dot d d + 2 * dot x (d - c) := by
          simp only [dot, PiLp.sub_apply]; ring
        rw [hexpr] at hdiff
        linarith
      have hpar' : cross (b - a) (d - c) ≠ 0 := by
        intro hz
        apply hpar
        have hBA : B - A = b - a := by dsimp [a, b]; abel
        have hCD : C - D = -(d - c) := by dsimp [c, d]; abel
        rw [hBA, hCD]
        have hcr : cross (b - a) (-(d - c)) = -cross (b - a) (d - c) := by
          simp only [cross, PiLp.neg_apply]; ring
        rw [hcr, hz]
        ring
      have hx0 : x = 0 := eq_zero_of_dot_eq_zero_of_dot_eq_zero hpar' hdot1 hdot2
      have hOP : O = P := by
        dsimp [x] at hx0
        exact sub_eq_zero.mp hx0
      rw [hOP] at hOA hOB hOC
      have hAC : dist P A = dist P C := by rw [hOA, hOB]
      rw [hdist_a, hdist_c] at hAC
      exact hAC
    · intro hrs
      refine ⟨P, hPA, ?_, hPC⟩
      rw [hdist_b, hdist_c, hrs]
  have hk1_rs : r = s ↔ k = 1 := by
    constructor
    · intro h
      dsimp [k]
      rw [h]
      exact div_self hspos.ne'
    · intro h
      have hk' : s / r = 1 := by simpa [k] using h
      exact ((div_eq_one_iff_eq hrpos.ne').mp hk').symm
  have hkey := key_algebra (A1 := A1) (A2 := A2) (B1 := B1) (B2 := B2)
    (C1 := C1) (C2 := C2) (C3 := C3) (C4 := C4) (k := k) (σ := σ)
    hσ2 hσpos_all.1 hσpos_all.2.1 hσpos_all.2.2.1 hσpos_all.2.2.2
    hunit1 hunit2 hunit3 hunit4 hid hperp_k hk
  have hcyc_k : cyclic A B C D ↔ k = 1 := hcyc_rs.trans hk1_rs
  have harea_k : twiceArea A B P = twiceArea C D P ↔ k = 1 := harea_iff.trans hkey.symm
  exact hcyc_k.trans harea_k.symm

end Imo1998P1
