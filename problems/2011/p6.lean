/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2011/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2011P6` -> `Imo2011P6`; `public theorem main`
-> `public theorem imo_2011_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.Basic

namespace Imo2011P6

/-- The Euclidean plane, represented by the complex numbers. -/
public abbrev Plane := ℂ

/-- The signed area (two-dimensional cross product) of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u.re * v.re + u.im * v.im

/-- Three points are non-collinear when the cross product of two side vectors
is nonzero. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- A triangle is acute when it is non-degenerate and the dot product of the
two side vectors at each vertex is positive. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
    0 < dot (A - C) (B - C)

/-- Euclidean distance in the complex plane. -/
@[expose] public noncomputable def dist (A B : Plane) : ℝ :=
  ‖B - A‖

/-- `O` is the centre of a circle of positive radius `R` through the
non-collinear points `A,B,C`: this is the circumcircle of triangle `ABC`. -/
@[expose] public noncomputable def isCircumcircle
    (O : Plane) (R : ℝ) (A B C : Plane) : Prop :=
  0 < R ∧ noncollinear A B C ∧
    dist O A = R ∧ dist O B = R ∧ dist O C = R

/-- Two circles with centres `O,O'` and positive radii `R,R'` are tangent when
their centres are at distance `R + R'` (external tangency) or `|R - R'|`
(internal tangency). -/
@[expose] public noncomputable def circlesTangent
    (O : Plane) (R : ℝ) (O' : Plane) (R' : ℝ) : Prop :=
  0 < R ∧ 0 < R' ∧
    (dist O O' = R + R' ∨ dist O O' = |R - R'|)

/-- Reflection of a point `Z` in the line through the distinct points `U,V`.
If `U = V` the formula is not used; the definition returns `Z` in that
degenerate case. -/
@[expose] public noncomputable def reflectPoint
    (U V Z : Plane) : Plane :=
  if U = V then Z else U + (V - U) * star ((Z - U) / (V - U))

/-- Reflection of the line through `P,Q` in the line through `U,V`. -/
@[expose] public noncomputable def reflectLine
    (U V P Q : Plane) : Plane × Plane :=
  (reflectPoint U V P, reflectPoint U V Q)

/-- `Z` lies on the line through the two points encoded by `l`. -/
@[expose] public def onLine (l : Plane × Plane) (Z : Plane) : Prop :=
  cross (l.2 - l.1) (Z - l.1) = 0

/-- The intersection of two lines encoded by pairs of points. The formula is
the standard determinant solution; if the two lines are parallel the
denominator is zero, and the statement below separately requires the computed
point to lie on both lines. -/
@[expose] public noncomputable def lineInter
    (l1 l2 : Plane × Plane) : Plane :=
  let p1 := l1.1
  let p2 := l1.2
  let q1 := l2.1
  let q2 := l2.2
  let u := p2 - p1
  let v := q2 - q1
  p1 + ((cross (q1 - p1) v / cross u v : ℝ) : ℂ) * u

/-- Complete statement of IMO 2011 Problem 6.

Points are represented in the complex plane. `ABC` is an acute triangle and
`O,R` describe its circumcircle `Γ`. A tangent line to `Γ` is represented by
its tangency point `T` on `Γ` and a nonzero direction vector `v` perpendicular
to the radius `OT`; the line is through `T` and `T+v`. The lines `ℓ_a,ℓ_b,ℓ_c`
are obtained by reflecting this line in `BC,CA,AB`. Their pairwise
intersections `A',B',C'` are required to lie on the corresponding reflected
lines, and the conclusion is that the circumcircle of `A'B'C'` is tangent to
`Γ` (internally or externally). -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (A B C O : Plane) (R : ℝ) (T v : Plane),
    acuteTriangle A B C →
    isCircumcircle O R A B C →
    v ≠ 0 →
    dist O T = R →
    dot (T - O) v = 0 →
    let lta := reflectLine B C T (T + v)
    let ltb := reflectLine C A T (T + v)
    let ltc := reflectLine A B T (T + v)
    let A' := lineInter ltb ltc
    let B' := lineInter lta ltc
    let C' := lineInter lta ltb
    onLine ltb A' ∧ onLine ltc A' ∧
    onLine lta B' ∧ onLine ltc B' ∧
    onLine lta C' ∧ onLine ltb C' ∧
    ∃ O' : Plane, ∃ R' : ℝ,
      isCircumcircle O' R' A' B' C' ∧
      circlesTangent O R O' R'

/-! ### Similarity and scaling lemmas -/

private lemma cross_mul_left (s u v : Plane) :
    cross (s * u) (s * v) = Complex.normSq s * cross u v := by
  simp [cross, Complex.normSq_apply]
  ring

private lemma dot_mul_left (s u v : Plane) :
    dot (s * u) (s * v) = Complex.normSq s * dot u v := by
  simp [dot, Complex.normSq_apply]
  ring

private lemma noncollinear_affine {O s A B C : Plane} (hs : s ≠ 0) :
    noncollinear (O + s * A) (O + s * B) (O + s * C) ↔ noncollinear A B C := by
  have hns : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have hsub1 : O + s * B - (O + s * A) = s * (B - A) := by ring
  have hsub2 : O + s * C - (O + s * A) = s * (C - A) := by ring
  simp only [noncollinear, hsub1, hsub2, cross_mul_left, ne_eq, mul_eq_zero, hns, false_or]

private lemma acuteTriangle_affine {O s A B C : Plane} (hs : s ≠ 0) :
    acuteTriangle (O + s * A) (O + s * B) (O + s * C) ↔ acuteTriangle A B C := by
  have hpos : 0 < Complex.normSq s := Complex.normSq_pos.mpr hs
  have h1 : O + s * B - (O + s * A) = s * (B - A) := by ring
  have h2 : O + s * C - (O + s * A) = s * (C - A) := by ring
  have h3 : O + s * A - (O + s * B) = s * (A - B) := by ring
  have h4 : O + s * C - (O + s * B) = s * (C - B) := by ring
  have h5 : O + s * A - (O + s * C) = s * (A - C) := by ring
  have h6 : O + s * B - (O + s * C) = s * (B - C) := by ring
  simp only [acuteTriangle, noncollinear_affine hs, h1, h2, h3, h4, h5, h6,
    dot_mul_left, mul_pos_iff_of_pos_left hpos]

private lemma dist_affine (O s A B : Plane) :
    dist (O + s * A) (O + s * B) = ‖s‖ * dist A B := by
  have h : O + s * B - (O + s * A) = s * (B - A) := by ring
  simp [dist, h, Complex.norm_mul]

private lemma isCircumcircle_affine {O s o a b c : Plane} {r : ℝ} (hs : s ≠ 0) :
    isCircumcircle (O + s * o) (‖s‖ * r) (O + s * a) (O + s * b) (O + s * c) ↔
      isCircumcircle o r a b c := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  simp only [isCircumcircle, noncollinear_affine hs, dist_affine,
    mul_pos_iff_of_pos_left hpos, mul_eq_mul_left_iff, hpos.ne', or_false]

private lemma circlesTangent_affine {O s o o' : Plane} {r r' : ℝ} (hs : s ≠ 0) :
    circlesTangent (O + s * o) (‖s‖ * r) (O + s * o') (‖s‖ * r') ↔
      circlesTangent o r o' r' := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have habs : |‖s‖ * r - ‖s‖ * r'| = ‖s‖ * |r - r'| := by
    rw [← mul_sub, abs_mul, abs_of_pos hpos]
  simp only [circlesTangent, dist_affine, mul_pos_iff_of_pos_left hpos,
    ← mul_add, habs, mul_eq_mul_left_iff, hpos.ne', or_false]

private lemma reflectPoint_affine {O s u v z : Plane} (hs : s ≠ 0) :
    reflectPoint (O + s * u) (O + s * v) (O + s * z) = O + s * reflectPoint u v z := by
  by_cases huv : u = v
  · subst huv; simp [reflectPoint]
  · have hUV : O + s * u ≠ O + s * v := by
      intro h; apply huv
      have hsub : s * (u - v) = 0 := by
        calc s * (u - v) = (O + s * u) - (O + s * v) := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hs)
    have h1 : O + s * v - (O + s * u) = s * (v - u) := by ring
    have h2 : O + s * z - (O + s * u) = s * (z - u) := by ring
    simp only [reflectPoint, huv, hUV, ↓reduceIte, h1, h2]
    rw [mul_div_mul_left _ _ hs]
    ring

private lemma reflectLine_affine {O s u v p q : Plane} (hs : s ≠ 0) :
    reflectLine (O + s * u) (O + s * v) (O + s * p) (O + s * q) =
      (O + s * (reflectLine u v p q).1, O + s * (reflectLine u v p q).2) := by
  simp [reflectLine, reflectPoint_affine hs]

private lemma onLine_affine {O s p1 p2 z : Plane} (hs : s ≠ 0) :
    onLine (O + s * p1, O + s * p2) (O + s * z) ↔ onLine (p1, p2) z := by
  have hns : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have h1 : O + s * p2 - (O + s * p1) = s * (p2 - p1) := by ring
  have h2 : O + s * z - (O + s * p1) = s * (z - p1) := by ring
  simp only [onLine, h1, h2, cross_mul_left, mul_eq_zero, hns, false_or]

private lemma lineInter_affine {O s p1 p2 q1 q2 : Plane} (hs : s ≠ 0) :
    lineInter (O + s * p1, O + s * p2) (O + s * q1, O + s * q2) =
      O + s * lineInter (p1, p2) (q1, q2) := by
  have hns : Complex.normSq s ≠ 0 := (Complex.normSq_pos.mpr hs).ne'
  have h1 : O + s * p2 - (O + s * p1) = s * (p2 - p1) := by ring
  have h2 : O + s * q2 - (O + s * q1) = s * (q2 - q1) := by ring
  have h3 : O + s * q1 - (O + s * p1) = s * (q1 - p1) := by ring
  simp only [lineInter, h1, h2, h3, cross_mul_left, mul_div_mul_left _ _ hns]
  ring

private lemma reflectPoint_real_affine (u w : Plane) (t : ℝ) :
    reflectPoint u w (1 + (t : ℂ) * Complex.I) =
      reflectPoint u w 1 + (t : ℂ) * (reflectPoint u w (1 + Complex.I) - reflectPoint u w 1) := by
  by_cases huw : u = w
  · subst huw; simp [reflectPoint]
  · simp only [reflectPoint, huw, ↓reduceIte]
    have h1 : (1 + (t : ℂ) * Complex.I - u) / (w - u) =
        (1 - u) / (w - u) + (t : ℂ) * (Complex.I / (w - u)) := by ring
    have h2 : (1 + Complex.I - u) / (w - u) =
        (1 - u) / (w - u) + Complex.I / (w - u) := by ring
    rw [h1, h2]
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring

private lemma onLine_scaleDir {p q z : Plane} {t : ℝ} (ht : t ≠ 0) :
    onLine (p, p + (t : ℂ) * (q - p)) z ↔ onLine (p, q) z := by
  have h : p + (t : ℂ) * (q - p) - p = (t : ℂ) * (q - p) := by ring
  have hc : cross ((t : ℂ) * (q - p)) (z - p) = t * cross (q - p) (z - p) := by
    simp [cross]; ring
  simp only [onLine, h, hc, mul_eq_zero, ht, false_or]

private lemma lineInter_scaleDir {p1 q1 p2 q2 : Plane} {t : ℝ} (ht : t ≠ 0) :
    lineInter (p1, p1 + (t : ℂ) * (q1 - p1)) (p2, p2 + (t : ℂ) * (q2 - p2)) =
      lineInter (p1, q1) (p2, q2) := by
  have h1 : p1 + (t : ℂ) * (q1 - p1) - p1 = (t : ℂ) * (q1 - p1) := by ring
  have h2 : p2 + (t : ℂ) * (q2 - p2) - p2 = (t : ℂ) * (q2 - p2) := by ring
  have hc1 : cross (p2 - p1) ((t : ℂ) * (q2 - p2)) = t * cross (p2 - p1) (q2 - p2) := by
    simp [cross]; ring
  have hc2 : cross ((t : ℂ) * (q1 - p1)) ((t : ℂ) * (q2 - p2)) =
      t * (t * cross (q1 - p1) (q2 - p2)) := by
    simp [cross]; ring
  simp only [lineInter, h1, h2, hc1, hc2]
  rw [mul_div_mul_left _ _ ht]
  have hdiv : (cross (p2 - p1) (q2 - p2) / (t * cross (q1 - p1) (q2 - p2)) : ℝ) =
      (cross (p2 - p1) (q2 - p2) / cross (q1 - p1) (q2 - p2)) / t := by
    ring
  rw [hdiv, Complex.ofReal_div]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [htc]

private lemma lineInter_eq_of_onLine {l1 l2 : Plane × Plane} {P : Plane}
    (h1 : onLine l1 P) (h2 : onLine l2 P)
    (hne : cross (l1.2 - l1.1) (l2.2 - l2.1) ≠ 0) :
    lineInter l1 l2 = P := by
  unfold onLine at h1 h2
  unfold lineInter
  set u := l1.2 - l1.1
  set v := l2.2 - l2.1
  have h1' : u.re * (P.im - l1.1.im) - u.im * (P.re - l1.1.re) = 0 := by
    simpa [cross] using h1
  have h2' : v.re * (P.im - l2.1.im) - v.im * (P.re - l2.1.re) = 0 := by
    simpa [cross] using h2
  have hne' : u.re * v.im - u.im * v.re ≠ 0 := by simpa [cross] using hne
  have hcross : cross (l2.1 - l1.1) v =
      (l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re := rfl
  have hden : cross u v = u.re * v.im - u.im * v.re := rfl
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [hcross, hden]
    have hre : ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) * u.re =
        (P.re - l1.1.re) * (u.re * v.im - u.im * v.re) := by
      have hv1 := congrArg (v.re * ·) h1'
      have hu1 := congrArg (u.re * ·) h2'
      simp only [mul_zero] at hv1 hu1
      linarith
    have hdiv : ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) /
        (u.re * v.im - u.im * v.re) * u.re = P.re - l1.1.re := by
      rw [div_mul_eq_mul_div, div_eq_iff hne']
      exact hre
    change l1.1.re + ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) /
        (u.re * v.im - u.im * v.re) * u.re = P.re
    linarith
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [hcross, hden]
    have him : ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) * u.im =
        (P.im - l1.1.im) * (u.re * v.im - u.im * v.re) := by
      have hv1 := congrArg (v.im * ·) h1'
      have hu1 := congrArg (u.im * ·) h2'
      simp only [mul_zero] at hv1 hu1
      linarith
    have hdiv : ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) /
        (u.re * v.im - u.im * v.re) * u.im = P.im - l1.1.im := by
      rw [div_mul_eq_mul_div, div_eq_iff hne']
      exact him
    change l1.1.im + ((l2.1.re - l1.1.re) * v.im - (l2.1.im - l1.1.im) * v.re) /
        (u.re * v.im - u.im * v.re) * u.im = P.im
    linarith

/-! ### Unit-circle geometry lemmas -/

private lemma unit_normSq {z : Plane} (hz : ‖z‖ = 1) : Complex.normSq z = 1 := by
  have h : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
  simpa [Complex.normSq_eq_norm_sq] using h

private lemma unit_ne_zero {z : Plane} (hz : ‖z‖ = 1) : z ≠ 0 := by
  intro h; rw [h, norm_zero] at hz; norm_num at hz

private lemma unit_star {z : Plane} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hns : (Complex.normSq z : ℂ) = 1 := by simp [unit_normSq hz]
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hns]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma unit_add_ne_zero {x y z : Plane}
    (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hdot : 0 < dot (x - z) (y - z)) : x + y ≠ 0 := by
  intro h
  have hyx : y = -x := eq_neg_of_add_eq_zero_right h
  have hx2 : x.re * x.re + x.im * x.im = 1 := by
    simpa [Complex.normSq_apply] using unit_normSq hx
  have hz2 : z.re * z.re + z.im * z.im = 1 := by
    simpa [Complex.normSq_apply] using unit_normSq hz
  have h0 : dot (x - z) (y - z) = 0 := by
    rw [hyx]
    simp only [dot, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im]
    linarith [show (x.re - z.re) * (-x.re - z.re) + (x.im - z.im) * (-x.im - z.im) =
      (z.re * z.re + z.im * z.im) - (x.re * x.re + x.im * x.im) from by ring]
  linarith

private lemma unit_reflectPoint {u v z : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    reflectPoint u v z = u + v - u * v * star z := by
  simp only [reflectPoint, huv, ↓reduceIte, star_div₀, star_sub, unit_star hu, unit_star hv]
  have hu0 : u ≠ 0 := unit_ne_zero hu
  have hv0 : v ≠ 0 := unit_ne_zero hv
  have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
  have huv_inv : u⁻¹ - v⁻¹ ≠ 0 := by
    intro h
    have hmul : u * v * (u⁻¹ - v⁻¹) = v - u := by field_simp [hu0, hv0]
    rw [h, mul_zero] at hmul
    exact huv (sub_eq_zero.mp hmul.symm).symm
  field_simp [hu0, hv0, huv0, huv_inv]
  ring

private lemma unit_noncollinear {u v w : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
    noncollinear u v w := by
  intro h
  have hu0 := unit_ne_zero hu
  have hv0 := unit_ne_zero hv
  have hw0 := unit_ne_zero hw
  have h2I : (2 * Complex.I) * (cross (v - u) (w - u) : ℂ) = 0 := by
    rw [h]; simp
  have hid : (2 * Complex.I) * (cross (v - u) (w - u) : ℂ) =
      -(u - v) * (v - w) * (w - u) / (u * v * w) := by
    have hcross : (2 * Complex.I) * (cross (v - u) (w - u) : ℂ) =
        star (v - u) * (w - u) - (v - u) * star (w - u) := by
      apply Complex.ext
      · simp [cross, Complex.star_def]; ring
      · simp [cross, Complex.star_def]; ring
    rw [hcross]
    have h1 : star (v - u) = v⁻¹ - u⁻¹ := by simp [unit_star hu, unit_star hv]
    have h2 : star (w - u) = w⁻¹ - u⁻¹ := by simp [unit_star hu, unit_star hw]
    rw [h1, h2]
    field_simp [hu0, hv0, hw0]
    ring
  rw [hid] at h2I
  have hnum : -(u - v) * (v - w) * (w - u) = 0 := (div_eq_zero_iff.mp h2I).resolve_right (by
    exact mul_ne_zero (mul_ne_zero hu0 hv0) hw0)
  rcases mul_eq_zero.mp hnum with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact huv (sub_eq_zero.mp (neg_eq_zero.mp h1))
    · exact hvw (sub_eq_zero.mp h2)
  · exact hwu (sub_eq_zero.mp h3)

private lemma unit_acute_orthocenter_lt_one {a b c : Plane}
    (hacute : acuteTriangle a b c)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    Complex.normSq (a + b + c) < 1 := by
  set p := dot b c
  set q := dot c a
  set r := dot a b
  have ha2 : a.re * a.re + a.im * a.im = 1 := by simpa [Complex.normSq_apply] using unit_normSq ha
  have hb2 : b.re * b.re + b.im * b.im = 1 := by simpa [Complex.normSq_apply] using unit_normSq hb
  have hc2 : c.re * c.re + c.im * c.im = 1 := by simpa [Complex.normSq_apply] using unit_normSq hc
  set x := dot (b - a) (c - a)
  set y := dot (a - b) (c - b)
  set z := dot (a - c) (b - c)
  have hxpos : 0 < x := hacute.2.1
  have hypos : 0 < y := hacute.2.2.1
  have hzpos : 0 < z := hacute.2.2.2
  have hx : x = 1 + p - q - r := by
    simp only [x, p, q, r, dot, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hy : y = 1 + q - p - r := by
    simp only [y, p, q, r, dot, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hz : z = 1 + r - p - q := by
    simp only [z, p, q, r, dot, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hgram : 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2 = 0 := by
    have hpoly : (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) *
        (c.re * c.re + c.im * c.im) +
        2 * p * q * r - (a.re * a.re + a.im * a.im) * p ^ 2 -
        (b.re * b.re + b.im * b.im) * q ^ 2 - (c.re * c.re + c.im * c.im) * r ^ 2 = 0 := by
      simp only [p, q, r, dot]
      ring
    rw [ha2, hb2, hc2] at hpoly
    linarith
  have hxyz : (x + y) * (y + z) * (z + x) = 4 * (x * y + y * z + z * x) := by
    have hp : p = 1 - (y + z) / 2 := by linarith
    have hq : q = 1 - (z + x) / 2 := by linarith
    have hr : r = 1 - (x + y) / 2 := by linarith
    rw [hp, hq, hr] at hgram
    linarith
  have hlt : 4 * (x * y + y * z + z * x) < (x + y + z) * (x * y + y * z + z * x) := by
    have hdiff : (x + y + z) * (x * y + y * z + z * x) - (x + y) * (y + z) * (z + x) =
        x * y * z := by ring
    have hxyzpos : 0 < x * y * z := by positivity
    linarith
  have hdenpos : 0 < x * y + y * z + z * x := by positivity
  have hsum4 : 4 < x + y + z := by nlinarith
  have hpqr : 1 + p + q + r < 0 := by linarith
  have hnorm : Complex.normSq (a + b + c) = 3 + 2 * (p + q + r) := by
    simp only [Complex.normSq_apply, p, q, r, dot, Complex.add_re, Complex.add_im]
    nlinarith
  linarith

private lemma unit_onLine_A' {x y z : Plane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hyz : y + z ≠ 0) :
    onLine (reflectLine x y 1 (1 + Complex.I)) (x + y * z * (x - 1) ^ 2 / (y + z)) := by
  have hx0 := unit_ne_zero hx
  have hy0 := unit_ne_zero hy
  have hz0 := unit_ne_zero hz
  have hr1 : reflectPoint x y 1 = x + y - x * y := by
    rw [unit_reflectPoint hx hy hxy]
    simp
  have hr2 : reflectPoint x y (1 + Complex.I) = x + y - x * y + x * y * Complex.I := by
    rw [unit_reflectPoint hx hy hxy]
    simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
    ring
  have hdiff : (reflectLine x y 1 (1 + Complex.I)).2 - (reflectLine x y 1 (1 + Complex.I)).1 =
      x * y * Complex.I := by
    simp only [reflectLine, hr1, hr2]
    ring
  unfold onLine
  rw [hdiff]
  simp only [reflectLine, hr1]
  set w := x + y * z * (x - 1) ^ 2 / (y + z) - (x + y - x * y)
  have hcross_eq : cross (x * y * Complex.I) w =
      -((star (x * y) * w + x * y * star w) / 2).re := by
    simp only [cross, Complex.add_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hcross_eq]
  have hsum : star (x * y) * w + x * y * star w = 0 := by
    have hmul_w : (y + z) * w = (y + z) * (x - (x + y - x * y)) + y * z * (x - 1) ^ 2 := by
      dsimp only [w]
      field_simp [hyz]
      ring
    have hmul_star : (y + z) * star w =
        (y + z) * (x⁻¹ - (x⁻¹ + y⁻¹ - x⁻¹ * y⁻¹)) + (x⁻¹ - 1) ^ 2 := by
      have hdiv : (z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹) = (y + z)⁻¹ := by
        have hyz_inv : y⁻¹ + z⁻¹ ≠ 0 := by
          intro h
          have hmul : y * z * (y⁻¹ + z⁻¹) = y + z := by field_simp [hy0, hz0]; ring
          rw [h, mul_zero] at hmul
          exact hyz hmul.symm
        rw [div_eq_iff hyz_inv]
        have h1 : (y + z) * ((z⁻¹ * y⁻¹) - (y + z)⁻¹ * (y⁻¹ + z⁻¹)) = 0 := by
          field_simp [hy0, hz0, hyz]
          ring
        have h2 := (mul_eq_zero.mp h1).resolve_left hyz
        exact sub_eq_zero.mp h2
      dsimp only [w]
      simp only [star_sub, star_add, star_div₀, star_mul, star_pow, star_one,
        unit_star hx, unit_star hy, unit_star hz]
      have hterm : (y + z) * ((x⁻¹ - 1) ^ 2 * (z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹)) = (x⁻¹ - 1) ^ 2 := by
        calc (y + z) * ((x⁻¹ - 1) ^ 2 * (z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹))
            = (y + z) * ((x⁻¹ - 1) ^ 2 * ((z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹))) := by ring
          _ = (y + z) * ((x⁻¹ - 1) ^ 2 * (y + z)⁻¹) := by rw [hdiv]
          _ = (x⁻¹ - 1) ^ 2 := by field_simp [hyz]
      calc (y + z) * (x⁻¹ + (x⁻¹ - 1) ^ 2 * (z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹) - (x⁻¹ + y⁻¹ - y⁻¹ * x⁻¹))
          = (y + z) * (x⁻¹ - (x⁻¹ + y⁻¹ - x⁻¹ * y⁻¹)) +
              (y + z) * ((x⁻¹ - 1) ^ 2 * (z⁻¹ * y⁻¹) / (y⁻¹ + z⁻¹)) := by ring
        _ = (y + z) * (x⁻¹ - (x⁻¹ + y⁻¹ - x⁻¹ * y⁻¹)) + (x⁻¹ - 1) ^ 2 := by rw [hterm]
    have htot : (y + z) * (star (x * y) * w + x * y * star w) = 0 := by
      calc (y + z) * (star (x * y) * w + x * y * star w)
          = star (x * y) * ((y + z) * w) + x * y * ((y + z) * star w) := by ring
        _ = 0 := by
          rw [hmul_w, hmul_star, star_mul, unit_star hx, unit_star hy]
          field_simp [hx0, hy0]
          ring
    exact (mul_eq_zero.mp htot).resolve_left hyz
  rw [hsum]
  simp

private lemma unit_lines_nonparallel {x y z : Plane}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz_ne : y ≠ z) (hyz_add : y + z ≠ 0) :
    cross ((reflectLine x y 1 (1 + Complex.I)).2 - (reflectLine x y 1 (1 + Complex.I)).1)
      ((reflectLine x z 1 (1 + Complex.I)).2 - (reflectLine x z 1 (1 + Complex.I)).1) ≠ 0 := by
  have hr1 : reflectPoint x y 1 = x + y - x * y := by
    rw [unit_reflectPoint hx hy hxy]; simp
  have hr2 : reflectPoint x y (1 + Complex.I) = x + y - x * y + x * y * Complex.I := by
    rw [unit_reflectPoint hx hy hxy]
    simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
    ring
  have hs1 : reflectPoint x z 1 = x + z - x * z := by
    rw [unit_reflectPoint hx hz hxz]; simp
  have hs2 : reflectPoint x z (1 + Complex.I) = x + z - x * z + x * z * Complex.I := by
    rw [unit_reflectPoint hx hz hxz]
    simp only [star_add, star_one, Complex.star_def, Complex.conj_I]
    ring
  have hd1 : (reflectLine x y 1 (1 + Complex.I)).2 - (reflectLine x y 1 (1 + Complex.I)).1 =
      x * Complex.I * y := by
    simp only [reflectLine, hr1, hr2]; ring
  have hd2 : (reflectLine x z 1 (1 + Complex.I)).2 - (reflectLine x z 1 (1 + Complex.I)).1 =
      x * Complex.I * z := by
    simp only [reflectLine, hs1, hs2]; ring
  rw [hd1, hd2, cross_mul_left]
  have hxI : Complex.normSq (x * Complex.I) = 1 := by
    simp [Complex.normSq_mul, unit_normSq hx]
  rw [hxI, one_mul]
  intro h
  have h2I : (2 * Complex.I) * (cross y z : ℂ) = 0 := by rw [h]; simp
  have hy0 := unit_ne_zero hy
  have hz0 := unit_ne_zero hz
  have hid : (2 * Complex.I) * (cross y z : ℂ) = (star y * z - y * star z) := by
    apply Complex.ext
    · simp [cross]
    · simp [cross]; ring
  rw [hid, unit_star hy, unit_star hz] at h2I
  have hsq : z ^ 2 - y ^ 2 = 0 := by
    have hmul : (y * z) * (y⁻¹ * z - y * z⁻¹) = z ^ 2 - y ^ 2 := by
      field_simp [hy0, hz0]
    rw [← hmul, h2I, mul_zero]
  have hfac : (z - y) * (z + y) = 0 := by rw [← hsq]; ring
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hyz_ne (sub_eq_zero.mp h1).symm
  · exact hyz_add (by rw [add_comm]; exact h2)

private lemma reflectLine_symm (u v p q : Plane) :
    reflectLine u v p q = reflectLine v u p q := by
  have hsymm : ∀ z, reflectPoint u v z = reflectPoint v u z := by
    intro z
    by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := Ne.symm huv
      simp only [reflectPoint, huv, hvu, ↓reduceIte]
      have h1 : (z - u) / (v - u) = 1 - (z - v) / (u - v) := by
        have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
        have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr hvu
        field_simp [huv0, hvu0]; ring
      rw [h1]
      simp only [star_sub, star_one]
      ring
  simp only [reflectLine, hsymm]

private lemma main_unit (a b c : Plane)
    (hacute : acuteTriangle a b c)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    let lta := reflectLine b c 1 (1 + Complex.I)
    let ltb := reflectLine c a 1 (1 + Complex.I)
    let ltc := reflectLine a b 1 (1 + Complex.I)
    let A' := lineInter ltb ltc
    let B' := lineInter lta ltc
    let C' := lineInter lta ltb
    onLine ltb A' ∧ onLine ltc A' ∧
    onLine lta B' ∧ onLine ltc B' ∧
    onLine lta C' ∧ onLine ltb C' ∧
    ∃ O' : Plane, ∃ R' : ℝ,
      isCircumcircle O' R' A' B' C' ∧
      circlesTangent 0 1 O' R' := by
  intro lta ltb ltc A' B' C'
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have hc0 := unit_ne_zero hc
  have hbc_ne : b ≠ c := by
    intro h; apply hacute.1; rw [h]; simp [cross]; ring
  have hca_ne : c ≠ a := by
    intro h; apply hacute.1; rw [h]; simp [cross]
  have hab_ne : a ≠ b := by
    intro h; apply hacute.1; rw [h]; simp [cross]
  have hab_add : a + b ≠ 0 := unit_add_ne_zero ha hc hacute.2.2.2
  have hbc_add : b + c ≠ 0 := unit_add_ne_zero hb ha hacute.2.1
  have hca_add : c + a ≠ 0 := unit_add_ne_zero hc hb (by
    simpa [dot, mul_comm, add_comm] using hacute.2.2.1)
  set A'0 := a + b * c * (a - 1) ^ 2 / (b + c)
  set B'0 := b + c * a * (b - 1) ^ 2 / (c + a)
  set C'0 := c + a * b * (c - 1) ^ 2 / (a + b)
  have hltb_A'0 : onLine ltb A'0 := by
    have h := unit_onLine_A' ha hc hb hca_ne.symm (by rw [add_comm]; exact hbc_add)
    simpa [ltb, reflectLine_symm c a, A'0, mul_comm c b, add_comm c b] using h
  have hltc_A'0 : onLine ltc A'0 := unit_onLine_A' ha hb hc hab_ne hbc_add
  have hlta_B'0 : onLine lta B'0 := unit_onLine_A' hb hc ha hbc_ne hca_add
  have hltc_B'0 : onLine ltc B'0 := by
    have h := unit_onLine_A' hb ha hc hab_ne.symm (by rw [add_comm]; exact hca_add)
    simpa [ltc, reflectLine_symm a b, B'0, mul_comm a c, add_comm a c] using h
  have hlta_C'0 : onLine lta C'0 := by
    have h := unit_onLine_A' hc hb ha hbc_ne.symm (by rw [add_comm]; exact hab_add)
    simpa [lta, reflectLine_symm b c, C'0, mul_comm b a, add_comm b a] using h
  have hltb_C'0 : onLine ltb C'0 := unit_onLine_A' hc ha hb hca_ne hab_add
  have hnp_bc : cross (ltb.2 - ltb.1) (ltc.2 - ltc.1) ≠ 0 := by
    have h := unit_lines_nonparallel ha hc hb hca_ne.symm hab_ne hbc_ne.symm
      (by rw [add_comm]; exact hbc_add)
    simpa [ltb, ltc, reflectLine_symm c a] using h
  have hnp_ac : cross (lta.2 - lta.1) (ltc.2 - ltc.1) ≠ 0 := by
    have h := unit_lines_nonparallel hb hc ha hbc_ne hab_ne.symm hca_ne hca_add
    simpa [lta, ltc, reflectLine_symm a b] using h
  have hnp_ab : cross (lta.2 - lta.1) (ltb.2 - ltb.1) ≠ 0 := by
    have h := unit_lines_nonparallel hc hb ha hbc_ne.symm hca_ne hab_ne.symm
      (by rw [add_comm]; exact hab_add)
    simpa [lta, ltb, reflectLine_symm b c] using h
  have hA' : A' = A'0 := lineInter_eq_of_onLine hltb_A'0 hltc_A'0 hnp_bc
  have hB' : B' = B'0 := lineInter_eq_of_onLine hlta_B'0 hltc_B'0 hnp_ac
  have hC' : C' = C'0 := lineInter_eq_of_onLine hlta_C'0 hltb_C'0 hnp_ab
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hA']
  · rwa [hA']
  · rwa [hB']
  · rwa [hB']
  · rwa [hC']
  · rwa [hC']
  set N := a * b * c * (a + b + c) - 2 * a * b * c + a * b + b * c + c * a
  set D := (a + b) * (b + c) * (c + a)
  have hD0 : D ≠ 0 := mul_ne_zero (mul_ne_zero hab_add hbc_add) hca_add
  have hN0 : N ≠ 0 := by
    intro hN
    have h1 : N / (a * b * c) = 2 * ((a + b + c).re : ℂ) - 2 := by
      have hre : (2 * ((a + b + c).re : ℂ)) = (a + b + c) + star (a + b + c) := by
        apply Complex.ext <;> simp [Complex.star_def] <;> ring
      rw [hre]
      simp only [star_add, unit_star ha, unit_star hb, unit_star hc]
      field_simp [ha0, hb0, hc0]
      ring
    rw [hN, zero_div] at h1
    have hre1 : (a + b + c).re = 1 := by
      have := congrArg Complex.re h1
      simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      linarith
    have hlt := unit_acute_orthocenter_lt_one hacute ha hb hc
    have hsq : (a + b + c).re ^ 2 ≤ Complex.normSq (a + b + c) := by
      simp only [Complex.normSq_apply]
      nlinarith [sq_nonneg (a + b + c).im]
    rw [hre1] at hsq
    linarith
  have hlam_real : star (N / D) = N / D := by
    rw [star_div₀, div_eq_div_iff (star_ne_zero.mpr hD0) hD0]
    simp only [N, D, star_sub, star_add, star_mul, star_ofNat,
      unit_star ha, unit_star hb, unit_star hc]
    field_simp [ha0, hb0, hc0]
    ring
  set lam : ℝ := (N / D).re
  have hlam_eq : (lam : ℂ) = N / D := by
    apply Complex.ext
    · simp [lam]
    · have := congrArg Complex.im hlam_real
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at this ⊢
      linarith
  have hlam0 : lam ≠ 0 := by
    intro h
    have h0 : (lam : ℂ) = 0 := by rw [h]; simp
    rw [hlam_eq] at h0
    exact hN0 ((div_eq_zero_iff.mp h0).resolve_right hD0)
  set O' := A'0 - (lam : ℂ) * a ^ 2
  set R' := |lam|
  refine ⟨O', R', ?_, ?_⟩
  · have hA_diff : A'0 - O' = (lam : ℂ) * a ^ 2 := by ring
    have hB_diff : B'0 - O' = (lam : ℂ) * b ^ 2 := by
      simp only [O', hlam_eq, A'0, B'0, N, D]
      field_simp [hab_add, hbc_add, hca_add]
      ring
    have hC_diff : C'0 - O' = (lam : ℂ) * c ^ 2 := by
      simp only [O', hlam_eq, A'0, C'0, N, D]
      field_simp [hab_add, hbc_add, hca_add]
      ring
    have ha2 : ‖a ^ 2‖ = 1 := by simp [Complex.norm_pow, ha]
    have hb2 : ‖b ^ 2‖ = 1 := by simp [Complex.norm_pow, hb]
    have hc2 : ‖c ^ 2‖ = 1 := by simp [Complex.norm_pow, hc]
    have hab2 : a ^ 2 ≠ b ^ 2 := by
      intro h
      have hfac : (a - b) * (a + b) = 0 := by
        have : a ^ 2 - b ^ 2 = 0 := sub_eq_zero.mpr h
        rw [← this]; ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hab_ne (sub_eq_zero.mp h1)
      · exact hab_add h2
    have hbc2 : b ^ 2 ≠ c ^ 2 := by
      intro h
      have hfac : (b - c) * (b + c) = 0 := by
        have : b ^ 2 - c ^ 2 = 0 := sub_eq_zero.mpr h
        rw [← this]; ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hbc_ne (sub_eq_zero.mp h1)
      · exact hbc_add h2
    have hca2 : c ^ 2 ≠ a ^ 2 := by
      intro h
      have hfac : (c - a) * (c + a) = 0 := by
        have : c ^ 2 - a ^ 2 = 0 := sub_eq_zero.mpr h
        rw [← this]; ring
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hca_ne (sub_eq_zero.mp h1)
      · exact hca_add h2
    have hnc2 : noncollinear (a ^ 2) (b ^ 2) (c ^ 2) :=
      unit_noncollinear ha2 hb2 hc2 hab2 hbc2 hca2
    have hnc' : noncollinear A' B' C' := by
      rw [hA', hB', hC']
      have h1 : B'0 - A'0 = (lam : ℂ) * (b ^ 2 - a ^ 2) := by
        calc B'0 - A'0 = (B'0 - O') - (A'0 - O') := by ring
          _ = (lam : ℂ) * (b ^ 2 - a ^ 2) := by rw [hB_diff, hA_diff]; ring
      have h2 : C'0 - A'0 = (lam : ℂ) * (c ^ 2 - a ^ 2) := by
        calc C'0 - A'0 = (C'0 - O') - (A'0 - O') := by ring
          _ = (lam : ℂ) * (c ^ 2 - a ^ 2) := by rw [hC_diff, hA_diff]; ring
      unfold noncollinear at hnc2 ⊢
      rw [h1, h2, cross_mul_left]
      have hns : Complex.normSq (lam : ℂ) ≠ 0 :=
        (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr hlam0)).ne'
      exact mul_ne_zero hns hnc2
    refine ⟨abs_pos.mpr hlam0, hnc', ?_, ?_, ?_⟩
    · rw [hA', dist, hA_diff, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, ha2, mul_one]
    · rw [hB', dist, hB_diff, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, hb2, mul_one]
    · rw [hC', dist, hC_diff, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, hc2, mul_one]
  · refine ⟨zero_lt_one, abs_pos.mpr hlam0, ?_⟩
    set P := a * b + a * c + b * c - a * b * c
    have hO'D : O' * D = P ^ 2 := by
      simp only [O', hlam_eq, A'0, N, D, P]
      field_simp [hab_add, hbc_add, hca_add]
      ring
    have hDN : D - N = a * b * c * P * star P := by
      have hPstar : star P = (a + b + c - 1) / (a * b * c) := by
        simp only [P, star_sub, star_add, star_mul, unit_star ha, unit_star hb, unit_star hc]
        field_simp [ha0, hb0, hc0]
        ring
      rw [hPstar]
      field_simp [ha0, hb0, hc0]
      simp only [D, N, P]
      ring
    have hnorm_eq : ‖O'‖ = |1 - lam| := by
      have h1 : ‖O' * D‖ = ‖D - N‖ := by
        rw [hO'D, hDN, Complex.norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
          Complex.norm_mul, ha, hb, hc, mul_one, mul_one, one_mul, Complex.star_def,
          Complex.norm_conj, sq]
      rw [Complex.norm_mul] at h1
      have hD_norm : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hD0
      have h2 : ‖O'‖ = ‖D - N‖ / ‖D‖ := eq_div_of_mul_eq hD_norm h1
      have h3 : ‖D - N‖ / ‖D‖ = ‖(1 : ℂ) - (lam : ℂ)‖ := by
        rw [hlam_eq, ← Complex.norm_div]
        congr 1
        field_simp [hD0]
      rw [h2, h3]
      have hreal : (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
    have hdist : dist 0 O' = |1 - lam| := by simp [dist, hnorm_eq]
    rw [hdist]
    dsimp only [R']
    rcases le_or_gt 0 lam with hle | hlt
    · right
      rw [abs_of_nonneg hle]
    · left
      rw [abs_of_neg hlt, abs_of_pos (by linarith)]
      ring

public theorem imo_2011_p6 : statement := by
  intro A B C O R T v hacute hcirc hv hOT hdot
  have hRpos : 0 < R := hcirc.1
  set s := T - O
  have hs_norm : ‖s‖ = R := by simpa [s, dist] using hOT
  have hs0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs_norm]; exact hRpos.ne')
  set a := (A - O) / s
  set b := (B - O) / s
  set c := (C - O) / s
  set w := v / s
  have hA : A = O + s * a := by simp only [a]; field_simp [hs0]; ring
  have hB : B = O + s * b := by simp only [b]; field_simp [hs0]; ring
  have hC : C = O + s * c := by simp only [c]; field_simp [hs0]; ring
  have hT : T = O + s * 1 := by simp only [s]; ring
  have hv_eq : v = s * w := by simp only [w]; field_simp [hs0]
  have hacute' : acuteTriangle a b c := by
    rw [hA, hB, hC] at hacute
    exact (acuteTriangle_affine hs0).mp hacute
  have hcirc' : isCircumcircle 0 1 a b c := by
    have hO : O = O + s * 0 := by ring
    have hR : R = ‖s‖ * 1 := by rw [hs_norm, mul_one]
    rw [hO, hR, hA, hB, hC] at hcirc
    exact (isCircumcircle_affine hs0).mp hcirc
  have ha : ‖a‖ = 1 := by simpa [dist] using hcirc'.2.2.1
  have hb : ‖b‖ = 1 := by simpa [dist] using hcirc'.2.2.2.1
  have hc : ‖c‖ = 1 := by simpa [dist] using hcirc'.2.2.2.2
  have hw_dot : dot 1 w = 0 := by
    have hss : s = s * 1 := by ring
    rw [hss, hv_eq, dot_mul_left] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (Complex.normSq_pos.mpr hs0).ne'
  have hw_re : w.re = 0 := by simpa [dot] using hw_dot
  have hw0 : w ≠ 0 := by
    intro h; rw [h, mul_zero] at hv_eq; exact hv hv_eq
  have hw_im : w.im ≠ 0 := by
    intro h; apply hw0; exact Complex.ext hw_re h
  have hw_eq : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hw_re]
    · simp
  have hunit := main_unit a b c hacute' ha hb hc
  rcases hunit with ⟨h1, h2, h3, h4, h5, h6, O'0, R'0, hcirc0, htan0⟩
  have hrl_a : reflectLine b c 1 (1 + w) =
      ((reflectLine b c 1 (1 + Complex.I)).1,
       (reflectLine b c 1 (1 + Complex.I)).1 +
         (w.im : ℂ) * ((reflectLine b c 1 (1 + Complex.I)).2 - (reflectLine b c 1 (1 + Complex.I)).1)) := by
    conv_lhs => rw [hw_eq]
    simp only [reflectLine, reflectPoint_real_affine]
  have hrl_b : reflectLine c a 1 (1 + w) =
      ((reflectLine c a 1 (1 + Complex.I)).1,
       (reflectLine c a 1 (1 + Complex.I)).1 +
         (w.im : ℂ) * ((reflectLine c a 1 (1 + Complex.I)).2 - (reflectLine c a 1 (1 + Complex.I)).1)) := by
    conv_lhs => rw [hw_eq]
    simp only [reflectLine, reflectPoint_real_affine]
  have hrl_c : reflectLine a b 1 (1 + w) =
      ((reflectLine a b 1 (1 + Complex.I)).1,
       (reflectLine a b 1 (1 + Complex.I)).1 +
         (w.im : ℂ) * ((reflectLine a b 1 (1 + Complex.I)).2 - (reflectLine a b 1 (1 + Complex.I)).1)) := by
    conv_lhs => rw [hw_eq]
    simp only [reflectLine, reflectPoint_real_affine]
  have hTv : T + v = O + s * (1 + w) := by rw [hT, hv_eq]; ring
  have hTv' : O + s * 1 + v = O + s * (1 + w) := by rw [← hT, hTv]
  dsimp only
  simp only [hA, hB, hC, hT, hTv', reflectLine_affine hs0, lineInter_affine hs0,
    onLine_affine hs0, hrl_a, hrl_b, hrl_c, lineInter_scaleDir hw_im, onLine_scaleDir hw_im]
  refine ⟨h1, h2, h3, h4, h5, h6, O + s * O'0, ‖s‖ * R'0, ?_, ?_⟩
  · exact (isCircumcircle_affine hs0).mpr hcirc0
  · have hO : O = O + s * 0 := by ring
    have hR : R = ‖s‖ * 1 := by rw [hs_norm, mul_one]
    have htan1 : circlesTangent (O + s * 0) (‖s‖ * 1) (O + s * O'0) (‖s‖ * R'0) :=
      (circlesTangent_affine hs0).mpr htan0
    rwa [← hO, ← hR] at htan1

end Imo2011P6
