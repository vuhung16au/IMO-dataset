/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2000/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2000P6` -> `Imo2000P6`; `public theorem main`
-> `public theorem imo_2000_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Norm

namespace Imo2000P6

/-- Points of the Euclidean plane, represented by complex numbers. -/
public abbrev Plane := ℂ

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u.re * v.re + u.im * v.im

/-- Euclidean distance in the complex plane. -/
@[expose] public noncomputable def dist (A B : Plane) : ℝ :=
  ‖B - A‖

/-- Three points are non-collinear when the cross product of two side
vectors is nonzero. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- A triangle is acute when it is nondegenerate and the dot product of the
two side vectors at each vertex is positive. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
    0 < dot (A - C) (B - C)

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B

/-- `P` lies on the closed segment `AB`. -/
@[expose] public def onSegment (A B P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    P = ((1 - t : ℝ) : ℂ) * A + (t : ℂ) * B

/-- `P` is strictly inside the triangle `ABC`, expressed by positive
barycentric coordinates summing to `1`. -/
@[expose] public def insideTriangle (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = (α : ℂ) * A + (β : ℂ) * B + (γ : ℂ) * C

/-- `K` is the foot of the altitude from `A` to the side `BC`: it lies on
the segment `BC` and `AK` is perpendicular to `BC`. The segment condition
uses that the triangle is acute. -/
@[expose] public def isFoot (A B C K : Plane) : Prop :=
  onSegment B C K ∧ dot (A - K) (C - B) = 0

/-- `T` is the point where the circle with centre `I` and radius `r` touches
the side `XY`: `T` lies on the segment `XY`, `IT` is perpendicular to `XY`,
and `IT = r`. -/
@[expose] public def touchPoint (I : Plane) (r : ℝ) (X Y T : Plane) : Prop :=
  onSegment X Y T ∧ dot (T - I) (Y - X) = 0 ∧ dist I T = r

/-- Reflection of a point `Z` in the line through the distinct points
`U,V`. If `U = V` the formula is not used and returns `Z`. -/
@[expose] public noncomputable def reflectPoint
    (U V Z : Plane) : Plane :=
  if U = V then Z else U + (V - U) * star ((Z - U) / (V - U))

/-- Reflection of the line through `P,Q` in the line through `U,V`,
encoded by the two reflected points. -/
@[expose] public noncomputable def reflectLine
    (U V P Q : Plane) : Plane × Plane :=
  (reflectPoint U V P, reflectPoint U V Q)

/-- A line is encoded by two of its points. -/
@[expose] public def lineDir (l : Plane × Plane) : Plane :=
  l.2 - l.1

/-- `Z` lies on the line encoded by `l`. -/
@[expose] public def onLinePair (l : Plane × Plane) (Z : Plane) : Prop :=
  cross (l.2 - l.1) (Z - l.1) = 0

/-- The intersection of two lines encoded by pairs of points, using the
standard determinant formula. If the lines are parallel the denominator is
zero; the statement separately requires the computed point to lie on both
lines and the lines to be nonparallel. -/
@[expose] public noncomputable def lineInter
    (l1 l2 : Plane × Plane) : Plane :=
  let p1 := l1.1
  let p2 := l1.2
  let q1 := l2.1
  let q2 := l2.2
  let u := p2 - p1
  let v := q2 - q1
  p1 + ((cross (q1 - p1) v / cross u v : ℝ) : ℂ) * u

/-- The three lines encoded by `l1, l2, l3` form a triangle whose vertices lie
on the circle with centre `I` and radius `r`: the lines have nonzero
directions and are pairwise nonparallel, their pairwise intersections lie on
the appropriate pairs of lines, are distinct, and all lie on the circle. -/
@[expose] public noncomputable def triangleOnCircle
    (I : Plane) (r : ℝ) (l1 l2 l3 : Plane × Plane) : Prop :=
  lineDir l1 ≠ 0 ∧ lineDir l2 ≠ 0 ∧ lineDir l3 ≠ 0 ∧
    cross (lineDir l1) (lineDir l2) ≠ 0 ∧
    cross (lineDir l2) (lineDir l3) ≠ 0 ∧
    cross (lineDir l3) (lineDir l1) ≠ 0 ∧
    let X := lineInter l1 l2
    let Y := lineInter l2 l3
    let Z := lineInter l3 l1
    onLinePair l1 X ∧ onLinePair l2 X ∧
      onLinePair l2 Y ∧ onLinePair l3 Y ∧
      onLinePair l3 Z ∧ onLinePair l1 Z ∧
      dist I X = r ∧ dist I Y = r ∧ dist I Z = r ∧
      X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X

/-- Complete statement of IMO 2000 Problem 6.

`ABC` is an acute triangle. The points `K1, K2, K3` are the feet of the
altitudes from `A, B, C` on `BC, CA, AB`. The incenter `I`, radius `r > 0`,
and tangency points `L1, L2, L3` on `BC, CA, AB` encode the incircle.
The lines `K1K2`, `K2K3`, `K3K1` are reflected in `L1L2`, `L2L3`, `L3L1`.
The conclusion says that the three reflected lines form a triangle whose
three vertices lie on the incircle.

The distinctness hypotheses on the tangency points and altitude feet record
that the reflected lines are genuine lines; they are implicit in the
official acute-triangle configuration. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (A B C I : Plane) (r : ℝ) (K1 K2 K3 L1 L2 L3 : Plane),
    acuteTriangle A B C →
    0 < r →
    insideTriangle I A B C →
    isFoot A B C K1 →
    isFoot B C A K2 →
    isFoot C A B K3 →
    touchPoint I r B C L1 →
    touchPoint I r C A L2 →
    touchPoint I r A B L3 →
    L1 ≠ L2 → L2 ≠ L3 → L3 ≠ L1 →
    K1 ≠ K2 → K2 ≠ K3 → K3 ≠ K1 →
    let l12 := reflectLine L1 L2 K1 K2
    let l23 := reflectLine L2 L3 K2 K3
    let l31 := reflectLine L3 L1 K3 K1
    triangleOnCircle I r l12 l23 l31

/-! ### Proof of `Imo2000P6.imo_2000_p6` -/

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private lemma cross_anticomm (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) :
    cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_smul_left (t : ℝ) (u v : Plane) :
    cross ((t : ℂ) * u) v = t * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (t : ℝ) (u v : Plane) :
    cross u ((t : ℂ) * v) = t * cross u v := by
  simp [cross]; ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma dot_self_eq_norm_sq (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [dot]

private lemma dot_smul_left (t : ℝ) (u v : Plane) :
    dot ((t : ℂ) * u) v = t * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (t : ℝ) (u v : Plane) :
    dot u ((t : ℂ) * v) = t * dot u v := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) :
    dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) :
    dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma ne_of_cross_ne_zero {A B C : Plane}
    (h : cross (B - A) (C - A) ≠ 0) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab; apply h; subst hab; simp [cross]
  · intro hbc; apply h; subst hbc; exact cross_self _
  · intro hca; apply h; subst hca; simp [cross]

private lemma exists_real_mul_of_cross_zero {u v : Plane}
    (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ t : ℝ, v = (t : ℂ) * u := by
  have hu2 : dot u u ≠ 0 := by
    rw [dot_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  refine ⟨dot u v / dot u u, ?_⟩
  apply Complex.ext
  · have h1 : u.re * v.im - u.im * v.re = 0 := h
    have h2 : dot u u = u.re * u.re + u.im * u.im := rfl
    have h3 : dot u v = u.re * v.re + u.im * v.im := rfl
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp
    rw [h2, h3]
    calc v.re * (u.re * u.re + u.im * u.im)
        = (u.re * v.re + u.im * v.im) * u.re - u.im * (u.re * v.im - u.im * v.re) := by ring
      _ = (u.re * v.re + u.im * v.im) * u.re := by rw [h1]; ring
  · have h1 : u.re * v.im - u.im * v.re = 0 := h
    have h2 : dot u u = u.re * u.re + u.im * u.im := rfl
    have h3 : dot u v = u.re * v.re + u.im * v.im := rfl
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp
    rw [h2, h3]
    calc v.im * (u.re * u.re + u.im * u.im)
        = (u.re * v.re + u.im * v.im) * u.im + u.re * (u.re * v.im - u.im * v.re) := by ring
      _ = (u.re * v.re + u.im * v.im) * u.im := by rw [h1]; ring

private lemma cross_eq_zero_of_dot_zero {u v w : Plane}
    (hu : u ≠ 0) (hv : dot u v = 0) (hw : dot u w = 0) :
    cross v w = 0 := by
  have hre : u.re ≠ 0 ∨ u.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Complex.ext h.1 h.2)
  have hv' : u.re * v.re + u.im * v.im = 0 := hv
  have hw' : u.re * w.re + u.im * w.im = 0 := hw
  have h1 : u.re * cross v w = 0 := by
    calc u.re * (v.re * w.im - v.im * w.re)
        = w.im * (u.re * v.re + u.im * v.im) - v.im * (u.re * w.re + u.im * w.im) := by ring
      _ = 0 := by rw [hv', hw']; ring
  have h2 : u.im * cross v w = 0 := by
    calc u.im * (v.re * w.im - v.im * w.re)
        = -w.re * (u.re * v.re + u.im * v.im) + v.re * (u.re * w.re + u.im * w.im) := by ring
      _ = 0 := by rw [hv', hw']; ring
  rcases hre with h | h
  · exact (mul_eq_zero.mp h1).resolve_left h
  · exact (mul_eq_zero.mp h2).resolve_left h

private lemma norm_eq_one_mul_conj {u : ℂ} (hu : ‖u‖ = 1) :
    u * star u = 1 := by
  have hns : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  have h := Complex.mul_conj u
  rw [hns] at h
  simpa using h

private lemma norm_eq_one_ne_zero {u : ℂ} (hu : ‖u‖ = 1) : u ≠ 0 := by
  intro h; simp [h] at hu

private lemma norm_eq_one_conj_eq_inv {u : ℂ} (hu : ‖u‖ = 1) :
    star u = u⁻¹ := by
  have h := norm_eq_one_mul_conj hu
  exact eq_inv_of_mul_eq_one_right h

private lemma dot_eq_one_iff_unit {u z : ℂ} (hu : ‖u‖ = 1) :
    dot z u = 1 ↔ z + u ^ 2 * star z = 2 * u := by
  have hu0 : u ≠ 0 := norm_eq_one_ne_zero hu
  have huc : u * star u = 1 := norm_eq_one_mul_conj hu
  have hre : (z * star u + star z * u).re = 2 * dot z u := by
    simp [dot]; ring
  have him : (z * star u + star z * u).im = 0 := by
    simp; ring
  constructor
  · intro h
    have h2 : z * star u + star z * u = 2 := by
      apply Complex.ext
      · rw [hre, h]; simp
      · rw [him]; simp
    calc z + u ^ 2 * star z
        = z * (u * star u) + u ^ 2 * star z := by rw [huc, mul_one]
      _ = u * (z * star u + star z * u) := by ring
      _ = 2 * u := by rw [h2]; ring
  · intro h
    have h2 : z * star u + star z * u = 2 := by
      have : u * (z * star u + star z * u) = 2 * u := by
        calc u * (z * star u + star z * u)
            = z * (u * star u) + u ^ 2 * star z := by ring
          _ = z + u ^ 2 * star z := by rw [huc, mul_one]
          _ = 2 * u := h
      exact mul_left_cancel₀ hu0 (by rw [this, mul_comm 2 u])
    have := congr_arg Complex.re h2
    rw [hre] at this
    simp at this
    linarith

private lemma cross_eq_zero_iff_unit {u z : ℂ} (hu : ‖u‖ = 1) :
    cross z u = 0 ↔ z - u ^ 2 * star z = 0 := by
  have hu0 : u ≠ 0 := norm_eq_one_ne_zero hu
  have huc : u * star u = 1 := norm_eq_one_mul_conj hu
  have hre : (z * star u - star z * u).re = 0 := by
    simp
  have him : (z * star u - star z * u).im = -2 * cross z u := by
    simp [cross]; ring
  constructor
  · intro h
    have h0 : z * star u - star z * u = 0 := by
      apply Complex.ext
      · rw [hre]; simp
      · rw [him, h]; simp
    calc z - u ^ 2 * star z
        = z * (u * star u) - u ^ 2 * star z := by rw [huc, mul_one]
      _ = u * (z * star u - star z * u) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · intro h
    have h0 : z * star u - star z * u = 0 := by
      have : u * (z * star u - star z * u) = 0 := by
        calc u * (z * star u - star z * u)
            = z * (u * star u) - u ^ 2 * star z := by ring
          _ = z - u ^ 2 * star z := by rw [huc, mul_one]
          _ = 0 := h
      exact (mul_eq_zero.mp this).resolve_left hu0
    have := congr_arg Complex.im h0
    rw [him] at this
    simp at this
    linarith

private lemma noncollinear_unit_of_ne {X Y Z : ℂ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X) :
    cross (Y - X) (Z - X) ≠ 0 := by
  intro h
  have hYX0 : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  obtain ⟨t, ht⟩ := exists_real_mul_of_cross_zero hYX0 h
  have hZ_eq : Z = X + (t : ℂ) * (Y - X) := by
    calc Z = X + (Z - X) := by ring
      _ = X + (t : ℂ) * (Y - X) := by rw [ht]
  have h1 : dot X X = 1 := by rw [dot_self_eq_norm_sq, hX, one_pow]
  have h2 : dot Y Y = 1 := by rw [dot_self_eq_norm_sq, hY, one_pow]
  have h3 : dot Z Z = 1 := by rw [dot_self_eq_norm_sq, hZ, one_pow]
  have hd : 0 < dot (Y - X) (Y - X) := by
    rw [dot_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hYX0)
  have hY_exp : dot Y Y = dot X X + 2 * dot X (Y - X) + dot (Y - X) (Y - X) := by
    have : Y = X + (Y - X) := by ring
    conv_lhs => rw [this]
    simp [dot]; ring
  have hZ_exp : dot Z Z = dot X X + 2 * t * dot X (Y - X) + t ^ 2 * dot (Y - X) (Y - X) := by
    rw [hZ_eq]
    simp [dot]; ring
  have ht01 : t * (t - 1) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp ht01 with ht0 | ht1
  · apply hZX
    rw [hZ_eq, ht0]; simp
  · apply hYZ.symm
    have ht1' : t = 1 := sub_eq_zero.mp ht1
    rw [hZ_eq, ht1']; simp

private lemma reflectPoint_unit {u v z : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    reflectPoint u v z = u + v - u * v * star z := by
  simp only [reflectPoint, huv, ↓reduceIte]
  have hu0 : u ≠ 0 := norm_eq_one_ne_zero hu
  have hv0 : v ≠ 0 := norm_eq_one_ne_zero hv
  have huv0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
  have hsu : star u = u⁻¹ := norm_eq_one_conj_eq_inv hu
  have hsv : star v = v⁻¹ := norm_eq_one_conj_eq_inv hv
  have h_star_vu : star (v - u) = -(v - u) / (u * v) := by
    rw [star_sub, hsu, hsv]
    field_simp
    ring
  have h_star_vu0 : star (v - u) ≠ 0 := star_ne_zero.mpr huv0
  rw [star_div₀, star_sub, hsu, h_star_vu]
  field_simp
  ring

private lemma reflectPoint_injective {u v x y : ℂ}
    (h : reflectPoint u v x = reflectPoint u v y) : x = y := by
  by_cases huv : u = v
  · simpa [reflectPoint, huv] using h
  · simp only [reflectPoint, huv, ↓reduceIte] at h
    have huv0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
    have h1 : star ((x - u) / (v - u)) = star ((y - u) / (v - u)) :=
      mul_left_cancel₀ huv0 (add_left_cancel h)
    have h2 : (x - u) / (v - u) = (y - u) / (v - u) := star_injective h1
    have h3 : x - u = y - u := (div_left_inj₀ huv0).mp h2
    exact sub_left_inj.mp h3

private lemma cross_eq_zero_iff_star {w₁ w₂ : ℂ} :
    cross w₁ w₂ = 0 ↔ w₁ * star w₂ = star w₁ * w₂ := by
  have hre : (w₁ * star w₂ - star w₁ * w₂).re = 0 := by simp
  have him : (w₁ * star w₂ - star w₁ * w₂).im = -2 * cross w₁ w₂ := by simp [cross]; ring
  constructor
  · intro h
    rw [← sub_eq_zero]
    apply Complex.ext
    · rw [hre]; simp
    · rw [him, h]; simp
  · intro h
    have h0 : w₁ * star w₂ - star w₁ * w₂ = 0 := sub_eq_zero.mpr h
    have := congr_arg Complex.im h0
    rw [him] at this
    simp at this
    linarith

private lemma chord_mem_iff {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    cross (q - p) (z - p) = 0 ↔ z + p * q * star z = p + q := by
  rw [cross_eq_zero_iff_star]
  have hp0 : p ≠ 0 := norm_eq_one_ne_zero hp
  have hq0 : q ≠ 0 := norm_eq_one_ne_zero hq
  have hqp0 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hsp : star p = p⁻¹ := norm_eq_one_conj_eq_inv hp
  have hsq : star q = q⁻¹ := norm_eq_one_conj_eq_inv hq
  have hs_qp : star (q - p) = -(q - p) / (p * q) := by
    rw [star_sub, hsp, hsq]
    field_simp
    ring
  rw [star_sub, hsp, hs_qp]
  constructor
  · intro h
    have h1 : (q - p) * (z + p * q * star z - (p + q)) = 0 := by
      calc (q - p) * (z + p * q * star z - (p + q))
          = (q - p) * (z - p) + p * q * ((q - p) * (star z - p⁻¹)) := by
            field_simp; ring
        _ = (q - p) * (z - p) + p * q * ((-(q - p) / (p * q)) * (z - p)) := by
            rw [h]
        _ = 0 := by field_simp; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hqp0)
  · intro h
    calc (q - p) * (star z - p⁻¹)
        = (q - p) * ((p * q * star z - q) / (p * q)) := by field_simp
      _ = (q - p) * ((p - z) / (p * q)) := by
          have : p * q * star z - q = p - z := by
            calc p * q * star z - q = (z + p * q * star z) - (z + q) := by ring
              _ = (p + q) - (z + q) := by rw [h]
              _ = p - z := by ring
          rw [this]
      _ = -(q - p) / (p * q) * (z - p) := by ring

private lemma norm_div_mul_unit {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a * b / c‖ = 1 := by
  rw [Complex.norm_div, Complex.norm_mul, ha, hb, hc, mul_one, div_one]

private lemma unit_chord_ne {a b c : ℂ}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hab : a ≠ b) (hab0 : a + b ≠ 0) :
    c * a / b ≠ b * c / a := by
  intro h
  have h1 : c * (a - b) * (a + b) = 0 := by
    have : c * a ^ 2 = c * b ^ 2 := by
      calc c * a ^ 2 = (c * a / b) * (a * b) := by field_simp
        _ = (b * c / a) * (a * b) := by rw [h]
        _ = c * b ^ 2 := by field_simp
    calc c * (a - b) * (a + b) = c * a ^ 2 - c * b ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr this
  rcases mul_eq_zero.mp h1 with hca | hab'
  · rcases mul_eq_zero.mp hca with hc' | hab'
    · exact hc0 hc'
    · exact hab (sub_eq_zero.mp hab')
  · exact hab0 hab'

private lemma reflect_pair_on_chord {a b c K1 K2 : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hab : a ≠ b) (hab0 : a + b ≠ 0) (hbc0 : b + c ≠ 0) (hca0 : c + a ≠ 0)
    (hK1 : K1 = (a * b + b * c + c * a - a ^ 2) / (b + c))
    (hK2 : K2 = (b * c + c * a + a * b - b ^ 2) / (c + a))
    (hK12 : K1 ≠ K2) :
    let P := reflectPoint a b K1
    let Q := reflectPoint a b K2
    let Z := c * a / b
    let Y := b * c / a
    P ≠ Q ∧ cross (Y - Z) (P - Z) = 0 ∧ cross (Y - Z) (Q - Z) = 0 := by
  intro P Q Z Y
  have ha0 : a ≠ 0 := norm_eq_one_ne_zero ha
  have hb0 : b ≠ 0 := norm_eq_one_ne_zero hb
  have hc0 : c ≠ 0 := norm_eq_one_ne_zero hc
  have hZ : ‖Z‖ = 1 := norm_div_mul_unit hc ha hb
  have hY : ‖Y‖ = 1 := norm_div_mul_unit hb hc ha
  have hZY : Z ≠ Y := unit_chord_ne ha0 hb0 hc0 hab hab0
  have hPQ : P ≠ Q := fun h => hK12 (reflectPoint_injective h)
  have hbc_inv : b⁻¹ + c⁻¹ = (b + c) / (b * c) := by field_simp; ring
  have hca_inv : c⁻¹ + a⁻¹ = (c + a) / (c * a) := by field_simp; ring
  have hP_eq : P = c * (a ^ 2 + b ^ 2) / (a * (b + c)) := by
    change reflectPoint a b K1 = _
    rw [reflectPoint_unit ha hb hab, hK1]
    simp only [Complex.star_def, map_div₀, map_sub, map_add, map_mul, map_pow]
    rw [← Complex.star_def, norm_eq_one_conj_eq_inv ha, norm_eq_one_conj_eq_inv hb, norm_eq_one_conj_eq_inv hc]
    rw [hbc_inv]
    field_simp
    ring
  have hQ_eq : Q = c * (a ^ 2 + b ^ 2) / (b * (c + a)) := by
    change reflectPoint a b K2 = _
    rw [reflectPoint_unit ha hb hab, hK2]
    simp only [Complex.star_def, map_div₀, map_sub, map_add, map_mul, map_pow]
    rw [← Complex.star_def, norm_eq_one_conj_eq_inv ha, norm_eq_one_conj_eq_inv hb, norm_eq_one_conj_eq_inv hc]
    rw [hca_inv]
    field_simp
    ring
  have hPZ : cross (Y - Z) (P - Z) = 0 := by
    rw [chord_mem_iff hZ hY hZY, hP_eq]
    simp only [Complex.star_def, map_div₀, map_add, map_mul, map_pow]
    rw [← Complex.star_def, norm_eq_one_conj_eq_inv ha, norm_eq_one_conj_eq_inv hb, norm_eq_one_conj_eq_inv hc]
    rw [hbc_inv]
    dsimp only [Z, Y]
    field_simp
    ring
  have hQZ : cross (Y - Z) (Q - Z) = 0 := by
    rw [chord_mem_iff hZ hY hZY, hQ_eq]
    simp only [Complex.star_def, map_div₀, map_add, map_mul, map_pow]
    rw [← Complex.star_def, norm_eq_one_conj_eq_inv ha, norm_eq_one_conj_eq_inv hb, norm_eq_one_conj_eq_inv hc]
    rw [hca_inv]
    dsimp only [Z, Y]
    field_simp
    ring
  exact ⟨hPQ, hPZ, hQZ⟩

private lemma lineInter_eq_of_onLinePair {l1 l2 : Plane × Plane} {P : Plane}
    (h_nonpar : cross (lineDir l1) (lineDir l2) ≠ 0)
    (h1 : onLinePair l1 P) (h2 : onLinePair l2 P) :
    lineInter l1 l2 = P := by
  have hu0 : lineDir l1 ≠ 0 := by
    intro h; apply h_nonpar; rw [h]; simp [cross]
  obtain ⟨t, ht⟩ := exists_real_mul_of_cross_zero hu0 h1
  have hP_eq : P = l1.1 + (t : ℂ) * lineDir l1 := by
    calc P = l1.1 + (P - l1.1) := by ring
      _ = l1.1 + (t : ℂ) * lineDir l1 := by rw [ht]
  have h2' : cross (l2.2 - l2.1) ((l1.1 - l2.1) + (t : ℂ) * lineDir l1) = 0 := by
    have : P - l2.1 = (l1.1 - l2.1) + (t : ℂ) * lineDir l1 := by rw [hP_eq]; ring
    rwa [← this]
  have h_lin : cross (l2.2 - l2.1) (l1.1 - l2.1) + t * cross (l2.2 - l2.1) (lineDir l1) = 0 := by
    have hexp : cross (l2.2 - l2.1) ((l1.1 - l2.1) + (t : ℂ) * lineDir l1) =
        cross (l2.2 - l2.1) (l1.1 - l2.1) + t * cross (l2.2 - l2.1) (lineDir l1) := by
      simp [cross]; ring
    linarith
  have ht_eq : t = cross (l2.1 - l1.1) (l2.2 - l2.1) / cross (lineDir l1) (lineDir l2) := by
    have hc1 : cross (l2.2 - l2.1) (l1.1 - l2.1) = cross (l2.1 - l1.1) (l2.2 - l2.1) := by
      simp [cross]; ring
    have hc2 : cross (l2.2 - l2.1) (lineDir l1) = -cross (lineDir l1) (lineDir l2) := by
      exact cross_anticomm _ _
    rw [hc1, hc2] at h_lin
    field_simp
    linarith
  rw [hP_eq, ht_eq]
  rfl

private lemma dir_smul_of_chord {p q r s : ℂ}
    (hpq : p ≠ q) (hrs : r ≠ s)
    (hr : cross (q - p) (r - p) = 0) (hs : cross (q - p) (s - p) = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ s - r = (t : ℂ) * (q - p) := by
  have hqp0 : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  obtain ⟨tr, htr⟩ := exists_real_mul_of_cross_zero hqp0 hr
  obtain ⟨ts, hts⟩ := exists_real_mul_of_cross_zero hqp0 hs
  refine ⟨ts - tr, ?_, ?_⟩
  · intro h0
    apply hrs
    have htr_ts : tr = ts := (sub_eq_zero.mp h0).symm
    calc r = p + (r - p) := by ring
      _ = p + (tr : ℂ) * (q - p) := by rw [htr]
      _ = p + (ts : ℂ) * (q - p) := by rw [htr_ts]
      _ = p + (s - p) := by rw [hts]
      _ = s := by ring
  · calc s - r = (s - p) - (r - p) := by ring
      _ = (ts : ℂ) * (q - p) - (tr : ℂ) * (q - p) := by rw [hts, htr]
      _ = ((ts - tr : ℝ) : ℂ) * (q - p) := by push_cast; ring

private lemma onLinePair_of_chord {p q r s z : ℂ}
    (hpq : p ≠ q)
    (hr : cross (q - p) (r - p) = 0) (hs : cross (q - p) (s - p) = 0)
    (hz : cross (q - p) (z - p) = 0) :
    onLinePair (r, s) z := by
  have hqp0 : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  obtain ⟨tr, htr⟩ := exists_real_mul_of_cross_zero hqp0 hr
  obtain ⟨ts, hts⟩ := exists_real_mul_of_cross_zero hqp0 hs
  obtain ⟨tz, htz⟩ := exists_real_mul_of_cross_zero hqp0 hz
  have h1 : s - r = ((ts - tr : ℝ) : ℂ) * (q - p) := by
    calc s - r = (s - p) - (r - p) := by ring
      _ = (ts : ℂ) * (q - p) - (tr : ℂ) * (q - p) := by rw [hts, htr]
      _ = ((ts - tr : ℝ) : ℂ) * (q - p) := by push_cast; ring
  have h2 : z - r = ((tz - tr : ℝ) : ℂ) * (q - p) := by
    calc z - r = (z - p) - (r - p) := by ring
      _ = (tz : ℂ) * (q - p) - (tr : ℂ) * (q - p) := by rw [htz, htr]
      _ = ((tz - tr : ℝ) : ℂ) * (q - p) := by push_cast; ring
  change cross (s - r) (z - r) = 0
  rw [h1, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]

private lemma triangleOnCircle_of_chords
    {X Y Z : ℂ} {l1 l2 l3 : Plane × Plane}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1)
    (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hZX : Z ≠ X)
    (hl1_ne : l1.1 ≠ l1.2) (hl1_1 : cross (Y - Z) (l1.1 - Z) = 0) (hl1_2 : cross (Y - Z) (l1.2 - Z) = 0)
    (hl2_ne : l2.1 ≠ l2.2) (hl2_1 : cross (Z - X) (l2.1 - X) = 0) (hl2_2 : cross (Z - X) (l2.2 - X) = 0)
    (hl3_ne : l3.1 ≠ l3.2) (hl3_1 : cross (X - Y) (l3.1 - Y) = 0) (hl3_2 : cross (X - Y) (l3.2 - Y) = 0) :
    triangleOnCircle 0 1 l1 l2 l3 := by
  have h_nc : cross (Y - X) (Z - X) ≠ 0 := noncollinear_unit_of_ne hX hY hZ hXY hYZ hZX
  have h_c12 : cross (Y - Z) (Z - X) ≠ 0 := by
    have : cross (Y - Z) (Z - X) = cross (Y - X) (Z - X) := by simp [cross]; ring
    rw [this]; exact h_nc
  have h_c23 : cross (Z - X) (X - Y) ≠ 0 := by
    have : cross (Z - X) (X - Y) = cross (Y - X) (Z - X) := by simp [cross]; ring
    rw [this]; exact h_nc
  have h_c31 : cross (X - Y) (Y - Z) ≠ 0 := by
    have : cross (X - Y) (Y - Z) = cross (Y - X) (Z - X) := by simp [cross]; ring
    rw [this]; exact h_nc
  obtain ⟨t1, ht1, hd1⟩ := dir_smul_of_chord hYZ.symm hl1_ne hl1_1 hl1_2
  obtain ⟨t2, ht2, hd2⟩ := dir_smul_of_chord hZX.symm hl2_ne hl2_1 hl2_2
  obtain ⟨t3, ht3, hd3⟩ := dir_smul_of_chord hXY.symm hl3_ne hl3_1 hl3_2
  have hdir1 : lineDir l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl1_ne)
  have hdir2 : lineDir l2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl2_ne)
  have hdir3 : lineDir l3 ≠ 0 := sub_ne_zero.mpr (Ne.symm hl3_ne)
  have h12 : cross (lineDir l1) (lineDir l2) ≠ 0 := by
    change cross (l1.2 - l1.1) (l2.2 - l2.1) ≠ 0
    rw [hd1, hd2, cross_smul_left, cross_smul_right]
    exact mul_ne_zero ht1 (mul_ne_zero ht2 h_c12)
  have h23 : cross (lineDir l2) (lineDir l3) ≠ 0 := by
    change cross (l2.2 - l2.1) (l3.2 - l3.1) ≠ 0
    rw [hd2, hd3, cross_smul_left, cross_smul_right]
    exact mul_ne_zero ht2 (mul_ne_zero ht3 h_c23)
  have h31 : cross (lineDir l3) (lineDir l1) ≠ 0 := by
    change cross (l3.2 - l3.1) (l1.2 - l1.1) ≠ 0
    rw [hd3, hd1, cross_smul_left, cross_smul_right]
    exact mul_ne_zero ht3 (mul_ne_zero ht1 h_c31)
  have hl1_Z : onLinePair l1 Z := onLinePair_of_chord hYZ.symm hl1_1 hl1_2 (by simp [cross])
  have hl1_Y : onLinePair l1 Y := onLinePair_of_chord hYZ.symm hl1_1 hl1_2 (cross_self _)
  have hl2_X : onLinePair l2 X := onLinePair_of_chord hZX.symm hl2_1 hl2_2 (by simp [cross])
  have hl2_Z : onLinePair l2 Z := onLinePair_of_chord hZX.symm hl2_1 hl2_2 (cross_self _)
  have hl3_Y : onLinePair l3 Y := onLinePair_of_chord hXY.symm hl3_1 hl3_2 (by simp [cross])
  have hl3_X : onLinePair l3 X := onLinePair_of_chord hXY.symm hl3_1 hl3_2 (cross_self _)
  have hi12 : lineInter l1 l2 = Z := lineInter_eq_of_onLinePair h12 hl1_Z hl2_Z
  have hi23 : lineInter l2 l3 = X := lineInter_eq_of_onLinePair h23 hl2_X hl3_X
  have hi31 : lineInter l3 l1 = Y := lineInter_eq_of_onLinePair h31 hl3_Y hl1_Y
  refine ⟨hdir1, hdir2, hdir3, h12, h23, h31, ?_⟩
  rw [hi12, hi23, hi31]
  refine ⟨hl1_Z, hl2_Z, hl2_X, hl3_X, hl3_Y, hl1_Y, ?_, ?_, ?_, hZX, hXY, hYZ⟩
  · simp [dist, hZ]
  · simp [dist, hX]
  · simp [dist, hY]

private lemma triangleOnCircle_scale_trans
    {I : Plane} {r : ℝ} (hr : 0 < r) (l1 l2 l3 : Plane × Plane)
    (h : triangleOnCircle 0 1
      ((l1.1 - I) / (r : ℂ), (l1.2 - I) / (r : ℂ))
      ((l2.1 - I) / (r : ℂ), (l2.2 - I) / (r : ℂ))
      ((l3.1 - I) / (r : ℂ), (l3.2 - I) / (r : ℂ))) :
    triangleOnCircle I r l1 l2 l3 := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ : Plane → Plane := fun z => (z - I) / (r : ℂ)
  let φL : Plane × Plane → Plane × Plane := fun l => (φ l.1, φ l.2)
  have hφ_sub : ∀ P Q, φ P - φ Q = ((1 / r : ℝ) : ℂ) * (P - Q) := fun P Q => by
    simp only [φ]
    push_cast
    field_simp
    ring
  have hφ_inj : ∀ P Q, φ P = φ Q → P = Q := fun P Q hPQ => by
    simp only [φ] at hPQ
    have : P - I = Q - I := (div_left_inj₀ hr0).mp hPQ
    exact sub_left_inj.mp this
  have hφ_lineDir : ∀ l, lineDir (φL l) = ((1 / r : ℝ) : ℂ) * lineDir l := fun l =>
    hφ_sub l.2 l.1
  have hφ_onLinePair : ∀ l P, onLinePair (φL l) (φ P) ↔ onLinePair l P := fun l P => by
    simp only [onLinePair, φL]
    rw [hφ_sub l.2 l.1, hφ_sub P l.1, cross_smul_left, cross_smul_right]
    have h1r : (1 / r : ℝ) ≠ 0 := one_div_ne_zero hr.ne'
    constructor
    · intro h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h1r)).resolve_left h1r
    · intro h0; rw [h0, mul_zero, mul_zero]
  have hφ_lineInter : ∀ l₁ l₂,
      cross (lineDir l₁) (lineDir l₂) ≠ 0 →
      φ (lineInter l₁ l₂) = lineInter (φL l₁) (φL l₂) := fun l₁ l₂ _ => by
    simp only [lineInter, φL]
    rw [hφ_sub l₁.2 l₁.1, hφ_sub l₂.2 l₂.1, hφ_sub l₂.1 l₁.1]
    rw [cross_smul_left, cross_smul_right, cross_smul_left, cross_smul_right]
    have h1r : (1 / r : ℝ) ≠ 0 := one_div_ne_zero hr.ne'
    have h_div : (1 / r * (1 / r * cross (l₂.1 - l₁.1) (l₂.2 - l₂.1))) /
        (1 / r * (1 / r * cross (l₁.2 - l₁.1) (l₂.2 - l₂.1))) =
        cross (l₂.1 - l₁.1) (l₂.2 - l₂.1) / cross (l₁.2 - l₁.1) (l₂.2 - l₂.1) := by
      field_simp
    rw [h_div]
    simp only [φ]
    push_cast
    field_simp
    ring
  have hφ_dist : ∀ P, dist 0 (φ P) = 1 → dist I P = r := fun P hP => by
    simp only [dist, sub_zero, φ] at hP ⊢
    rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le] at hP
    field_simp at hP
    linarith
  rcases h with ⟨hd1, hd2, hd3, hc12, hc23, hc31, ho1, ho2, ho3, ho4, ho5, ho6, hdx, hdy, hdz, hxy, hyz, hzx⟩
  have hd1' : lineDir l1 ≠ 0 := fun h0 => hd1 (by rw [hφ_lineDir l1, h0, mul_zero])
  have hd2' : lineDir l2 ≠ 0 := fun h0 => hd2 (by rw [hφ_lineDir l2, h0, mul_zero])
  have hd3' : lineDir l3 ≠ 0 := fun h0 => hd3 (by rw [hφ_lineDir l3, h0, mul_zero])
  have hc12' : cross (lineDir l1) (lineDir l2) ≠ 0 := fun h0 =>
    hc12 (by rw [hφ_lineDir l1, hφ_lineDir l2, cross_smul_left, cross_smul_right, h0, mul_zero, mul_zero])
  have hc23' : cross (lineDir l2) (lineDir l3) ≠ 0 := fun h0 =>
    hc23 (by rw [hφ_lineDir l2, hφ_lineDir l3, cross_smul_left, cross_smul_right, h0, mul_zero, mul_zero])
  have hc31' : cross (lineDir l3) (lineDir l1) ≠ 0 := fun h0 =>
    hc31 (by rw [hφ_lineDir l3, hφ_lineDir l1, cross_smul_left, cross_smul_right, h0, mul_zero, mul_zero])
  refine ⟨hd1', hd2', hd3', hc12', hc23', hc31', ?_⟩
  dsimp only
  rw [← hφ_onLinePair l1, ← hφ_onLinePair l2, ← hφ_onLinePair l2, ← hφ_onLinePair l3,
      ← hφ_onLinePair l3, ← hφ_onLinePair l1]
  rw [hφ_lineInter l1 l2 hc12', hφ_lineInter l2 l3 hc23', hφ_lineInter l3 l1 hc31']
  refine ⟨ho1, ho2, ho3, ho4, ho5, ho6, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ_dist _ (by rw [hφ_lineInter l1 l2 hc12']; exact hdx)
  · exact hφ_dist _ (by rw [hφ_lineInter l2 l3 hc23']; exact hdy)
  · exact hφ_dist _ (by rw [hφ_lineInter l3 l1 hc31']; exact hdz)
  · exact fun h0 => hxy (by rw [← hφ_lineInter l1 l2 hc12', ← hφ_lineInter l2 l3 hc23', h0])
  · exact fun h0 => hyz (by rw [← hφ_lineInter l2 l3 hc23', ← hφ_lineInter l3 l1 hc31', h0])
  · exact fun h0 => hzx (by rw [← hφ_lineInter l3 l1 hc31', ← hφ_lineInter l1 l2 hc12', h0])

private lemma dot_eq_of_onSegment_perp {X Y T Z u : Plane}
    (h_perp : dot u (Y - X) = 0) (hT : onSegment X Y T) (hZ : onSegment X Y Z) :
    dot Z u = dot T u := by
  rcases hT with ⟨s, _, _, hs⟩
  rcases hZ with ⟨t, _, _, ht⟩
  have hZT : Z - T = ((t - s : ℝ) : ℂ) * (Y - X) := by
    rw [ht, hs]
    push_cast
    ring
  have h0 : dot (Z - T) u = 0 := by
    rw [hZT, dot_smul_left, dot_comm, h_perp, mul_zero]
  rw [dot_sub_left] at h0
  linarith

private lemma normalized_foot_eq {A B C K a b c : Plane}
    (hBC : B ≠ C)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbc : b ≠ c)
    (ha_on : onSegment B C a) (ha_perp : dot a (C - B) = 0)
    (hb_on : onSegment C A b) (hb_perp : dot b (A - C) = 0)
    (hc_on : onSegment A B c) (hc_perp : dot c (B - A) = 0)
    (hK_on : onSegment B C K) (hK_perp : dot (A - K) (C - B) = 0) :
    b + c ≠ 0 ∧ K = (a * b + b * c + c * a - a ^ 2) / (b + c) := by
  have hb_seg_A : onSegment C A A := ⟨1, zero_le_one, le_rfl, by simp⟩
  have hc_seg_A : onSegment A B A := ⟨0, le_rfl, zero_le_one, by simp⟩
  have hAb : dot A b = 1 := by
    calc dot A b = dot b b := dot_eq_of_onSegment_perp hb_perp hb_on hb_seg_A
      _ = 1 := by rw [dot_self_eq_norm_sq, hb, one_pow]
  have hAc : dot A c = 1 := by
    calc dot A c = dot c c := dot_eq_of_onSegment_perp hc_perp hc_on hc_seg_A
      _ = 1 := by rw [dot_self_eq_norm_sq, hc, one_pow]
  have hbc0 : b + c ≠ 0 := by
    intro h0
    have h_eq : b = -c := eq_neg_of_add_eq_zero_left h0
    rw [h_eq] at hAb
    have h_neg : dot A (-c) = -dot A c := by simp [dot]; ring
    linarith
  have h_Ab_eq : A + b ^ 2 * star A = 2 * b := (dot_eq_one_iff_unit hb).mp hAb
  have h_Ac_eq : A + c ^ 2 * star A = 2 * c := (dot_eq_one_iff_unit hc).mp hAc
  have h_b2c2 : b ^ 2 - c ^ 2 ≠ 0 := by
    have : b ^ 2 - c ^ 2 = (b - c) * (b + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hbc) hbc0
  have h_starA : star A = 2 / (b + c) := by
    have h1 : (b ^ 2 - c ^ 2) * star A = 2 * (b - c) := by
      calc (b ^ 2 - c ^ 2) * star A = (A + b ^ 2 * star A) - (A + c ^ 2 * star A) := by ring
        _ = 2 * b - 2 * c := by rw [h_Ab_eq, h_Ac_eq]
        _ = 2 * (b - c) := by ring
    have h2 : (b - c) * (b + c) * star A = (b - c) * 2 := by
      calc (b - c) * (b + c) * star A = (b ^ 2 - c ^ 2) * star A := by ring
        _ = 2 * (b - c) := h1
        _ = (b - c) * 2 := by ring
    have h3 : (b + c) * star A = 2 := mul_left_cancel₀ (sub_ne_zero.mpr hbc) (
      calc (b - c) * ((b + c) * star A) = (b - c) * (b + c) * star A := by ring
        _ = (b - c) * 2 := h2)
    exact eq_div_of_mul_eq hbc0 (by rw [mul_comm, h3])
  have h_A : A = 2 * b * c / (b + c) := by
    calc A = 2 * b - b ^ 2 * star A := eq_sub_of_add_eq h_Ab_eq
      _ = 2 * b - b ^ 2 * (2 / (b + c)) := by rw [h_starA]
      _ = 2 * b * c / (b + c) := by field_simp; ring
  have hKa : dot K a = 1 := by
    calc dot K a = dot a a := dot_eq_of_onSegment_perp ha_perp ha_on hK_on
      _ = 1 := by rw [dot_self_eq_norm_sq, ha, one_pow]
  have h_Ka_eq : K + a ^ 2 * star K = 2 * a := (dot_eq_one_iff_unit ha).mp hKa
  have h_cross_AK : cross (A - K) a = 0 := by
    have hCB : C - B ≠ 0 := sub_ne_zero.mpr hBC.symm
    have ha_perp' : dot (C - B) a = 0 := by rw [dot_comm]; exact ha_perp
    have hK_perp' : dot (C - B) (A - K) = 0 := by rw [dot_comm]; exact hK_perp
    exact cross_eq_zero_of_dot_zero hCB hK_perp' ha_perp'
  have h_AK_star : (A - K) - a ^ 2 * star (A - K) = 0 := (cross_eq_zero_iff_unit ha).mp h_cross_AK
  have h_K_sub : K - a ^ 2 * star K = A - a ^ 2 * star A := by
    have : star (A - K) = star A - star K := star_sub A K
    rw [this] at h_AK_star
    calc K - a ^ 2 * star K = (A - a ^ 2 * star A) - ((A - K) - a ^ 2 * (star A - star K)) := by ring
      _ = A - a ^ 2 * star A := by rw [h_AK_star, sub_zero]
  refine ⟨hbc0, ?_⟩
  have h2K : 2 * K = 2 * ((a * b + b * c + c * a - a ^ 2) / (b + c)) := by
    calc 2 * K = (K + a ^ 2 * star K) + (K - a ^ 2 * star K) := by ring
      _ = 2 * a + (A - a ^ 2 * star A) := by rw [h_Ka_eq, h_K_sub]
      _ = 2 * a + (2 * b * c / (b + c) - a ^ 2 * (2 / (b + c))) := by rw [h_starA, h_A]
      _ = 2 * ((a * b + b * c + c * a - a ^ 2) / (b + c)) := by field_simp; ring
  exact mul_left_cancel₀ (two_ne_zero) h2K

/-- Main theorem: IMO 2000 Problem 6. -/
public theorem imo_2000_p6 : statement := by
  intro A B C I r K1 K2 K3 L1 L2 L3 h_acute hr _h_inside hK1 hK2 hK3 hL1 hL2 hL3
    hL12 hL23 hL31 hK12 hK23 hK31
  rcases h_acute with ⟨h_nc, _, _, _⟩
  obtain ⟨hAB, hBC, hCA⟩ := ne_of_cross_ne_zero h_nc
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let φ : Plane → Plane := fun z => (z - I) / (r : ℂ)
  have hφ_inj : ∀ P Q, φ P = φ Q → P = Q := fun P Q hPQ => by
    simp only [φ] at hPQ
    exact sub_left_inj.mp ((div_left_inj₀ hr0).mp hPQ)
  have hφ_ne : ∀ {P Q}, P ≠ Q → φ P ≠ φ Q := fun hPQ h => hPQ (hφ_inj _ _ h)
  have hφ_onSeg : ∀ {X Y Z}, onSegment X Y Z → onSegment (φ X) (φ Y) (φ Z) := by
    intro X Y Z ⟨t, ht0, ht1, hZ⟩
    refine ⟨t, ht0, ht1, ?_⟩
    simp only [φ, hZ]
    push_cast
    field_simp
    ring
  have hφ_dot0 : ∀ {P Q R S}, dot (P - Q) (R - S) = 0 → dot (φ P - φ Q) (φ R - φ S) = 0 := by
    intro P Q R S h
    have h1 : φ P - φ Q = ((1 / r : ℝ) : ℂ) * (P - Q) := by
      simp only [φ]; push_cast; field_simp; ring
    have h2 : φ R - φ S = ((1 / r : ℝ) : ℂ) * (R - S) := by
      simp only [φ]; push_cast; field_simp; ring
    rw [h1, h2, dot_smul_left, dot_smul_right, h, mul_zero, mul_zero]
  have hφ_norm1 : ∀ {T}, dist I T = r → ‖φ T‖ = 1 := by
    intro T hT
    simp only [φ, dist] at hT ⊢
    rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hT, div_self hr.ne']
  have hφ_reflect : ∀ U V Z, φ (reflectPoint U V Z) = reflectPoint (φ U) (φ V) (φ Z) := by
    intro U V Z
    by_cases hUV : U = V
    · subst hUV; simp [reflectPoint]
    · have hUV' : φ U ≠ φ V := hφ_ne hUV
      simp only [reflectPoint, hUV, hUV', ↓reduceIte]
      have h1 : φ V - φ U = (V - U) / (r : ℂ) := by simp only [φ]; ring
      have h2 : φ Z - φ U = (Z - U) / (r : ℂ) := by simp only [φ]; ring
      have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
      calc φ (U + (V - U) * star ((Z - U) / (V - U)))
          = φ U + ((V - U) / (r : ℂ)) * star ((Z - U) / (V - U)) := by
            simp only [φ]; ring
        _ = φ U + (φ V - φ U) * star ((φ Z - φ U) / (φ V - φ U)) := by
            rw [h1, h2]
            congr 2
            field_simp
  let A' := φ A; let B' := φ B; let C' := φ C
  let K1' := φ K1; let K2' := φ K2; let K3' := φ K3
  let a := φ L1; let b := φ L2; let c := φ L3
  have ha : ‖a‖ = 1 := hφ_norm1 hL1.2.2
  have hb : ‖b‖ = 1 := hφ_norm1 hL2.2.2
  have hc : ‖c‖ = 1 := hφ_norm1 hL3.2.2
  have hab : a ≠ b := hφ_ne hL12
  have hbc : b ≠ c := hφ_ne hL23
  have hca : c ≠ a := hφ_ne hL31
  have ha_perp : dot a (C' - B') = 0 := by
    have : dot (L1 - I) (C - B) = 0 := hL1.2.1
    simpa [a, B', C', φ] using hφ_dot0 this
  have hb_perp : dot b (A' - C') = 0 := by
    have : dot (L2 - I) (A - C) = 0 := hL2.2.1
    simpa [b, C', A', φ] using hφ_dot0 this
  have hc_perp : dot c (B' - A') = 0 := by
    have : dot (L3 - I) (B - A) = 0 := hL3.2.1
    simpa [c, A', B', φ] using hφ_dot0 this
  have ha_on : onSegment B' C' a := hφ_onSeg hL1.1
  have hb_on : onSegment C' A' b := hφ_onSeg hL2.1
  have hc_on : onSegment A' B' c := hφ_onSeg hL3.1
  have hK1_on : onSegment B' C' K1' := hφ_onSeg hK1.1
  have hK2_on : onSegment C' A' K2' := hφ_onSeg hK2.1
  have hK3_on : onSegment A' B' K3' := hφ_onSeg hK3.1
  have hK1_perp : dot (A' - K1') (C' - B') = 0 := hφ_dot0 hK1.2
  have hK2_perp : dot (B' - K2') (A' - C') = 0 := hφ_dot0 hK2.2
  have hK3_perp : dot (C' - K3') (B' - A') = 0 := hφ_dot0 hK3.2
  obtain ⟨hbc0, hK1_eq⟩ := normalized_foot_eq (hφ_ne hBC) ha hb hc hbc
    ha_on ha_perp hb_on hb_perp hc_on hc_perp hK1_on hK1_perp
  obtain ⟨hca0, hK2_eq⟩ := normalized_foot_eq (hφ_ne hCA) hb hc ha hca
    hb_on hb_perp hc_on hc_perp ha_on ha_perp hK2_on hK2_perp
  obtain ⟨hab0, hK3_eq⟩ := normalized_foot_eq (hφ_ne hAB) hc ha hb hab
    hc_on hc_perp ha_on ha_perp hb_on hb_perp hK3_on hK3_perp
  let X := a * b / c
  let Y := b * c / a
  let Z := c * a / b
  have hX : ‖X‖ = 1 := norm_div_mul_unit ha hb hc
  have hY : ‖Y‖ = 1 := norm_div_mul_unit hb hc ha
  have hZ : ‖Z‖ = 1 := norm_div_mul_unit hc ha hb
  have ha0 : a ≠ 0 := norm_eq_one_ne_zero ha
  have hb0 : b ≠ 0 := norm_eq_one_ne_zero hb
  have hc0 : c ≠ 0 := norm_eq_one_ne_zero hc
  have hXY : X ≠ Y := (unit_chord_ne hc0 ha0 hb0 hca hca0).symm
  have hYZ : Y ≠ Z := (unit_chord_ne ha0 hb0 hc0 hab hab0).symm
  have hZX : Z ≠ X := (unit_chord_ne hb0 hc0 ha0 hbc hbc0).symm
  obtain ⟨hl1_ne, hl1_1, hl1_2⟩ := reflect_pair_on_chord ha hb hc hab hab0 hbc0 hca0
    hK1_eq hK2_eq (hφ_ne hK12)
  obtain ⟨hl2_ne, hl2_1, hl2_2⟩ := reflect_pair_on_chord hb hc ha hbc hbc0 hca0 hab0
    hK2_eq hK3_eq (hφ_ne hK23)
  obtain ⟨hl3_ne, hl3_1, hl3_2⟩ := reflect_pair_on_chord hc ha hb hca hca0 hab0 hbc0
    hK3_eq hK1_eq (hφ_ne hK31)
  have h_norm_tri : triangleOnCircle 0 1
      (reflectPoint a b K1', reflectPoint a b K2')
      (reflectPoint b c K2', reflectPoint b c K3')
      (reflectPoint c a K3', reflectPoint c a K1') :=
    triangleOnCircle_of_chords hX hY hZ hXY hYZ hZX
      hl1_ne hl1_1 hl1_2 hl2_ne hl2_1 hl2_2 hl3_ne hl3_1 hl3_2
  apply triangleOnCircle_scale_trans hr
  simpa only [reflectLine, hφ_reflect, a, b, c, K1', K2', K3', φ] using h_norm_tri

end Imo2000P6
