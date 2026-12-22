/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2018/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2018P6` -> `Imo2018P6`; `public theorem main`
-> `public theorem imo_2018_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Imo2018P6

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The (ordinary, undirected) angle `∠PQR`, with vertex `Q`. -/
@[expose] public noncomputable def angleAt (P Q R : Plane) : ℝ :=
  InnerProductGeometry.angle (P - Q) (R - Q)

/-- The signed turn at `B` along the polygon `A, B, C`. -/
@[expose] public def turn (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- `ABCD` is a strictly convex quadrilateral in the given cyclic order: all
four consecutive turns have the same strict sign. -/
@[expose] public def convexQuad (A B C D : Plane) : Prop :=
  (0 < turn A B C ∧ 0 < turn B C D ∧ 0 < turn C D A ∧ 0 < turn D A B) ∨
    (turn A B C < 0 ∧ turn B C D < 0 ∧ turn C D A < 0 ∧ turn D A B < 0)

/-- `X` lies strictly inside the convex quadrilateral `ABCD`, encoded by the
four side half-plane conditions: for one of the two orientations, all four
cross products of a side with `X - vertex` have the same strict sign. -/
@[expose] public def strictlyInsideQuad (A B C D X : Plane) : Prop :=
  (0 < cross (B - A) (X - A) ∧ 0 < cross (C - B) (X - B) ∧
      0 < cross (D - C) (X - C) ∧ 0 < cross (A - D) (X - D)) ∨
    (cross (B - A) (X - A) < 0 ∧ cross (C - B) (X - B) < 0 ∧
      cross (D - C) (X - C) < 0 ∧ cross (A - D) (X - D) < 0)

/-- Complete statement of IMO 2018 Problem 6.

The quadrilateral `ABCD` is strictly convex in the cyclic order `A,B,C,D` and
satisfies `AB · CD = BC · DA`. The point `X` lies strictly inside it and
satisfies `∠XAB = ∠XCD` and `∠XBC = ∠XDA`. The conclusion is
`∠BXA + ∠DXC = 180°`, expressed in radians as `Real.pi`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D X : Plane,
    convexQuad A B C D →
    dist A B * dist C D = dist B C * dist D A →
    strictlyInsideQuad A B C D X →
    angleAt X A B = angleAt X C D →
    angleAt X B C = angleAt X D A →
    angleAt B X A + angleAt D X C = Real.pi

private def toC (p : Plane) : ℂ := ⟨p 0, p 1⟩

private def ccross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

private def cdot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

private lemma toC_sub (p q : Plane) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

private lemma cross_eq_ccross (p q : Plane) : cross p q = ccross (toC p) (toC q) := rfl

private lemma inner_eq_cdot (p q : Plane) : inner ℝ p q = cdot (toC p) (toC q) := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, cdot, toC, mul_comm]

private lemma norm_eq_norm_toC (p : Plane) : ‖p‖ = ‖toC p‖ := by
  have h1 : ‖p‖ ^ 2 = cdot (toC p) (toC p) := by
    rw [← inner_eq_cdot, real_inner_self_eq_norm_sq]
  have h2 : ‖toC p‖ ^ 2 = cdot (toC p) (toC p) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [cdot]
  nlinarith [norm_nonneg p, norm_nonneg (toC p)]

private lemma dist_eq_norm_toC (p q : Plane) : dist p q = ‖toC p - toC q‖ := by
  rw [dist_eq_norm, norm_eq_norm_toC, toC_sub]

private lemma cos_angle_eq_cdot (p q : Plane) :
    Real.cos (InnerProductGeometry.angle p q) = cdot (toC p) (toC q) / (‖toC p‖ * ‖toC q‖) := by
  rw [InnerProductGeometry.cos_angle, inner_eq_cdot, norm_eq_norm_toC, norm_eq_norm_toC]

private lemma ccross_pos_ne_zero {a b : ℂ} (h : 0 < ccross a b) : a ≠ 0 ∧ b ≠ 0 ∧ b - a ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp [ccross] at h
  · rintro rfl; simp [ccross] at h
  · intro hba
    have : b = a := sub_eq_zero.mp hba
    subst this
    simp [ccross] at h
    linarith

private lemma ccross_neg_left (a b : ℂ) : ccross (-a) b = -ccross a b := by
  simp [ccross]; ring

private lemma ccross_sub_right (a b : ℂ) : ccross a (b - a) = ccross a b := by
  simp [ccross]; ring

private lemma ccross_anticomm (a b : ℂ) : ccross a b = -ccross b a := by
  simp [ccross]; ring

private lemma cdot_neg_left (a b : ℂ) : cdot (-a) b = -cdot a b := by
  simp [cdot]; ring

private lemma lagrange_id (a b : ℂ) : cdot a b ^ 2 + ccross a b ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp [cdot, ccross]
  ring

private lemma ratio_mul_eq_pos {a₁ b₁ a₂ b₂ : ℂ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hc₁ : ccross a₁ b₁ < 0) (hc₂ : ccross a₂ b₂ < 0)
    (hcos : cdot a₁ b₁ / (‖a₁‖ * ‖b₁‖) = cdot a₂ b₂ / (‖a₂‖ * ‖b₂‖)) :
    (b₁ / a₁) * (a₂ / b₂) = ((‖b₁‖ * ‖a₂‖) / (‖a₁‖ * ‖b₂‖) : ℝ) := by
  have na₁ : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁
  have nb₁ : 0 < ‖b₁‖ := norm_pos_iff.mpr hb₁
  have na₂ : 0 < ‖a₂‖ := norm_pos_iff.mpr ha₂
  have nb₂ : 0 < ‖b₂‖ := norm_pos_iff.mpr hb₂
  have h1 : cdot a₁ b₁ * (‖a₂‖ * ‖b₂‖) = cdot a₂ b₂ * (‖a₁‖ * ‖b₁‖) := by
    field_simp at hcos
    linarith
  have hsin_sq : (ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖)) ^ 2 = (ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖)) ^ 2 := by
    have L1 := lagrange_id a₁ b₁
    have L2 := lagrange_id a₂ b₂
    have hL1 : ccross a₁ b₁ ^ 2 = (‖a₁‖ * ‖b₁‖) ^ 2 - cdot a₁ b₁ ^ 2 := by linarith
    have hL2 : ccross a₂ b₂ ^ 2 = (‖a₂‖ * ‖b₂‖) ^ 2 - cdot a₂ b₂ ^ 2 := by linarith
    calc
      (ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖)) ^ 2
          = (‖a₂‖ * ‖b₂‖) ^ 2 * ccross a₁ b₁ ^ 2 := by ring
      _ = (‖a₂‖ * ‖b₂‖) ^ 2 * ((‖a₁‖ * ‖b₁‖) ^ 2 - cdot a₁ b₁ ^ 2) := by rw [hL1]
      _ = (‖a₁‖ * ‖b₁‖) ^ 2 * (‖a₂‖ * ‖b₂‖) ^ 2 - (cdot a₁ b₁ * (‖a₂‖ * ‖b₂‖)) ^ 2 := by ring
      _ = (‖a₁‖ * ‖b₁‖) ^ 2 * (‖a₂‖ * ‖b₂‖) ^ 2 - (cdot a₂ b₂ * (‖a₁‖ * ‖b₁‖)) ^ 2 := by rw [h1]
      _ = (‖a₁‖ * ‖b₁‖) ^ 2 * ((‖a₂‖ * ‖b₂‖) ^ 2 - cdot a₂ b₂ ^ 2) := by ring
      _ = (‖a₁‖ * ‖b₁‖) ^ 2 * ccross a₂ b₂ ^ 2 := by rw [← hL2]
      _ = (ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖)) ^ 2 := by ring
  have hsin : ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖) = ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖) := by
    have hprod1 : ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖) < 0 := mul_neg_of_neg_of_pos hc₁ (mul_pos na₂ nb₂)
    have hprod2 : ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖) < 0 := mul_neg_of_neg_of_pos hc₂ (mul_pos na₁ nb₁)
    nlinarith
  have hre : cdot a₁ b₁ * cdot a₂ b₂ + ccross a₁ b₁ * ccross a₂ b₂ = (‖a₁‖ * ‖b₁‖) * (‖a₂‖ * ‖b₂‖) := by
    have h2 : (cdot a₁ b₁ * cdot a₂ b₂ + ccross a₁ b₁ * ccross a₂ b₂) * (‖a₂‖ * ‖b₂‖) =
        (‖a₁‖ * ‖b₁‖) * (‖a₂‖ * ‖b₂‖) * (‖a₂‖ * ‖b₂‖) := by
      have L2 := lagrange_id a₂ b₂
      calc
        (cdot a₁ b₁ * cdot a₂ b₂ + ccross a₁ b₁ * ccross a₂ b₂) * (‖a₂‖ * ‖b₂‖)
            = (cdot a₁ b₁ * (‖a₂‖ * ‖b₂‖)) * cdot a₂ b₂ + (ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖)) * ccross a₂ b₂ := by ring
        _ = (cdot a₂ b₂ * (‖a₁‖ * ‖b₁‖)) * cdot a₂ b₂ + (ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖)) * ccross a₂ b₂ := by rw [h1, hsin]
        _ = (‖a₁‖ * ‖b₁‖) * (cdot a₂ b₂ ^ 2 + ccross a₂ b₂ ^ 2) := by ring
        _ = (‖a₁‖ * ‖b₁‖) * (‖a₂‖ * ‖b₂‖) ^ 2 := by rw [L2]
        _ = (‖a₁‖ * ‖b₁‖) * (‖a₂‖ * ‖b₂‖) * (‖a₂‖ * ‖b₂‖) := by ring
    exact mul_right_cancel₀ (mul_pos na₂ nb₂).ne' h2
  have him : ccross a₁ b₁ * cdot a₂ b₂ - cdot a₁ b₁ * ccross a₂ b₂ = 0 := by
    have h2 : (ccross a₁ b₁ * cdot a₂ b₂ - cdot a₁ b₁ * ccross a₂ b₂) * (‖a₂‖ * ‖b₂‖) = 0 := by
      calc
        (ccross a₁ b₁ * cdot a₂ b₂ - cdot a₁ b₁ * ccross a₂ b₂) * (‖a₂‖ * ‖b₂‖)
            = (ccross a₁ b₁ * (‖a₂‖ * ‖b₂‖)) * cdot a₂ b₂ - (cdot a₁ b₁ * (‖a₂‖ * ‖b₂‖)) * ccross a₂ b₂ := by ring
        _ = (ccross a₂ b₂ * (‖a₁‖ * ‖b₁‖)) * cdot a₂ b₂ - (cdot a₂ b₂ * (‖a₁‖ * ‖b₁‖)) * ccross a₂ b₂ := by rw [h1, hsin]
        _ = 0 := by ring
    exact mul_right_cancel₀ (mul_pos na₂ nb₂).ne' (by simpa using h2)
  have hns₁ : ‖a₁‖ ^ 2 = a₁.re ^ 2 + a₁.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hns₂ : ‖b₂‖ ^ 2 = b₂.re ^ 2 + b₂.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hden : (a₁ * b₂) ≠ 0 := mul_ne_zero ha₁ hb₂
  rw [div_mul_div_comm, div_eq_iff hden]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have key : (b₁.re * a₂.re - b₁.im * a₂.im) * (‖a₁‖ ^ 2 * ‖b₂‖ ^ 2) -
        ((a₁.re * b₂.re - a₁.im * b₂.im) * (‖b₁‖ * ‖a₂‖) * (‖a₁‖ * ‖b₂‖)) = 0 := by
      have id1 : (b₁.re * a₂.re - b₁.im * a₂.im) * (a₁.re ^ 2 + a₁.im ^ 2) * (b₂.re ^ 2 + b₂.im ^ 2) =
          (a₁.re * b₂.re - a₁.im * b₂.im) * (cdot a₁ b₁ * cdot a₂ b₂ + ccross a₁ b₁ * ccross a₂ b₂) -
          (a₁.re * b₂.im + a₁.im * b₂.re) * (ccross a₁ b₁ * cdot a₂ b₂ - cdot a₁ b₁ * ccross a₂ b₂) := by
        simp [cdot, ccross]; ring
      rw [← hns₁, ← hns₂] at id1
      rw [hre, him] at id1
      nlinarith
    have hpos : 0 < ‖a₁‖ ^ 2 * ‖b₂‖ ^ 2 := mul_pos (sq_pos_of_pos na₁) (sq_pos_of_pos nb₂)
    have hmul : ((b₁.re * a₂.re - b₁.im * a₂.im) -
        ((‖b₁‖ * ‖a₂‖) / (‖a₁‖ * ‖b₂‖)) * (a₁.re * b₂.re - a₁.im * b₂.im)) * (‖a₁‖ ^ 2 * ‖b₂‖ ^ 2) = 0 := by
      have : ((‖b₁‖ * ‖a₂‖) / (‖a₁‖ * ‖b₂‖)) * (a₁.re * b₂.re - a₁.im * b₂.im) * (‖a₁‖ ^ 2 * ‖b₂‖ ^ 2) =
          (a₁.re * b₂.re - a₁.im * b₂.im) * (‖b₁‖ * ‖a₂‖) * (‖a₁‖ * ‖b₂‖) := by
        field_simp [na₁.ne', nb₂.ne']
      linarith
    linarith [mul_eq_zero.mp hmul |>.resolve_right hpos.ne']
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have id2 : (b₁.re * a₂.im + b₁.im * a₂.re) * (a₁.re ^ 2 + a₁.im ^ 2) * (b₂.re ^ 2 + b₂.im ^ 2) =
        (a₁.re * b₂.im + a₁.im * b₂.re) * (cdot a₁ b₁ * cdot a₂ b₂ + ccross a₁ b₁ * ccross a₂ b₂) +
        (a₁.re * b₂.re - a₁.im * b₂.im) * (ccross a₁ b₁ * cdot a₂ b₂ - cdot a₁ b₁ * ccross a₂ b₂) := by
      simp [cdot, ccross]; ring
    rw [← hns₁, ← hns₂] at id2
    rw [hre, him] at id2
    have hpos : 0 < ‖a₁‖ ^ 2 * ‖b₂‖ ^ 2 := mul_pos (sq_pos_of_pos na₁) (sq_pos_of_pos nb₂)
    have hmul : ((b₁.re * a₂.im + b₁.im * a₂.re) -
        ((‖b₁‖ * ‖a₂‖) / (‖a₁‖ * ‖b₂‖)) * (a₁.re * b₂.im + a₁.im * b₂.re)) * (‖a₁‖ ^ 2 * ‖b₂‖ ^ 2) = 0 := by
      have : ((‖b₁‖ * ‖a₂‖) / (‖a₁‖ * ‖b₂‖)) * (a₁.re * b₂.im + a₁.im * b₂.re) * (‖a₁‖ ^ 2 * ‖b₂‖ ^ 2) =
          (a₁.re * b₂.im + a₁.im * b₂.re) * (‖b₁‖ * ‖a₂‖) * (‖a₁‖ * ‖b₂‖) := by
        field_simp [na₁.ne', nb₂.ne']
      linarith
    linarith [mul_eq_zero.mp hmul |>.resolve_right hpos.ne']

private lemma geom_lemma (p q r : ℂ)
    (hpq : 0 < ccross p q) (hrp : 0 < ccross r p)
    (hcos : cdot (-p) (q - p) / (‖-p‖ * ‖q - p‖) = cdot (-r) (p - r) / (‖-r‖ * ‖p - r‖)) :
    (0 < ccross q r → ‖p‖ * ‖q - r‖ < ‖p - r‖ * ‖q - p‖) ∧
    (ccross q r < 0 → ‖p - r‖ * ‖q - p‖ < ‖p‖ * ‖q - r‖) := by
  obtain ⟨hp0, hq0, hqp0⟩ := ccross_pos_ne_zero hpq
  obtain ⟨hr0, _, hpr0⟩ := ccross_pos_ne_zero hrp
  have hc1 : ccross (-p) (q - p) < 0 := by
    rw [ccross_neg_left, ccross_sub_right]
    linarith
  have hc2 : ccross (-r) (p - r) < 0 := by
    rw [ccross_neg_left, ccross_sub_right]
    linarith
  have hmul := ratio_mul_eq_pos (neg_ne_zero.mpr hp0) hqp0 (neg_ne_zero.mpr hr0) hpr0 hc1 hc2 hcos
  set k : ℝ := (‖q - p‖ * ‖r‖) / (‖p‖ * ‖p - r‖)
  have hk_pos : 0 < k := div_pos (mul_pos (norm_pos_iff.mpr hqp0) (norm_pos_iff.mpr hr0))
    (mul_pos (norm_pos_iff.mpr hp0) (norm_pos_iff.mpr hpr0))
  have hmul' : ((q - p) * r) / (p * (p - r)) = (k : ℂ) := by
    have heq : ((q - p) / (-p)) * ((-r) / (p - r)) = ((q - p) * r) / (p * (p - r)) := by
      field_simp [hp0, hpr0]
    rw [← heq, hmul]
    simp [k]
  have hqr_eq : q * r = p * r + (k : ℂ) * p * (p - r) := by
    have hden : p * (p - r) ≠ 0 := mul_ne_zero hp0 hpr0
    have h1 := (div_eq_iff hden).mp hmul'
    linear_combination h1
  set ζ : ℂ := p / r
  have hp_eq : p = ζ * r := (div_mul_cancel₀ p hr0).symm
  have hqz : q / r = ζ + (k : ℂ) * ζ * (ζ - 1) := by
    rw [div_eq_iff hr0]
    calc
      q = (q * r) / r := (mul_div_cancel_right₀ q hr0).symm
      _ = (p * r + (k : ℂ) * p * (p - r)) / r := by rw [hqr_eq]
      _ = (ζ * r * r + (k : ℂ) * (ζ * r) * (ζ * r - r)) / r := by rw [hp_eq]
      _ = (ζ + (k : ℂ) * ζ * (ζ - 1)) * r := by field_simp [hr0]
  have hqz1 : q / r - 1 = (ζ - 1) * ((k : ℂ) * ζ + 1) := by
    rw [hqz]; ring
  have n_qr : ‖q - r‖ = ‖r‖ * ‖ζ - 1‖ * ‖(k : ℂ) * ζ + 1‖ := by
    have h : q - r = r * (q / r - 1) := by field_simp [hr0]
    rw [h, hqz1, Complex.norm_mul, Complex.norm_mul, mul_assoc]
  have n_pr : ‖p - r‖ = ‖r‖ * ‖ζ - 1‖ := by
    have h : p - r = r * (ζ - 1) := by rw [hp_eq]; ring
    rw [h, Complex.norm_mul]
  have n_qp : ‖q - p‖ = k * ‖r‖ * ‖ζ‖ * ‖ζ - 1‖ := by
    have hk_def : ‖q - p‖ * ‖r‖ = k * (‖p‖ * ‖p - r‖) := by
      simp only [k]
      field_simp [(norm_pos_iff.mpr hp0).ne', (norm_pos_iff.mpr hpr0).ne']
    have h : ‖p‖ = ‖r‖ * ‖ζ‖ := by rw [hp_eq, Complex.norm_mul]; ring
    rw [n_pr, h] at hk_def
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
    nlinarith
  have n_p : ‖p‖ = ‖r‖ * ‖ζ‖ := by rw [hp_eq, Complex.norm_mul]; ring
  have hc_rp : ccross r p = ‖r‖ ^ 2 * ζ.im := by
    have h : p = r * ζ := by rw [hp_eq, mul_comm]
    conv_lhs => rw [h]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [ccross]
    ring
  have hc_rq : ccross r q = ccross r p * (2 * k * ζ.re + 1 - k) := by
    have h : q = r * (q / r) := (mul_div_cancel₀ q hr0).symm
    conv_lhs => rw [h, hqz]
    rw [hc_rp, Complex.sq_norm, Complex.normSq_apply]
    simp [ccross]
    ring
  have hdiff : (‖p - r‖ * ‖q - p‖) ^ 2 - (‖p‖ * ‖q - r‖) ^ 2 =
      (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 * (-(1 + k) * (2 * k * ζ.re + 1 - k)) := by
    rw [n_pr, n_qp, n_p, n_qr]
    have halg : k ^ 2 * ‖ζ - 1‖ ^ 2 - ‖(k : ℂ) * ζ + 1‖ ^ 2 = -(1 + k) * (2 * k * ζ.re + 1 - k) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp
      ring
    calc
      (‖r‖ * ‖ζ - 1‖ * (k * ‖r‖ * ‖ζ‖ * ‖ζ - 1‖)) ^ 2 - (‖r‖ * ‖ζ‖ * (‖r‖ * ‖ζ - 1‖ * ‖(k : ℂ) * ζ + 1‖)) ^ 2
          = (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 * (k ^ 2 * ‖ζ - 1‖ ^ 2 - ‖(k : ℂ) * ζ + 1‖ ^ 2) := by ring
      _ = (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 * (-(1 + k) * (2 * k * ζ.re + 1 - k)) := by rw [halg]
  have hζ1 : ζ - 1 ≠ 0 := by
    intro h0
    apply hpr0
    rw [hp_eq]
    linear_combination r * h0
  have hC_pos : 0 < (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 := by
    apply sq_pos_of_pos
    exact mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hr0)) (norm_pos_iff.mpr (div_ne_zero hp0 hr0)))
      (norm_pos_iff.mpr hζ1)
  have h1k : 0 < 1 + k := by linarith
  have hnonneg1 : 0 ≤ ‖p‖ * ‖q - r‖ := mul_nonneg (norm_nonneg p) (norm_nonneg (q - r))
  have hnonneg2 : 0 ≤ ‖p - r‖ * ‖q - p‖ := mul_nonneg (norm_nonneg (p - r)) (norm_nonneg (q - p))
  constructor
  · intro hqr
    have hrq : ccross r q < 0 := by rw [ccross_anticomm]; linarith
    have hlin : 2 * k * ζ.re + 1 - k < 0 := by nlinarith
    have hsq : (‖p‖ * ‖q - r‖) ^ 2 < (‖p - r‖ * ‖q - p‖) ^ 2 := by
      have : 0 < (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 * (-(1 + k) * (2 * k * ζ.re + 1 - k)) :=
        mul_pos hC_pos (mul_pos_of_neg_of_neg (by linarith) hlin)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hnonneg2 hsq
  · intro hqr
    have hrq : 0 < ccross r q := by rw [ccross_anticomm]; linarith
    have hlin : 0 < 2 * k * ζ.re + 1 - k := by nlinarith
    have hsq : (‖p - r‖ * ‖q - p‖) ^ 2 < (‖p‖ * ‖q - r‖) ^ 2 := by
      have : (‖r‖ ^ 2 * ‖ζ‖ * ‖ζ - 1‖) ^ 2 * (-(1 + k) * (2 * k * ζ.re + 1 - k)) < 0 :=
        mul_neg_of_pos_of_neg hC_pos (mul_neg_of_neg_of_pos (by linarith) hlin)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hnonneg1 hsq

private lemma cdot_mul_left (c a b : ℂ) : cdot (c * a) (c * b) = ‖c‖ ^ 2 * cdot a b := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [cdot]
  ring

private lemma cdot_div_mul_cancel {c a b : ℂ} (hc : c ≠ 0) :
    cdot (c * a) (c * b) / (‖c * a‖ * ‖c * b‖) = cdot a b / (‖a‖ * ‖b‖) := by
  rw [cdot_mul_left, Complex.norm_mul, Complex.norm_mul]
  have hc0 : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  field_simp [hc0]

private lemma ccross_div_ofReal (a b : ℂ) (r : ℝ) : ccross a (b / (r : ℂ)) = ccross a b / r := by
  simp [ccross, Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

private lemma cdot_div_ofReal (a b : ℂ) (r : ℝ) : cdot a (b / (r : ℂ)) = cdot a b / r := by
  simp [cdot, Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

private lemma core (u v w z : ℂ)
    (huv : 0 < ccross u v) (hvw : 0 < ccross v w)
    (hwz : 0 < ccross w z) (hzu : 0 < ccross z u)
    (hprod : ‖v - u‖ * ‖z - w‖ = ‖w - v‖ * ‖u - z‖)
    (hangle1 : cdot (-u) (v - u) / (‖-u‖ * ‖v - u‖) = cdot (-w) (z - w) / (‖-w‖ * ‖z - w‖))
    (hangle2 : cdot (-v) (w - v) / (‖-v‖ * ‖w - v‖) = cdot (-z) (u - z) / (‖-z‖ * ‖u - z‖)) :
    ∃ r : ℝ, 0 < r ∧ z = (-r : ℝ) • (u * w / v) := by
  obtain ⟨hu0, hv0, _⟩ := ccross_pos_ne_zero huv
  obtain ⟨_, hw0, _⟩ := ccross_pos_ne_zero hvw
  obtain ⟨_, hz0, _⟩ := ccross_pos_ne_zero hwz
  set e : ℂ := u * w / v
  have he0 : e ≠ 0 := div_ne_zero (mul_ne_zero hu0 hw0) hv0
  have hv_sq : (‖v‖ ^ 2 : ℝ) > 0 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  have hvv : v * star v = (‖v‖ ^ 2 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply Complex.ext
    · simp
    · simp; ring
  have he_star : e = (u * w * star v) / ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hvv]
    simp only [e]
    field_simp [hv0]
  have hue : 0 < ccross u e := by
    have h1 : ccross u e = (‖u‖ ^ 2 * ccross v w) / ‖v‖ ^ 2 := by
      rw [he_star, ccross_div_ofReal, Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp [ccross]
      ring
    rw [h1]
    exact div_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hu0)) hvw) hv_sq
  have hew : 0 < ccross e w := by
    have h1 : ccross e w = (‖w‖ ^ 2 * ccross u v) / ‖v‖ ^ 2 := by
      rw [ccross_anticomm, he_star, ccross_div_ofReal, Complex.sq_norm, Complex.normSq_apply,
        Complex.sq_norm, Complex.normSq_apply, ← neg_div]
      have hnum : -ccross w (u * w * star v) = (w.re * w.re + w.im * w.im) * ccross u v := by
        simp [ccross]; ring
      rw [hnum]
    rw [h1]
    exact div_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hw0)) huv) hv_sq
  have heu_norm : ‖e - u‖ = ‖u‖ * ‖w - v‖ / ‖v‖ := by
    have h : e - u = (u / v) * (w - v) := by simp only [e]; field_simp [hv0]
    rw [h, Complex.norm_mul, Complex.norm_div]
    ring
  have hwe_norm : ‖w - e‖ = ‖w‖ * ‖v - u‖ / ‖v‖ := by
    have h : w - e = (w / v) * (v - u) := by simp only [e]; field_simp [hv0]
    rw [h, Complex.norm_mul, Complex.norm_div]
    ring
  have hprod_e : ‖u‖ * ‖w - e‖ * ‖z - w‖ = ‖w‖ * ‖e - u‖ * ‖u - z‖ := by
    rw [hwe_norm, heu_norm]
    have h1 : ‖u‖ * (‖w‖ * ‖v - u‖ / ‖v‖) * ‖z - w‖ = (‖u‖ * ‖w‖ / ‖v‖) * (‖v - u‖ * ‖z - w‖) := by ring
    have h2 : ‖w‖ * (‖u‖ * ‖w - v‖ / ‖v‖) * ‖u - z‖ = (‖u‖ * ‖w‖ / ‖v‖) * (‖w - v‖ * ‖u - z‖) := by ring
    rw [h1, h2, hprod]
  have hcos_u : cdot (-u) (e - u) / (‖-u‖ * ‖e - u‖) = cdot (-z) (u - z) / (‖-z‖ * ‖u - z‖) := by
    have h1 : (-u) = (u / v) * (-v) := by field_simp [hv0]
    have h2 : (e - u) = (u / v) * (w - v) := by simp only [e]; field_simp [hv0]
    rw [h1, h2, cdot_div_mul_cancel (div_ne_zero hu0 hv0), hangle2]
  have hcos_w : cdot (-w) (z - w) / (‖-w‖ * ‖z - w‖) = cdot (-e) (w - e) / (‖-e‖ * ‖w - e‖) := by
    have h1 : (-e) = (w / v) * (-u) := by simp only [e]; field_simp [hv0]
    have h2 : (w - e) = (w / v) * (v - u) := by simp only [e]; field_simp [hv0]
    rw [h1, h2, cdot_div_mul_cancel (div_ne_zero hw0 hv0), hangle1]
  have L1 := geom_lemma u e z hue hzu hcos_u
  have L2 := geom_lemma w z e hwz hew hcos_w
  have hez0 : ccross e z = 0 := by
    rcases lt_trichotomy (ccross e z) 0 with hlt | heq | hgt
    · have hze : 0 < ccross z e := by rw [ccross_anticomm]; linarith
      have i1 := L1.2 hlt
      have i2 := L2.1 hze
      have hne : e - z ≠ 0 := by
        intro h0
        have : e = z := sub_eq_zero.mp h0
        subst this
        simp [ccross] at hlt
        linarith
      have n_ez : 0 < ‖e - z‖ := norm_pos_iff.mpr hne
      have n_ze : ‖z - e‖ = ‖e - z‖ := norm_sub_rev z e
      rw [n_ze] at i2
      have hmul := mul_lt_mul'' i1 i2 (by positivity) (by positivity)
      have h_eq : (‖u - z‖ * ‖e - u‖) * (‖w‖ * ‖e - z‖) = (‖u‖ * ‖e - z‖) * (‖w - e‖ * ‖z - w‖) := by
        calc
          (‖u - z‖ * ‖e - u‖) * (‖w‖ * ‖e - z‖)
              = (‖w‖ * ‖e - u‖ * ‖u - z‖) * ‖e - z‖ := by ring
          _ = (‖u‖ * ‖w - e‖ * ‖z - w‖) * ‖e - z‖ := by rw [hprod_e]
          _ = (‖u‖ * ‖e - z‖) * (‖w - e‖ * ‖z - w‖) := by ring
      linarith
    · exact heq
    · have hze : ccross z e < 0 := by rw [ccross_anticomm]; linarith
      have i1 := L1.1 hgt
      have i2 := L2.2 hze
      have hne : e - z ≠ 0 := by
        intro h0
        have : e = z := sub_eq_zero.mp h0
        subst this
        simp [ccross] at hgt
        linarith
      have n_ez : 0 < ‖e - z‖ := norm_pos_iff.mpr hne
      have n_ze : ‖z - e‖ = ‖e - z‖ := norm_sub_rev z e
      rw [n_ze] at i2
      have hmul := mul_lt_mul'' i1 i2 (by positivity) (by positivity)
      have h_eq : (‖u‖ * ‖e - z‖) * (‖w - e‖ * ‖z - w‖) = (‖u - z‖ * ‖e - u‖) * (‖w‖ * ‖e - z‖) := by
        calc
          (‖u‖ * ‖e - z‖) * (‖w - e‖ * ‖z - w‖)
              = (‖u‖ * ‖w - e‖ * ‖z - w‖) * ‖e - z‖ := by ring
          _ = (‖w‖ * ‖e - u‖ * ‖u - z‖) * ‖e - z‖ := by rw [hprod_e]
          _ = (‖u - z‖ * ‖e - u‖) * (‖w‖ * ‖e - z‖) := by ring
      linarith
  have him_zero : (z / e).im = 0 := by
    have h1 : z = e * (z / e) := (mul_div_cancel₀ z he0).symm
    have h2 : ccross e z = ‖e‖ ^ 2 * (z / e).im := by
      conv_lhs => rw [h1]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [ccross]
      ring
    rw [hez0] at h2
    have he_sq : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he0)
    exact (mul_eq_zero.mp h2.symm).resolve_left he_sq.ne'
  set c : ℝ := (z / e).re
  have hz_eq : z = c • e := by
    have hze : z / e = (c : ℂ) := Complex.ext rfl him_zero
    calc
      z = (z / e) * e := (div_mul_cancel₀ z he0).symm
      _ = (c : ℂ) * e := by rw [hze]
      _ = c • e := by simp [Complex.real_smul]
  have hc_neg : c < 0 := by
    have h1 : ccross w z = (-c) * ccross e w := by
      rw [hz_eq]
      simp [ccross, Complex.real_smul]
      ring
    nlinarith
  exact ⟨-c, by linarith, by rw [neg_neg]; exact hz_eq⟩

private lemma star_ccross (a b : ℂ) : ccross (star a) (star b) = -ccross a b := by
  simp [ccross]; ring

private lemma star_cdot (a b : ℂ) : cdot (star a) (star b) = cdot a b := by
  simp [cdot]

private lemma core_to_cos_zero {u v w z : ℂ}
    (huv : 0 < ccross u v) (hvw : 0 < ccross v w)
    (hwz : 0 < ccross w z) (hzu : 0 < ccross z u)
    (hprod : ‖v - u‖ * ‖z - w‖ = ‖w - v‖ * ‖u - z‖)
    (hangle1 : cdot (-u) (v - u) / (‖-u‖ * ‖v - u‖) = cdot (-w) (z - w) / (‖-w‖ * ‖z - w‖))
    (hangle2 : cdot (-v) (w - v) / (‖-v‖ * ‖w - v‖) = cdot (-z) (u - z) / (‖-z‖ * ‖u - z‖)) :
    cdot v u / (‖v‖ * ‖u‖) + cdot z w / (‖z‖ * ‖w‖) = 0 := by
  obtain ⟨r, hr, hz⟩ := core u v w z huv hvw hwz hzu hprod hangle1 hangle2
  obtain ⟨hu0, hv0, _⟩ := ccross_pos_ne_zero huv
  obtain ⟨_, hw0, _⟩ := ccross_pos_ne_zero hvw
  set e : ℂ := u * w / v
  have he0 : e ≠ 0 := div_ne_zero (mul_ne_zero hu0 hw0) hv0
  have h1 : cdot e w / (‖e‖ * ‖w‖) = cdot v u / (‖v‖ * ‖u‖) := by
    have hev : e * v = u * w := div_mul_cancel₀ (u * w) hv0
    have hnorm_e : ‖e‖ = ‖u‖ * ‖w‖ / ‖v‖ := by simp only [e, Complex.norm_div, Complex.norm_mul]
    have hvv : v * star v = (‖v‖ ^ 2 : ℝ) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      apply Complex.ext
      · simp
      · simp; ring
    have hew : cdot e w * ‖v‖ ^ 2 = cdot v u * ‖w‖ ^ 2 := by
      have he_star : e = (u * w * star v) / ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hvv]; simp only [e]; field_simp [hv0]
      have h_eq : cdot e w = cdot w (u * w * star v) / ‖v‖ ^ 2 := by
        have : cdot e w = cdot w e := by simp [cdot]; ring
        rw [this, he_star, cdot_div_ofReal]
      rw [h_eq]
      have hne : ‖v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hv0)).ne'
      have hnum : cdot w (u * w * star v) = cdot v u * ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [cdot]
        ring
      rw [hnum]
      field_simp [hne]
    rw [hnorm_e]
    have nu : ‖u‖ ≠ 0 := (norm_pos_iff.mpr hu0).ne'
    have nv : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv0).ne'
    have nw : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw0).ne'
    field_simp [nu, nv, nw]
    nlinarith
  have h2 : cdot z w / (‖z‖ * ‖w‖) = -(cdot e w / (‖e‖ * ‖w‖)) := by
    rw [hz]
    have hnorm_z : ‖(-r : ℝ) • e‖ = r * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
    have hdot_z : cdot ((-r : ℝ) • e) w = (-r) * cdot e w := by
      simp [cdot, Complex.real_smul]; ring
    rw [hnorm_z, hdot_z]
    have hr0 : r ≠ 0 := hr.ne'
    have ne0 : ‖e‖ ≠ 0 := (norm_pos_iff.mpr he0).ne'
    have nw0 : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw0).ne'
    field_simp [hr0, ne0, nw0]
  linarith

public theorem imo_2018_p6 : statement := by
  intro A B C D X _hconv hprod hins h1 h2
  set u0 : ℂ := toC (A - X)
  set v0 : ℂ := toC (B - X)
  set w0 : ℂ := toC (C - X)
  set z0 : ℂ := toC (D - X)
  have hprod0 : ‖v0 - u0‖ * ‖z0 - w0‖ = ‖w0 - v0‖ * ‖u0 - z0‖ := by
    have d1 : dist A B = ‖v0 - u0‖ := by
      rw [dist_comm, dist_eq_norm_toC]
      simp [u0, v0, toC_sub]
    have d2 : dist C D = ‖z0 - w0‖ := by
      rw [dist_comm, dist_eq_norm_toC]
      simp [w0, z0, toC_sub]
    have d3 : dist B C = ‖w0 - v0‖ := by
      rw [dist_comm, dist_eq_norm_toC]
      simp [v0, w0, toC_sub]
    have d4 : dist D A = ‖u0 - z0‖ := by
      rw [dist_comm, dist_eq_norm_toC]
      simp [z0, u0, toC_sub]
    rw [← d1, ← d2, ← d3, ← d4]
    exact hprod
  have ha1 : cdot (-u0) (v0 - u0) / (‖-u0‖ * ‖v0 - u0‖) = cdot (-w0) (z0 - w0) / (‖-w0‖ * ‖z0 - w0‖) := by
    have hc := congrArg Real.cos h1
    simp only [angleAt] at hc
    rw [cos_angle_eq_cdot, cos_angle_eq_cdot] at hc
    have e1 : toC (X - A) = -u0 := by simp [u0, toC_sub]
    have e2 : toC (B - A) = v0 - u0 := by simp [u0, v0, toC_sub]
    have e3 : toC (X - C) = -w0 := by simp [w0, toC_sub]
    have e4 : toC (D - C) = z0 - w0 := by simp [w0, z0, toC_sub]
    rwa [e1, e2, e3, e4] at hc
  have ha2 : cdot (-v0) (w0 - v0) / (‖-v0‖ * ‖w0 - v0‖) = cdot (-z0) (u0 - z0) / (‖-z0‖ * ‖u0 - z0‖) := by
    have hc := congrArg Real.cos h2
    simp only [angleAt] at hc
    rw [cos_angle_eq_cdot, cos_angle_eq_cdot] at hc
    have e1 : toC (X - B) = -v0 := by simp [v0, toC_sub]
    have e2 : toC (C - B) = w0 - v0 := by simp [v0, w0, toC_sub]
    have e3 : toC (X - D) = -z0 := by simp [z0, toC_sub]
    have e4 : toC (A - D) = u0 - z0 := by simp [z0, u0, toC_sub]
    rwa [e1, e2, e3, e4] at hc
  have hcos_sum : Real.cos (angleAt B X A) + Real.cos (angleAt D X C) = 0 := by
    simp only [angleAt]
    rw [cos_angle_eq_cdot, cos_angle_eq_cdot]
    change cdot v0 u0 / (‖v0‖ * ‖u0‖) + cdot z0 w0 / (‖z0‖ * ‖w0‖) = 0
    have c1 : cross (B - A) (X - A) = ccross u0 v0 := by
      rw [cross_eq_ccross, toC_sub, toC_sub]
      have hA : toC B - toC A = v0 - u0 := by simp [u0, v0, toC_sub]
      have hX : toC X - toC A = -u0 := by simp [u0, toC_sub]
      rw [hA, hX]
      simp [ccross]; ring
    have c2 : cross (C - B) (X - B) = ccross v0 w0 := by
      rw [cross_eq_ccross, toC_sub, toC_sub]
      have hB : toC C - toC B = w0 - v0 := by simp [v0, w0, toC_sub]
      have hX : toC X - toC B = -v0 := by simp [v0, toC_sub]
      rw [hB, hX]
      simp [ccross]; ring
    have c3 : cross (D - C) (X - C) = ccross w0 z0 := by
      rw [cross_eq_ccross, toC_sub, toC_sub]
      have hC : toC D - toC C = z0 - w0 := by simp [w0, z0, toC_sub]
      have hX : toC X - toC C = -w0 := by simp [w0, toC_sub]
      rw [hC, hX]
      simp [ccross]; ring
    have c4 : cross (A - D) (X - D) = ccross z0 u0 := by
      rw [cross_eq_ccross, toC_sub, toC_sub]
      have hD : toC A - toC D = u0 - z0 := by simp [z0, u0, toC_sub]
      have hX : toC X - toC D = -z0 := by simp [z0, toC_sub]
      rw [hD, hX]
      simp [ccross]; ring
    rcases hins with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩
    · rw [c1] at hA; rw [c2] at hB; rw [c3] at hC; rw [c4] at hD
      exact core_to_cos_zero hA hB hC hD hprod0 ha1 ha2
    · rw [c1] at hA; rw [c2] at hB; rw [c3] at hC; rw [c4] at hD
      have hA' : 0 < ccross (star u0) (star v0) := by rw [star_ccross]; linarith
      have hB' : 0 < ccross (star v0) (star w0) := by rw [star_ccross]; linarith
      have hC' : 0 < ccross (star w0) (star z0) := by rw [star_ccross]; linarith
      have hD' : 0 < ccross (star z0) (star u0) := by rw [star_ccross]; linarith
      have hprod' : ‖star v0 - star u0‖ * ‖star z0 - star w0‖ = ‖star w0 - star v0‖ * ‖star u0 - star z0‖ := by
        simpa only [← star_sub, norm_star] using hprod0
      have ha1' : cdot (-star u0) (star v0 - star u0) / (‖-star u0‖ * ‖star v0 - star u0‖) =
          cdot (-star w0) (star z0 - star w0) / (‖-star w0‖ * ‖star z0 - star w0‖) := by
        simpa only [← star_neg, ← star_sub, star_cdot, norm_star] using ha1
      have ha2' : cdot (-star v0) (star w0 - star v0) / (‖-star v0‖ * ‖star w0 - star v0‖) =
          cdot (-star z0) (star u0 - star z0) / (‖-star z0‖ * ‖star u0 - star z0‖) := by
        simpa only [← star_neg, ← star_sub, star_cdot, norm_star] using ha2
      have res := core_to_cos_zero hA' hB' hC' hD' hprod' ha1' ha2'
      simpa only [star_cdot, norm_star] using res
  have hcos_eq : Real.cos (angleAt B X A) = Real.cos (Real.pi - angleAt D X C) := by
    rw [Real.cos_pi_sub]
    linarith
  have h1_mem : angleAt B X A ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have h2_mem : Real.pi - angleAt D X C ∈ Set.Icc 0 Real.pi := by
    simp only [angleAt]
    refine ⟨?_, ?_⟩
    · linarith [InnerProductGeometry.angle_le_pi (D - X) (C - X)]
    · linarith [InnerProductGeometry.angle_nonneg (D - X) (C - X)]
  have heq := Real.injOn_cos h1_mem h2_mem hcos_eq
  linarith

end Imo2018P6
