/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2006/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2006P1` -> `Imo2006P1`; `public theorem main`
-> `public theorem imo_2006_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Imo2006P1

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from `X` to the line through `P` and `Q`, expressed using the
planar cross product. For `P ≠ Q` this is the usual line distance. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- Strict membership in the triangle with vertices `A`, `B`, `C`, expressed by
positive barycentric coordinates summing to `1`. -/
@[expose] public def strictlyInside (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `I` is the incentre of the non-degenerate triangle `ABC`: it lies strictly
inside the triangle and is equidistant from its three sidelines. The common
distance is the inradius. -/
@[expose] public noncomputable def isIncenter (I A B C : Plane) : Prop :=
  noncollinear A B C ∧
    strictlyInside I A B C ∧
    0 < lineDist A B I ∧
    lineDist A B I = lineDist A C I ∧
    lineDist A C I = lineDist B C I

/-- The non-oriented angle `∠AVB`, in radians, with the vertex `V` as the first
argument. Thus `angleAt B P A` is `∠PBA`, `angleAt C P A` is `∠PCA`,
`angleAt B P C` is `∠PBC`, and `angleAt C P B` is `∠PCB`. -/
@[expose] public noncomputable def angleAt (V A B : Plane) : ℝ :=
  InnerProductGeometry.angle (A - V) (B - V)

/-- Complete statement of IMO 2006 Problem 1, in the coordinate model of the
Euclidean plane.

`ABC` is a triangle, `I` is its incentre, and `P` is strictly inside `ABC`.
The angle condition is
`∠PBA + ∠PCA = ∠PBC + ∠PCB` (encoded with `angleAt` using the vertex-first
convention documented above). The conclusion is the conjunction
`AP ≥ AI` and `AP = AI ↔ P = I`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C I P : Plane,
    noncollinear A B C →
    isIncenter I A B C →
    strictlyInside P A B C →
    angleAt B P A + angleAt C P A = angleAt B P C + angleAt C P B →
    dist A P ≥ dist A I ∧ (dist A P = dist A I ↔ P = I)

section ProofHelpers

private lemma plane_inner_eq (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma plane_norm_sq_eq (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [plane_inner_eq] at h
  linarith [sq (u 0), sq (u 1)]

private lemma inner_sq_add_cross_sq (u v : Plane) :
    inner ℝ u v ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [plane_inner_eq, plane_norm_sq_eq, plane_norm_sq_eq]
  simp only [cross]
  ring

private lemma inner_mul_sub_cross_mul (u v w : Plane) :
    inner ℝ u w * inner ℝ w v - cross u w * cross w v = ‖w‖ ^ 2 * inner ℝ u v := by
  rw [plane_inner_eq, plane_inner_eq, plane_inner_eq, plane_norm_sq_eq]
  simp only [cross]
  ring

private lemma inner_mul_cross_add_cross_mul_inner (u v w : Plane) :
    inner ℝ u w * cross w v + cross u w * inner ℝ w v = ‖w‖ ^ 2 * cross u v := by
  rw [plane_inner_eq, plane_inner_eq, plane_norm_sq_eq]
  simp only [cross]
  ring

private lemma norm_pos_of_cross_ne_left {u v : Plane} (h : cross u v ≠ 0) : 0 < ‖u‖ := by
  by_contra h0
  have hu : ‖u‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg u)
  rw [norm_eq_zero] at hu
  apply h
  simp [cross, hu]

private lemma norm_pos_of_cross_ne_right {u v : Plane} (h : cross u v ≠ 0) : 0 < ‖v‖ := by
  by_contra h0
  have hv : ‖v‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg v)
  rw [norm_eq_zero] at hv
  apply h
  simp [cross, hv]

private lemma sin_angle_eq {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (InnerProductGeometry.angle u v) = |cross u v| / (‖u‖ * ‖v‖) := by
  have h0 : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      (|cross u v| / (‖u‖ * ‖v‖)) ^ 2 := by
    rw [Real.sin_sq, InnerProductGeometry.cos_angle]
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hid := inner_sq_add_cross_sq u v
    rw [div_pow, div_pow, sq_abs]
    field_simp [hnu, hnv]
    linarith
  have h1 : 0 ≤ |cross u v| / (‖u‖ * ‖v‖) :=
    div_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith [sq_nonneg (Real.sin (InnerProductGeometry.angle u v) - |cross u v| / (‖u‖ * ‖v‖))]

private lemma angle_pos_lt_pi_of_cross_ne {u v : Plane} (h : cross u v ≠ 0) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < Real.pi := by
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_left h).ne'
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right h).ne'
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    rw [sin_angle_eq hu hv]
    exact div_pos (abs_pos.mpr h) (mul_pos (norm_pos_of_cross_ne_left h) (norm_pos_of_cross_ne_right h))
  refine ⟨?_, ?_⟩
  · by_contra hle
    have heq : InnerProductGeometry.angle u v = 0 :=
      le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg u v)
    rw [heq, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · by_contra hge
    have heq : InnerProductGeometry.angle u v = Real.pi :=
      le_antisymm (InnerProductGeometry.angle_le_pi u v) (not_lt.mp hge)
    rw [heq, Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin

private lemma angle_eq_of_cos_eq_of_sin_pos {θ₁ θ₂ θ : ℝ}
    (h1_pos : 0 < θ₁) (h1_pi : θ₁ < Real.pi)
    (h2_pos : 0 < θ₂) (h2_pi : θ₂ < Real.pi)
    (h_nonneg : 0 ≤ θ) (h_pi : θ ≤ Real.pi)
    (hsin : 0 < Real.sin (θ₁ + θ₂))
    (hcos : Real.cos (θ₁ + θ₂) = Real.cos θ) :
    θ₁ + θ₂ = θ := by
  have hsum_pos : 0 < θ₁ + θ₂ := add_pos h1_pos h2_pos
  have hsum_lt_pi : θ₁ + θ₂ < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ θ₁ + θ₂ := not_lt.mp hge
    have hle_2pi : θ₁ + θ₂ ≤ 2 * Real.pi := by linarith
    have hsin_le : Real.sin (θ₁ + θ₂) ≤ 0 := by
      have h1 : 0 ≤ Real.sin (θ₁ + θ₂ - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h2 : Real.sin (θ₁ + θ₂ - Real.pi) = - Real.sin (θ₁ + θ₂) :=
        Real.sin_sub_pi (θ₁ + θ₂)
      linarith
    linarith
  exact Real.strictAntiOn_cos.injOn ⟨hsum_pos.le, hsum_lt_pi.le⟩ ⟨h_nonneg, h_pi⟩ hcos

private lemma cross_smul_left (a : ℝ) (u v : Plane) : cross (a • u) v = a * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (a : ℝ) (u v : Plane) : cross u (a • v) = a * cross u v := by
  simp [cross]; ring

private lemma cross_add_left (u₁ u₂ v : Plane) : cross (u₁ + u₂) v = cross u₁ v + cross u₂ v := by
  simp [cross]; ring

private lemma cross_add_right (u v₁ v₂ : Plane) : cross u (v₁ + v₂) = cross u v₁ + cross u v₂ := by
  simp [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private lemma angle_add_of_pos_comb {u v : Plane} (h : cross u v ≠ 0)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    InnerProductGeometry.angle u (α • u + γ • v) +
      InnerProductGeometry.angle (α • u + γ • v) v =
      InnerProductGeometry.angle u v := by
  set w := α • u + γ • v
  have hcw1 : cross u w = γ * cross u v := by
    simp only [w, cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add]
  have hcw2 : cross w v = α * cross u v := by
    simp only [w, cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero]
  have h1 : cross u w ≠ 0 := by rw [hcw1]; exact mul_ne_zero hγ.ne' h
  have h2 : cross w v ≠ 0 := by rw [hcw2]; exact mul_ne_zero hα.ne' h
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_left h).ne'
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right h).ne'
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right h1).ne'
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u w + InnerProductGeometry.angle w v) := by
    have h_eq : Real.sin (InnerProductGeometry.angle u w + InnerProductGeometry.angle w v) =
        |cross u v| * ‖w‖ ^ 2 / (‖u‖ * ‖w‖ ^ 2 * ‖v‖) := by
      rw [Real.sin_add, sin_angle_eq hu0 hw0, InnerProductGeometry.cos_angle,
        sin_angle_eq hw0 hv0, InnerProductGeometry.cos_angle, hcw1, hcw2,
        abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hα]
      have hid : γ * inner ℝ w v + α * inner ℝ u w = ‖w‖ ^ 2 := by
        simp only [w, plane_inner_eq, plane_norm_sq_eq, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      field_simp [hnu, hnv, hnw]
      linear_combination hid
    rw [h_eq]
    positivity
  have hcos : Real.cos (InnerProductGeometry.angle u w + InnerProductGeometry.angle w v) =
      Real.cos (InnerProductGeometry.angle u v) := by
    rw [Real.cos_add, InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      InnerProductGeometry.cos_angle, sin_angle_eq hu0 hw0, sin_angle_eq hw0 hv0,
      hcw1, hcw2, abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hα]
    have hid := inner_mul_sub_cross_mul u v w
    rw [hcw1, hcw2] at hid
    have habs : γ * |cross u v| * (α * |cross u v|) = γ * cross u v * (α * cross u v) := by
      calc
        γ * |cross u v| * (α * |cross u v|) = γ * α * |cross u v| ^ 2 := by ring
        _ = γ * α * cross u v ^ 2 := by rw [sq_abs]
        _ = γ * cross u v * (α * cross u v) := by ring
    field_simp [hnu, hnv, hnw]
    linarith
  exact angle_eq_of_cos_eq_of_sin_pos
    (angle_pos_lt_pi_of_cross_ne h1).1 (angle_pos_lt_pi_of_cross_ne h1).2
    (angle_pos_lt_pi_of_cross_ne h2).1 (angle_pos_lt_pi_of_cross_ne h2).2
    (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)
    hsin hcos

private lemma triangle_angle_sum {u v : Plane} (h : cross u v ≠ 0) :
    InnerProductGeometry.angle u v + InnerProductGeometry.angle (-u) (-(u - v)) +
      InnerProductGeometry.angle (-v) (u - v) = Real.pi := by
  set w := u - v
  have hcuw : cross u w = -cross u v := by
    simp only [w, cross, PiLp.sub_apply]
    ring
  have hc_vw : cross (-v) w = cross u v := by
    simp only [w, cross, PiLp.neg_apply, PiLp.sub_apply]
    ring
  have h1 : cross u w ≠ 0 := by rw [hcuw]; exact neg_ne_zero.mpr h
  have h2 : cross (-v) w ≠ 0 := by rw [hc_vw]; exact h
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_left h).ne'
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right h).ne'
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right h1).ne'
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
  rw [InnerProductGeometry.angle_neg_neg]
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v + InnerProductGeometry.angle u w) := by
    have h_eq : Real.sin (InnerProductGeometry.angle u v + InnerProductGeometry.angle u w) =
        |cross u v| * ‖u‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ * ‖w‖) := by
      rw [Real.sin_add, sin_angle_eq hu0 hv0, InnerProductGeometry.cos_angle,
        sin_angle_eq hu0 hw0, InnerProductGeometry.cos_angle, hcuw, abs_neg]
      have hid : inner ℝ u v + inner ℝ u w = ‖u‖ ^ 2 := by
        simp only [w, plane_inner_eq, plane_norm_sq_eq, PiLp.sub_apply]
        ring
      field_simp [hnu, hnv, hnw]
      linear_combination hid
    rw [h_eq]
    positivity
  have hcos : Real.cos (InnerProductGeometry.angle u v + InnerProductGeometry.angle u w) =
      Real.cos (Real.pi - InnerProductGeometry.angle (-v) w) := by
    rw [Real.cos_pi_sub, Real.cos_add, InnerProductGeometry.cos_angle,
      InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      sin_angle_eq hu0 hv0, sin_angle_eq hu0 hw0, hcuw, abs_neg]
    have hnv' : ‖-v‖ = ‖v‖ := norm_neg v
    rw [hnv']
    have hid : inner ℝ u v * inner ℝ u w - |cross u v| ^ 2 = - (‖u‖ ^ 2 * inner ℝ (-v) w) := by
      rw [sq_abs]
      simp only [w, plane_inner_eq, plane_norm_sq_eq, cross, PiLp.neg_apply, PiLp.sub_apply]
      ring
    field_simp [hnu, hnv, hnw]
    linarith
  have h3 := angle_pos_lt_pi_of_cross_ne h2
  have hsum := angle_eq_of_cos_eq_of_sin_pos
    (angle_pos_lt_pi_of_cross_ne h).1 (angle_pos_lt_pi_of_cross_ne h).2
    (angle_pos_lt_pi_of_cross_ne h1).1 (angle_pos_lt_pi_of_cross_ne h1).2
    (by linarith [h3.2]) (by linarith [h3.1]) hsin hcos
  linarith

private lemma cross_eq_zero_of_norm_add_eq {u v : Plane} (h : ‖u‖ + ‖v‖ = ‖u + v‖) :
    cross u v = 0 := by
  have hsq : (‖u‖ + ‖v‖) ^ 2 = ‖u + v‖ ^ 2 := by rw [h]
  rw [norm_add_sq_real] at hsq
  have hin : inner ℝ u v = ‖u‖ * ‖v‖ := by linarith
  have hcr := inner_sq_add_cross_sq u v
  rw [hin] at hcr
  have h0 : cross u v ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp h0

private lemma smul_eq_smul_of_norm_add_eq {u v : Plane} (h : ‖u‖ + ‖v‖ = ‖u + v‖) :
    ‖v‖ • u = ‖u‖ • v := by
  have hsq : (‖u‖ + ‖v‖) ^ 2 = ‖u + v‖ ^ 2 := by rw [h]
  rw [norm_add_sq_real] at hsq
  have hin : inner ℝ u v = ‖u‖ * ‖v‖ := by linarith
  have hnorm : ‖‖v‖ • u - ‖u‖ • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg v),
      Real.norm_of_nonneg (norm_nonneg u), inner_smul_left, inner_smul_right]
    simp only [starRingEnd_apply, star_trivial, hin]
    ring
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

private lemma incenter_coords {A C I : Plane} (hc : cross A C ≠ 0)
    (hI : isIncenter I A 0 C) :
    let a := ‖C‖
    let b := ‖A - C‖
    let c := ‖A‖
    I = (a / (a + b + c)) • A + (c / (a + b + c)) • C := by
  intro a b c
  rcases hI with ⟨_, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, _, h12, h23⟩
  simp only [smul_zero, add_zero] at h12 h23 ⊢
  have ha : 0 < a := norm_pos_of_cross_ne_right hc
  have hc_pos : 0 < c := norm_pos_of_cross_ne_left hc
  have hb : 0 < b := by
    have hca : cross (C - A) (-A) ≠ 0 := by
      have : cross (C - A) (-A) = cross A C := by simp [cross]; ring
      rw [this]; exact hc
    have : 0 < ‖C - A‖ := norm_pos_of_cross_ne_left hca
    rwa [norm_sub_rev] at this
  have hcr_pos : 0 < |cross A C| := abs_pos.mpr hc
  have hdAB : lineDist A 0 (α • A + γ • C) = γ * |cross A C| / c := by
    simp only [lineDist, dist_eq_norm, sub_zero, zero_sub]
    have hcr : cross (-A) (α • A + γ • C - A) = -γ * cross A C := by
      simp [cross]; ring
    rw [hcr, abs_mul, abs_neg, abs_of_pos hγ]
  have hdAC : lineDist A C (α • A + γ • C) = β * |cross A C| / b := by
    simp only [lineDist, dist_eq_norm]
    have hβ' : α - 1 = -(β + γ) := by linarith
    have hcr : cross (C - A) (α • A + γ • C - A) = β * cross A C := by
      have h1 : α • A + γ • C - A = (α - 1) • A + γ • C := by
        ext i; simp; ring
      rw [h1, hβ']
      simp [cross]; ring
    rw [hcr, abs_mul, abs_of_pos hβ]
  have hdBC : lineDist 0 C (α • A + γ • C) = α * |cross A C| / a := by
    simp only [lineDist, dist_eq_norm, sub_zero, zero_sub]
    have hcr : cross C (α • A + γ • C) = -α * cross A C := by
      simp [cross]; ring
    rw [hcr, abs_mul, abs_neg, abs_of_pos hα, norm_neg]
  rw [hdAB, hdAC] at h12
  rw [hdAC, hdBC] at h23
  have hγb : γ / c = β / b := by
    have : (γ / c) * |cross A C| = (β / b) * |cross A C| := by linear_combination h12
    exact mul_right_cancel₀ hcr_pos.ne' this
  have hβα : β / b = α / a := by
    have : (β / b) * |cross A C| = (α / a) * |cross A C| := by linear_combination h23
    exact mul_right_cancel₀ hcr_pos.ne' this
  have hβ_eq : β = (α / a) * b := by
    field_simp [hb.ne'] at hβα ⊢; linarith
  have hγ_eq : γ = (α / a) * c := by
    have hγα : γ / c = α / a := hγb.trans hβα
    field_simp [hc_pos.ne'] at hγα ⊢; linarith
  have habc : 0 < a + b + c := by linarith
  have hα_eq : α = a / (a + b + c) := by
    have : α + (α / a) * b + (α / a) * c = 1 := by linarith
    field_simp [ha.ne', habc.ne'] at this ⊢
    linarith
  have hγ_eq' : γ = c / (a + b + c) := by
    rw [hγ_eq, hα_eq]
    field_simp [ha.ne', habc.ne']
  rw [hα_eq, hγ_eq']

private lemma main_of_B_eq_zero {A C I P : Plane}
    (hABC : noncollinear A 0 C)
    (hI : isIncenter I A 0 C)
    (hP : strictlyInside P A 0 C)
    (hAng : angleAt 0 P A + angleAt C P A = angleAt 0 P C + angleAt C P 0) :
    dist A P ≥ dist A I ∧ (dist A P = dist A I ↔ P = I) := by
  have hc : cross A C ≠ 0 := by
    have h1 : cross (0 - A) (C - A) = -cross A C := by simp [cross]; ring
    intro h0
    apply hABC
    simp only [h1, h0, neg_zero]
  set a := ‖C‖
  set b := ‖A - C‖
  set c := ‖A‖
  have ha : 0 < a := norm_pos_of_cross_ne_right hc
  have hc_pos : 0 < c := norm_pos_of_cross_ne_left hc
  have hb : 0 < b := by
    have hca : cross (C - A) (-A) ≠ 0 := by
      have : cross (C - A) (-A) = cross A C := by simp [cross]; ring
      rw [this]; exact hc
    have : 0 < ‖C - A‖ := norm_pos_of_cross_ne_left hca
    rwa [norm_sub_rev] at this
  have habc : 0 < a + b + c := by linarith
  have hba : 0 < b + c - a := by
    have hle : a ≤ b + c := by
      have := norm_add_le (C - A) A
      simp only [sub_add_cancel] at this
      rwa [norm_sub_rev] at this
    by_contra h0
    have heq : ‖C - A‖ + ‖A‖ = ‖(C - A) + A‖ := by
      rw [sub_add_cancel, norm_sub_rev]; linarith
    have hcr0 := cross_eq_zero_of_norm_add_eq heq
    have : cross (C - A) A = -cross A C := by simp [cross]; ring
    rw [this, neg_eq_zero] at hcr0
    exact hc hcr0
  have hI_eq : I = (a / (a + b + c)) • A + (c / (a + b + c)) • C :=
    incenter_coords hc hI
  rcases hP with ⟨αP, βP, γP, hαP, hβP, hγP, hsumP, rfl⟩
  simp only [smul_zero, add_zero] at hAng ⊢
  set P := αP • A + γP • C
  have hcrAC_neg : cross (A - C) (0 - C) ≠ 0 := by
    have : cross (A - C) (0 - C) = -cross A C := by simp [cross]; ring
    rw [this]; exact neg_ne_zero.mpr hc
  -- Angle bisector at B = 0 and C
  have hI_angle_B : angleAt 0 I A = angleAt 0 I C := by
    simp only [angleAt, sub_zero]
    have hcrIA : cross I A ≠ 0 := by
      rw [hI_eq, cross_add_left, cross_smul_left, cross_smul_left, cross_self]
      simp only [mul_zero, zero_add]
      have : cross C A = -cross A C := by simp [cross]; ring
      rw [this]
      exact mul_ne_zero (div_pos hc_pos habc).ne' (neg_ne_zero.mpr hc)
    have hI0 : I ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_left hcrIA).ne'
    have hcos : Real.cos (InnerProductGeometry.angle I A) =
        Real.cos (InnerProductGeometry.angle I C) := by
      rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, hI_eq]
      have h1 : inner ℝ ((a / (a + b + c)) • A + (c / (a + b + c)) • C) A =
          (a * c ^ 2 + c * inner ℝ A C) / (a + b + c) := by
        simp only [plane_inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        have hcc : c ^ 2 = A 0 ^ 2 + A 1 ^ 2 := plane_norm_sq_eq A
        rw [hcc]; ring
      have h2 : inner ℝ ((a / (a + b + c)) • A + (c / (a + b + c)) • C) C =
          (a * inner ℝ A C + c * a ^ 2) / (a + b + c) := by
        simp only [plane_inner_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
        have haa : a ^ 2 = C 0 ^ 2 + C 1 ^ 2 := plane_norm_sq_eq C
        rw [haa]; ring
      rw [h1, h2]
      have hnI : ‖(a / (a + b + c)) • A + (c / (a + b + c)) • C‖ ≠ 0 := by
        rw [← hI_eq]; exact norm_ne_zero_iff.mpr hI0
      change _ / (_ * c) = _ / (_ * a)
      field_simp [hnI, ha.ne', hc_pos.ne', habc.ne']
      ring
    exact Real.strictAntiOn_cos.injOn
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      hcos
  have hI_angle_C : angleAt C I A = angleAt C I 0 := by
    simp only [angleAt]
    have hIC_eq : I - C = (a / (a + b + c)) • (A - C) + (b / (a + b + c)) • (0 - C) := by
      rw [hI_eq]
      ext i; simp; field_simp [habc.ne']; ring
    have hcr1 : cross (I - C) (A - C) ≠ 0 := by
      rw [hIC_eq, cross_add_left, cross_smul_left, cross_smul_left, cross_self]
      simp only [mul_zero, zero_add]
      have : cross (0 - C) (A - C) = cross A C := by simp [cross]; ring
      rw [this]
      exact mul_ne_zero (div_pos hb habc).ne' hc
    have hIC0 : I - C ≠ 0 := norm_ne_zero_iff.mp (norm_pos_of_cross_ne_left hcr1).ne'
    have hcos : Real.cos (InnerProductGeometry.angle (I - C) (A - C)) =
        Real.cos (InnerProductGeometry.angle (I - C) (0 - C)) := by
      rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, hIC_eq]
      have h1 : inner ℝ ((a / (a + b + c)) • (A - C) + (b / (a + b + c)) • (0 - C)) (A - C) =
          (a * b ^ 2 + b * inner ℝ (A - C) (-C)) / (a + b + c) := by
        simp only [plane_inner_eq, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul] at *
        have hbb : b ^ 2 = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := plane_norm_sq_eq (A - C)
        rw [hbb]; ring
      have h2 : inner ℝ ((a / (a + b + c)) • (A - C) + (b / (a + b + c)) • (0 - C)) (0 - C) =
          (a * inner ℝ (A - C) (-C) + b * a ^ 2) / (a + b + c) := by
        simp only [plane_inner_eq, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, PiLp.zero_apply, PiLp.neg_apply, smul_eq_mul] at *
        have haa : a ^ 2 = C 0 ^ 2 + C 1 ^ 2 := plane_norm_sq_eq C
        rw [haa]; ring
      rw [h1, h2]
      have hnIC : ‖(a / (a + b + c)) • (A - C) + (b / (a + b + c)) • (0 - C)‖ ≠ 0 := by
        rw [← hIC_eq]; exact norm_ne_zero_iff.mpr hIC0
      have hACn : ‖A - C‖ = b := rfl
      have h0Cn : ‖(0 : Plane) - C‖ = a := by rw [zero_sub, norm_neg]
      rw [hACn, h0Cn]
      field_simp [hnIC, ha.ne', hb.ne', habc.ne']
      ring
    exact Real.strictAntiOn_cos.injOn
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      hcos
  -- Angle sums at B = 0 and C
  have hP_sum_B : angleAt 0 P A + angleAt 0 P C = angleAt 0 A C := by
    simp only [angleAt, sub_zero, P]
    rw [InnerProductGeometry.angle_comm (αP • A + γP • C) A]
    exact angle_add_of_pos_comb hc hαP hγP
  have hI_sum_B : angleAt 0 I A + angleAt 0 I C = angleAt 0 A C := by
    simp only [angleAt, sub_zero]
    rw [hI_eq, InnerProductGeometry.angle_comm _ A]
    exact angle_add_of_pos_comb hc (div_pos ha habc) (div_pos hc_pos habc)
  have hPC_eq : P - C = αP • (A - C) + βP • (0 - C) := by
    ext i; simp only [P, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul]
    linear_combination (C i) * hsumP
  have hIC_eq : I - C = (a / (a + b + c)) • (A - C) + (b / (a + b + c)) • (0 - C) := by
    rw [hI_eq]; ext i; simp; field_simp [habc.ne']; ring
  have hP_sum_C : angleAt C P A + angleAt C P 0 = angleAt C A 0 := by
    simp only [angleAt]
    rw [hPC_eq, InnerProductGeometry.angle_comm (αP • (A - C) + βP • (0 - C)) (A - C)]
    exact angle_add_of_pos_comb hcrAC_neg hαP hβP
  have hI_sum_C : angleAt C I A + angleAt C I 0 = angleAt C A 0 := by
    simp only [angleAt]
    rw [hIC_eq, InnerProductGeometry.angle_comm _ (A - C)]
    exact angle_add_of_pos_comb hcrAC_neg (div_pos ha habc) (div_pos hb habc)
  have hsum_eq : angleAt 0 P C + angleAt C P 0 = angleAt 0 I C + angleAt C I 0 := by
    linarith
  have hcrCP : cross C P ≠ 0 := by
    simp only [P, cross_add_right, cross_smul_right, cross_self, mul_zero, add_zero]
    have : cross C A = -cross A C := by simp [cross]; ring
    rw [this]; exact mul_ne_zero hαP.ne' (neg_ne_zero.mpr hc)
  have hcrCI : cross C I ≠ 0 := by
    rw [hI_eq, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero]
    have : cross C A = -cross A C := by simp [cross]; ring
    rw [this]; exact mul_ne_zero (div_pos ha habc).ne' (neg_ne_zero.mpr hc)
  have htri_P : angleAt 0 P C + angleAt C P 0 + angleAt P 0 C = Real.pi := by
    simpa [angleAt, InnerProductGeometry.angle_comm] using triangle_angle_sum hcrCP
  have htri_I : angleAt 0 I C + angleAt C I 0 + angleAt I 0 C = Real.pi := by
    simpa [angleAt, InnerProductGeometry.angle_comm] using triangle_angle_sum hcrCI
  have hBPC_eq : angleAt P 0 C = angleAt I 0 C := by linarith
  -- Concyclicity via affine-linear circle identity
  have hP0 : (0 - P) ≠ 0 := by
    rw [zero_sub, neg_ne_zero]
    exact norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right hcrCP).ne'
  have hPC0 : (C - P) ≠ 0 := by
    have : cross (-P) (C - P) ≠ 0 := by
      have h1 : cross (-P) (C - P) = cross C P := by simp [cross]; ring
      rw [h1]; exact hcrCP
    exact norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right this).ne'
  have hI0' : (0 - I) ≠ 0 := by
    rw [zero_sub, neg_ne_zero]
    exact norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right hcrCI).ne'
  have hIC0' : (C - I) ≠ 0 := by
    have : cross (-I) (C - I) ≠ 0 := by
      have h1 : cross (-I) (C - I) = cross C I := by simp [cross]; ring
      rw [h1]; exact hcrCI
    exact norm_ne_zero_iff.mp (norm_pos_of_cross_ne_right this).ne'
  have hcrP_eq : cross (0 - P) (C - P) = -αP * cross A C := by
    simp only [P, cross, PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hcrI_eq : cross (0 - I) (C - I) = -(a / (a + b + c)) * cross A C := by
    rw [hI_eq]
    simp only [cross, PiLp.zero_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  set k := inner ℝ (0 - I) (C - I) / cross (0 - I) (C - I)
  have hk_P : inner ℝ (0 - P) (C - P) - k * cross (0 - P) (C - P) = 0 := by
    have hcot : Real.cos (angleAt P 0 C) / Real.sin (angleAt P 0 C) =
        Real.cos (angleAt I 0 C) / Real.sin (angleAt I 0 C) := by
      rw [hBPC_eq]
    simp only [angleAt] at hcot
    rw [InnerProductGeometry.cos_angle, sin_angle_eq hP0 hPC0,
      InnerProductGeometry.cos_angle, sin_angle_eq hI0' hIC0'] at hcot
    have hnP0 : ‖0 - P‖ ≠ 0 := norm_ne_zero_iff.mpr hP0
    have hnPC0 : ‖C - P‖ ≠ 0 := norm_ne_zero_iff.mpr hPC0
    have hnI0 : ‖0 - I‖ ≠ 0 := norm_ne_zero_iff.mpr hI0'
    have hnIC0 : ‖C - I‖ ≠ 0 := norm_ne_zero_iff.mpr hIC0'
    have hcrP_abs : |cross (0 - P) (C - P)| ≠ 0 := by
      rw [hcrP_eq, abs_mul, abs_neg, abs_of_pos hαP]
      exact mul_ne_zero hαP.ne' (abs_pos.mpr hc).ne'
    have hcrI_abs : |cross (0 - I) (C - I)| ≠ 0 := by
      rw [hcrI_eq, abs_mul, abs_neg, abs_of_pos (div_pos ha habc)]
      exact mul_ne_zero (div_pos ha habc).ne' (abs_pos.mpr hc).ne'
    have hdiv_abs : inner ℝ (0 - P) (C - P) / |cross (0 - P) (C - P)| =
        inner ℝ (0 - I) (C - I) / |cross (0 - I) (C - I)| := by
      calc
        inner ℝ (0 - P) (C - P) / |cross (0 - P) (C - P)| =
            (inner ℝ (0 - P) (C - P) / (‖0 - P‖ * ‖C - P‖)) /
              (|cross (0 - P) (C - P)| / (‖0 - P‖ * ‖C - P‖)) := by
          field_simp [hnP0, hnPC0, hcrP_abs]
        _ = (inner ℝ (0 - I) (C - I) / (‖0 - I‖ * ‖C - I‖)) /
              (|cross (0 - I) (C - I)| / (‖0 - I‖ * ‖C - I‖)) := hcot
        _ = inner ℝ (0 - I) (C - I) / |cross (0 - I) (C - I)| := by
          field_simp [hnI0, hnIC0, hcrI_abs]
    rw [hcrP_eq, hcrI_eq, abs_mul, abs_neg, abs_of_pos hαP, abs_mul, abs_neg,
      abs_of_pos (div_pos ha habc)] at hdiv_abs
    have hdiv_α : inner ℝ (0 - P) (C - P) / αP =
        inner ℝ (0 - I) (C - I) / (a / (a + b + c)) := by
      have habs_ne : |cross A C| ≠ 0 := (abs_pos.mpr hc).ne'
      field_simp [hαP.ne', ha.ne', habc.ne', habs_ne] at hdiv_abs ⊢
      linarith
    have hcrI_ne : cross (0 - I) (C - I) ≠ 0 := by
      rw [hcrI_eq]
      exact mul_ne_zero (neg_ne_zero.mpr (div_pos ha habc).ne') hc
    simp only [k]
    rw [hcrP_eq, hcrI_eq]
    field_simp [hαP.ne', ha.ne', habc.ne', hc]
    field_simp [hαP.ne', ha.ne', habc.ne'] at hdiv_α
    linarith
  set M := ((b + c) / (b + c - a)) • I - (a / (b + c - a)) • A
  set rSq := a ^ 2 * b * c / ((b + c - a) * (a + b + c))
  have hAC_in : inner ℝ A C = (a ^ 2 + c ^ 2 - b ^ 2) / 2 := by
    have h1 : ‖A - C‖ ^ 2 = ‖A‖ ^ 2 - 2 * inner ℝ A C + ‖C‖ ^ 2 := norm_sub_sq_real A C
    change b ^ 2 = c ^ 2 - 2 * inner ℝ A C + a ^ 2 at h1
    linarith
  have hM_sq : ‖M‖ ^ 2 = rSq := by
    have hM_eq : M = (-a ^ 2 / ((a + b + c) * (b + c - a))) • A +
        (c * (b + c) / ((a + b + c) * (b + c - a))) • C := by
      simp only [M, hI_eq]
      ext i; simp; field_simp [habc.ne', hba.ne']; ring
    rw [hM_eq, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial]
    rw [hAC_in]
    change _ * c ^ 2 + 2 * (_ * (_ * _)) + _ * a ^ 2 = rSq
    simp only [rSq]
    field_simp [habc.ne', hba.ne']
    ring
  have hMC_sq : ‖M - C‖ ^ 2 = rSq := by
    have hMC_eq : M - C = (-a ^ 2 / ((a + b + c) * (b + c - a))) • A +
        ((c * (b + c) - (a + b + c) * (b + c - a)) / ((a + b + c) * (b + c - a))) • C := by
      simp only [M, hI_eq]
      ext i; simp; field_simp [habc.ne', hba.ne']; ring
    rw [hMC_eq, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial]
    rw [hAC_in]
    change _ * c ^ 2 + 2 * (_ * (_ * _)) + _ * a ^ 2 = rSq
    simp only [rSq]
    field_simp [habc.ne', hba.ne']
    ring
  have hMI_sq : ‖M - I‖ ^ 2 = rSq := by
    have hMI_eq : M - I = (-(a * (b + c)) / ((a + b + c) * (b + c - a))) • A +
        (a * c / ((a + b + c) * (b + c - a))) • C := by
      simp only [M, hI_eq]
      ext i; simp; field_simp [habc.ne', hba.ne']; ring
    rw [hMI_eq, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [mul_pow, Real.norm_eq_abs, sq_abs, starRingEnd_apply, star_trivial]
    rw [hAC_in]
    change _ * c ^ 2 + 2 * (_ * (_ * _)) + _ * a ^ 2 = rSq
    simp only [rSq]
    field_simp [habc.ne', hba.ne']
    ring
  let F : Plane → ℝ := fun X =>
    inner ℝ (0 - X) (C - X) - k * cross (0 - X) (C - X) - (‖X - M‖ ^ 2 - rSq)
  have hF0 : F 0 = 0 := by
    simp only [F, sub_zero, zero_sub, neg_zero, cross, PiLp.zero_apply, norm_neg]
    have : inner ℝ (0 : Plane) C = 0 := inner_zero_left C
    rw [this, hM_sq]
    ring
  have hFC : F C = 0 := by
    simp only [F, sub_self, cross, PiLp.sub_apply, sub_zero, mul_zero]
    have : inner ℝ (0 - C) (0 : Plane) = 0 := inner_zero_right (0 - C)
    rw [this, norm_sub_rev, hMC_sq]
    ring
  have hFI : F I = 0 := by
    have hcrI_ne : cross (0 - I) (C - I) ≠ 0 := by
      rw [hcrI_eq]
      exact mul_ne_zero (neg_ne_zero.mpr (div_pos ha habc).ne') hc
    simp only [F, k]
    rw [div_mul_cancel₀ _ hcrI_ne, norm_sub_rev, hMI_sq]
    ring
  have hF_aff : ∀ s t : ℝ, F (s • C + t • I) = (1 - s - t) * F 0 + s * F C + t * F I := by
    intro s t
    simp only [F, plane_inner_eq, plane_norm_sq_eq, cross, PiLp.zero_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  set t := αP / (a / (a + b + c))
  set s := γP - t * (c / (a + b + c))
  have hP_comb : P = s • C + t • I := by
    rw [hI_eq]
    ext i; simp only [P, s, t, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [ha.ne', habc.ne']
    ring
  have hFP : F P = 0 := by
    rw [hP_comb, hF_aff s t, hF0, hFC, hFI]
    ring
  have hPM_sq : ‖P - M‖ ^ 2 = rSq := by
    simp only [F] at hFP
    linarith [hk_P]
  have hrSq_pos : 0 < rSq := by
    simp only [rSq]; positivity
  have hPM_eq_IM : ‖P - M‖ = ‖I - M‖ := by
    have hsq : ‖P - M‖ ^ 2 = ‖I - M‖ ^ 2 := by
      rw [hPM_sq, norm_sub_rev I M, hMI_sq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp hsq
  have hAM_eq : A - M = ((b + c) / a) • (I - M) := by
    simp only [M]
    ext i; simp; field_simp [ha.ne', hba.ne']; ring
  have hbc_gt_a : 1 < (b + c) / a := by
    rw [one_lt_div ha]; linarith
  have hAM_norm : ‖A - M‖ = ((b + c) / a) * ‖I - M‖ := by
    rw [hAM_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hAI_eq : A - I = ((b + c - a) / a) • (I - M) := by
    have : A - I = (A - M) - (I - M) := by abel
    rw [this, hAM_eq]
    ext i; simp; field_simp [ha.ne']
  have hAI_norm : ‖A - I‖ = ((b + c - a) / a) * ‖I - M‖ := by
    rw [hAI_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hAM_split : ‖A - M‖ = ‖A - I‖ + ‖I - M‖ := by
    rw [hAM_norm, hAI_norm]
    field_simp [ha.ne']
    ring
  have hIM_pos : 0 < ‖I - M‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) ?_
    intro h0
    rw [norm_sub_rev, ← h0] at hMI_sq
    linarith
  have hAM_pos : 0 < ‖A - M‖ := by
    rw [hAM_split]
    linarith [norm_nonneg (A - I)]
  refine ⟨?_, ?_⟩
  · simp only [dist_eq_norm]
    have htri : ‖A - M‖ ≤ ‖A - P‖ + ‖P - M‖ := by
      have := norm_add_le (A - P) (P - M)
      simpa [sub_add_sub_cancel] using this
    linarith [hPM_eq_IM, hAM_split]
  · constructor
    · intro hdist
      simp only [dist_eq_norm] at hdist
      have hsum_norm : ‖A - P‖ + ‖P - M‖ = ‖(A - P) + (P - M)‖ := by
        rw [sub_add_sub_cancel, hdist, hPM_eq_IM, hAM_split]
      have hsmul := smul_eq_smul_of_norm_add_eq hsum_norm
      have h1 : ‖I - M‖ • (A - M) = ‖A - M‖ • (P - M) := by
        have hsmul' : ‖I - M‖ • ((A - M) - (P - M)) = ‖A - P‖ • (P - M) := by
          simpa [hPM_eq_IM, sub_sub_sub_cancel_right] using hsmul
        rw [smul_sub] at hsmul'
        have h2 : ‖I - M‖ • (A - M) = (‖A - P‖ + ‖I - M‖) • (P - M) := by
          rw [add_smul]; exact eq_add_of_sub_eq hsmul'
        rwa [hdist, ← hAM_split] at h2
      have h2 : ‖I - M‖ • (A - M) = ‖A - M‖ • (I - M) := by
        rw [hAM_norm, hAM_eq, smul_smul, mul_comm]
      have h3 : ‖A - M‖ • (P - M) = ‖A - M‖ • (I - M) := h1.symm.trans h2
      have hPM_IM : P - M = I - M := smul_right_injective Plane hAM_pos.ne' h3
      exact sub_left_inj.mp hPM_IM
    · intro rfl; rfl

end ProofHelpers

public theorem imo_2006_p1 : statement := by
  intro A B C I P hABC hI hP hAng
  have hABC' : noncollinear (A - B) 0 (C - B) := by
    simpa [noncollinear] using hABC
  have hI' : isIncenter (I - B) (A - B) 0 (C - B) := by
    rcases hI with ⟨_, ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩, hd1, hd2, hd3⟩
    refine ⟨hABC', ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩, ?_, ?_, ?_⟩
    · ext i; simp; linear_combination (B i) * hsum
    · simpa [lineDist, dist_eq_norm] using hd1
    · simpa [lineDist, dist_eq_norm] using hd2
    · simpa [lineDist, dist_eq_norm] using hd3
  have hP' : strictlyInside (P - B) (A - B) 0 (C - B) := by
    rcases hP with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
    ext i; simp; linear_combination (B i) * hsum
  have hAng' : angleAt 0 (P - B) (A - B) + angleAt (C - B) (P - B) (A - B) =
      angleAt 0 (P - B) (C - B) + angleAt (C - B) (P - B) 0 := by
    simpa [angleAt] using hAng
  have hres := main_of_B_eq_zero hABC' hI' hP' hAng'
  simpa [dist_eq_norm] using hres

end Imo2006P1
