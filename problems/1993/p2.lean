/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1993/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1993P2` -> `Imo1993P2`; `public theorem main`
-> `public theorem imo_1993_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

namespace Imo1993P2

open Complex

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The (ordinary, undirected) angle `∠PQR` in radians, with vertex `Q`.
Thus `angleAt A D B` is `∠ADB` and `angleAt A C B` is `∠ACB`. -/
@[expose] public noncomputable def angleAt (P Q R : Plane) : ℝ :=
  InnerProductGeometry.angle (P - Q) (R - Q)

/-- The triangle `ABC` is acute-angled: all three interior angles are
strictly less than `π/2`. -/
@[expose] public noncomputable def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    angleAt A B C < Real.pi / 2 ∧
    angleAt B C A < Real.pi / 2 ∧
    angleAt C A B < Real.pi / 2

/-- `D` lies strictly inside the triangle `ABC`: it is a strict convex
combination of `A`, `B`, `C`. -/
@[expose] public def insideTriangle (D A B C : Plane) : Prop :=
  ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    D = α • A + β • B + γ • C

/-- `O` is the circumcentre of the non-degenerate triangle `PQR`: it is
equidistant from `P`, `Q`, `R`. -/
@[expose] public noncomputable def isCircumcenter (O P Q R : Plane) : Prop :=
  noncollinear P Q R ∧ dist O P = dist O Q ∧ dist O Q = dist O R

/-- Complete statement of IMO 1993 Problem 2, both parts.

`ABC` is an acute triangle, `D` is strictly inside it, and
`∠ADB = ∠ACB + π/2`, `AC · BD = AD · BC`.

(a) The ratio `(AB · CD)/(AC · BD)` equals `√2`, encoded as
`dist A B * dist C D = Real.sqrt 2 * (dist A C * dist B D)`.

(b) The tangents at `C` to the circumcircles of `△ACD` and `△BCD` are
perpendicular. If `O₁`, `O₂` are the circumcentres, the tangent at `C` to a
circle through `C` is perpendicular to the radius `C O`, so the two tangent
lines are perpendicular exactly when the two radii are perpendicular, i.e.
`dot (C - O₁) (C - O₂) = 0`. The circumcentres are unique for the
non-degenerate triangles `ACD` and `BCD` (which hold since `D` is strictly
inside `ABC`); the statement quantifies over them with the premise that they
are the circumcentres. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Plane,
    acuteTriangle A B C →
    insideTriangle D A B C →
    angleAt A D B = angleAt A C B + Real.pi / 2 →
    dist A C * dist B D = dist A D * dist B C →
      (dist A B * dist C D = Real.sqrt 2 * (dist A C * dist B D)) ∧
      (∀ O₁ O₂ : Plane,
        isCircumcenter O₁ A C D → isCircumcenter O₂ B C D →
          dot (C - O₁) (C - O₂) = 0)

private noncomputable def toC : Plane ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma toC_apply (x : Plane) : toC x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
  simp [toC]

private lemma dot_eq_re (u v : Plane) :
    dot u v = (star (toC u) * toC v).re := by
  simp [dot, toC, Complex.mul_re]

private lemma cross_eq_im (u v : Plane) :
    cross u v = (star (toC u) * toC v).im := by
  simp [cross, toC, Complex.mul_im]
  ring

private lemma dist_eq_norm_toC (P Q : Plane) :
    dist P Q = ‖toC P - toC Q‖ := by
  rw [dist_eq_norm, ← toC.norm_map, toC.map_sub]

private lemma angleAt_eq_toC (P Q R : Plane) :
    angleAt P Q R = InnerProductGeometry.angle (toC P - toC Q) (toC R - toC Q) := by
  rw [angleAt, ← toC.map_sub, ← toC.map_sub]
  exact (toC.toLinearIsometry.angle_map (P - Q) (R - Q)).symm


private lemma cross_comb (u v : Plane) (a b c d : ℝ) :
    cross (a • u + b • v) (c • u + d • v) = (a * d - b * c) * cross u v := by
  simp [cross]
  ring

private lemma cross_comb_sub (u v : Plane) (a b c d : ℝ) :
    cross (a • u - b • v) (-c • u + d • v) = (a * d - b * c) * cross u v := by
  simp [cross]
  ring

private lemma inside_barycentric (D A B C : Plane) (hin : insideTriangle D A B C) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      D - C = α • (A - C) + β • (B - C) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hD⟩ := hin
  refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
  rw [hD]
  ext i
  fin_cases i <;> simp
  · linear_combination C.ofLp 0 * hsum
  · linear_combination C.ofLp 1 * hsum

private lemma inside_cross_identities (D A B C : Plane) (hin : insideTriangle D A B C) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      D - C = α • (A - C) + β • (B - C) ∧
      A - D = (β + γ) • (A - C) - β • (B - C) ∧
      B - D = -α • (A - C) + (α + γ) • (B - C) ∧
      cross (A - C) (D - C) = β * cross (A - C) (B - C) ∧
      cross (B - C) (D - C) = -α * cross (A - C) (B - C) ∧
      cross (A - D) (B - D) = γ * cross (A - C) (B - C) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hz⟩ := inside_barycentric D A B C hin
  have hs : A - D = (β + γ) • (A - C) - β • (B - C) := by
    rw [show A - D = (A - C) - (D - C) by abel]
    rw [hz]
    ext i
    fin_cases i <;> simp
    · linear_combination -(A.ofLp 0 - C.ofLp 0) * hsum
    · linear_combination -(A.ofLp 1 - C.ofLp 1) * hsum
  have hr : B - D = -α • (A - C) + (α + γ) • (B - C) := by
    rw [show B - D = (B - C) - (D - C) by abel]
    rw [hz]
    ext i
    fin_cases i <;> simp
    · linear_combination -(B.ofLp 0 - C.ofLp 0) * hsum
    · linear_combination -(B.ofLp 1 - C.ofLp 1) * hsum
  have h1 : cross (A - C) (D - C) = β * cross (A - C) (B - C) := by
    rw [hz]
    have h := cross_comb (A - C) (B - C) 1 0 α β
    simpa using h
  have h2 : cross (B - C) (D - C) = -α * cross (A - C) (B - C) := by
    rw [hz]
    have h := cross_comb (A - C) (B - C) 0 1 α β
    simpa using h
  have h3 : cross (A - D) (B - D) = γ * cross (A - C) (B - C) := by
    rw [hs, hr, cross_comb_sub]
    have hcoef : (β + γ) * (α + γ) - β * α = γ := by
      linear_combination γ * hsum
    rw [hcoef]
  exact ⟨α, β, γ, hα, hβ, hγ, hsum, hz, hs, hr, h1, h2, h3⟩


private lemma cross_AC_BC (A B C : Plane) :
    cross (A - C) (B - C) = cross (B - A) (C - A) := by
  simp [cross]
  ring

private lemma dist_eq_norm_toC_sub (P Q : Plane) :
    dist P Q = ‖toC (P - Q)‖ := by
  rw [dist_eq_norm_toC, ← toC.map_sub]

private lemma im_div_eq_cross_div_normSq (u v : Plane) :
    (toC v / toC u).im = cross u v / ‖toC u‖ ^ 2 := by
  rw [Complex.div_im, cross_eq_im, Complex.mul_im]
  rw [Complex.normSq_eq_norm_sq]
  simp [Complex.conj_re, Complex.conj_im]
  field_simp
  ring

private lemma re_eq_norm_mul_cos_arg {z : ℂ} (hz : z ≠ 0) :
    z.re = ‖z‖ * Real.cos z.arg := by
  rw [Complex.cos_arg hz]
  field_simp [norm_ne_zero_iff.mpr hz]

private lemma im_eq_norm_mul_sin_arg {z : ℂ} (hz : z ≠ 0) :
    z.im = ‖z‖ * Real.sin z.arg := by
  rw [Complex.sin_arg]
  field_simp [norm_ne_zero_iff.mpr hz]

private lemma eq_pm_I_of_arg {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hnorm : ‖p‖ = ‖q‖)
    (hang : |p.arg| = |q.arg| + Real.pi / 2)
    (hsign : 0 < p.im * q.im) :
    p = Complex.I * q ∨ p = -(Complex.I * q) := by
  have hq_im_ne : q.im ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsign
    exact lt_irrefl _ hsign
  have hp_im_ne : p.im ≠ 0 := by
    intro h
    rw [h, zero_mul] at hsign
    exact lt_irrefl _ hsign
  have hpre := re_eq_norm_mul_cos_arg hp
  have hpim := im_eq_norm_mul_sin_arg hp
  have hqre := re_eq_norm_mul_cos_arg hq
  have hqim := im_eq_norm_mul_sin_arg hq
  by_cases hqpos : 0 < q.im
  · have hβpos : 0 < q.arg := by
      have hnonneg : 0 ≤ q.arg := Complex.arg_nonneg_iff.mpr (le_of_lt hqpos)
      have hne : q.arg ≠ 0 := by
        intro harg
        exact hq_im_ne (Complex.arg_eq_zero_iff.mp harg).2
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hppos : 0 < p.im := by
      by_contra h
      have hle : p.im ≤ 0 := le_of_not_gt h
      have : p.im * q.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hqpos)
      linarith
    have hαpos : 0 < p.arg := by
      have hnonneg : 0 ≤ p.arg := Complex.arg_nonneg_iff.mpr (le_of_lt hppos)
      have hne : p.arg ≠ 0 := by
        intro harg
        exact hp_im_ne (Complex.arg_eq_zero_iff.mp harg).2
      exact lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hαeq : p.arg = q.arg + Real.pi / 2 := by
      rw [abs_of_pos hαpos, abs_of_pos hβpos] at hang
      exact hang
    left
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul]
      rw [hpre, hqim, hαeq, Real.cos_add_pi_div_two, hnorm]
      ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add, one_mul]
      rw [hpim, hqre, hαeq, Real.sin_add_pi_div_two, hnorm]
  · have hqneg : q.im < 0 := lt_of_le_of_ne (le_of_not_gt hqpos) hq_im_ne
    have hβneg : q.arg < 0 := Complex.arg_neg_iff.mpr hqneg
    have hpneg : p.im < 0 := by
      by_contra h
      have hge : 0 ≤ p.im := le_of_not_gt h
      have : p.im * q.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge (le_of_lt hqneg)
      linarith
    have hαneg : p.arg < 0 := Complex.arg_neg_iff.mpr hpneg
    have hαeq : p.arg = q.arg - Real.pi / 2 := by
      rw [abs_of_neg hαneg, abs_of_neg hβneg] at hang
      linarith
    right
    apply Complex.ext
    · simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub,
        one_mul]
      rw [hpre, hqim, hαeq, Real.cos_sub_pi_div_two, hnorm]
      ring
    · simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, zero_add,
        one_mul]
      rw [hpim, hqre, hαeq, Real.sin_sub_pi_div_two, hnorm]
      ring

private lemma p_eq_pm_I_q (A B C D : Plane)
    (hac : acuteTriangle A B C) (hin : insideTriangle D A B C)
    (hang : angleAt A D B = angleAt A C B + Real.pi / 2)
    (hratio : dist A C * dist B D = dist A D * dist B C) :
    (toC (B - D) / toC (A - D) = Complex.I * (toC (B - C) / toC (A - C))) ∨
    (toC (B - D) / toC (A - D) = -(Complex.I * (toC (B - C) / toC (A - C)))) := by
  obtain ⟨hnc, _hAB, _hBCA, _hCAB⟩ := hac
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hz, hs, hr, hcu, hcv, hcsr⟩ :=
    inside_cross_identities D A B C hin
  have hK : cross (A - C) (B - C) ≠ 0 := by
    intro h
    exact hnc (by rwa [← cross_AC_BC A B C])
  have hu0 : A - C ≠ 0 := by
    intro h
    apply hK
    simp [cross, h]
  have hv0 : B - C ≠ 0 := by
    intro h
    apply hK
    simp [cross, h]
  have hγK : γ * cross (A - C) (B - C) ≠ 0 := mul_ne_zero (ne_of_gt hγ) hK
  have hsr0 : cross (A - D) (B - D) ≠ 0 := by
    rw [hcsr]
    exact hγK
  have hs0 : A - D ≠ 0 := by
    intro h
    apply hsr0
    simp [cross, h]
  have hr0 : B - D ≠ 0 := by
    intro h
    apply hsr0
    simp [cross, h]
  have huC : toC (A - C) ≠ 0 := fun h => hu0 (toC.injective (by simpa using h))
  have hvC : toC (B - C) ≠ 0 := fun h => hv0 (toC.injective (by simpa using h))
  have hsC : toC (A - D) ≠ 0 := fun h => hs0 (toC.injective (by simpa using h))
  have hrC : toC (B - D) ≠ 0 := fun h => hr0 (toC.injective (by simpa using h))
  have hratio_norm : ‖toC (A - C)‖ * ‖toC (B - D)‖ = ‖toC (A - D)‖ * ‖toC (B - C)‖ := by
    have h := hratio
    rw [dist_eq_norm_toC_sub, dist_eq_norm_toC_sub, dist_eq_norm_toC_sub,
      dist_eq_norm_toC_sub] at h
    exact h
  have hp0 : toC (B - D) / toC (A - D) ≠ 0 := div_ne_zero hrC hsC
  have hq0 : toC (B - C) / toC (A - C) ≠ 0 := div_ne_zero hvC huC
  have hnorm : ‖toC (B - D) / toC (A - D)‖ = ‖toC (B - C) / toC (A - C)‖ := by
    rw [norm_div, norm_div, div_eq_div_iff (norm_ne_zero_iff.mpr hsC) (norm_ne_zero_iff.mpr huC)]
    rw [mul_comm (‖toC (B - D)‖) (‖toC (A - C)‖),
      mul_comm (‖toC (B - C)‖) (‖toC (A - D)‖)]
    exact hratio_norm
  have hangleD : angleAt A D B = |(toC (B - D) / toC (A - D)).arg| := by
    rw [angleAt_eq_toC, ← toC.map_sub, ← toC.map_sub]
    rw [Complex.angle_eq_abs_arg hsC hrC]
    have hSR : toC (A - D) / toC (B - D) = (toC (B - D) / toC (A - D))⁻¹ := by
      rw [inv_div]
    rw [hSR, Complex.abs_arg_inv]
  have hangleC : angleAt A C B = |(toC (B - C) / toC (A - C)).arg| := by
    rw [angleAt_eq_toC, ← toC.map_sub, ← toC.map_sub]
    rw [Complex.angle_eq_abs_arg huC hvC]
    have hUV : toC (A - C) / toC (B - C) = (toC (B - C) / toC (A - C))⁻¹ := by
      rw [inv_div]
    rw [hUV, Complex.abs_arg_inv]
  have hang_arg : |(toC (B - D) / toC (A - D)).arg| =
      |(toC (B - C) / toC (A - C)).arg| + Real.pi / 2 := by
    have h := hang
    rw [hangleD, hangleC] at h
    exact h
  have hImp : (toC (B - D) / toC (A - D)).im =
      cross (A - D) (B - D) / ‖toC (A - D)‖ ^ 2 :=
    im_div_eq_cross_div_normSq (A - D) (B - D)
  have hImq : (toC (B - C) / toC (A - C)).im =
      cross (A - C) (B - C) / ‖toC (A - C)‖ ^ 2 :=
    im_div_eq_cross_div_normSq (A - C) (B - C)
  have hprod : 0 < (toC (B - D) / toC (A - D)).im *
      (toC (B - C) / toC (A - C)).im := by
    rw [hImp, hImq, hcsr]
    have hK2 : 0 < (cross (A - C) (B - C)) ^ 2 := sq_pos_of_ne_zero hK
    have hnum : 0 < γ * cross (A - C) (B - C) * cross (A - C) (B - C) := by
      have hEq : γ * cross (A - C) (B - C) * cross (A - C) (B - C) =
          γ * (cross (A - C) (B - C)) ^ 2 := by ring
      rw [hEq]
      exact mul_pos hγ hK2
    have hdenpos : 0 < (‖toC (A - D)‖ ^ 2) * (‖toC (A - C)‖ ^ 2) := by
      have hsnorm : 0 < ‖toC (A - D)‖ := norm_pos_iff.mpr hsC
      have hunorm : 0 < ‖toC (A - C)‖ := norm_pos_iff.mpr huC
      positivity
    rw [div_mul_div_comm]
    exact div_pos hnum hdenpos
  exact eq_pm_I_of_arg hp0 hq0 hnorm hang_arg hprod

private lemma norm_eq_sub_iff_inner (o P : ℂ) (h : ‖o‖ = ‖o - P‖) :
    2 * (o.re * P.re + o.im * P.im) = Complex.normSq P := by
  have hsq : ‖o‖ ^ 2 = ‖o - P‖ ^ 2 := by rw [h]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp [Complex.sub_re, Complex.sub_im] at hsq
  rw [Complex.normSq_apply]
  nlinarith

private lemma conj_mul_im_eq (P Q : ℂ) :
    (star P * Q).im = P.re * Q.im - P.im * Q.re := by
  simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private noncomputable def circ (P Q : ℂ) : ℂ :=
  Complex.mk
    ((Complex.normSq P * Q.im - P.im * Complex.normSq Q) /
      (2 * (P.re * Q.im - P.im * Q.re)))
    ((Complex.normSq Q * P.re - Complex.normSq P * Q.re) /
      (2 * (P.re * Q.im - P.im * Q.re)))

private lemma circ_re (P Q : ℂ) :
    (circ P Q).re = (Complex.normSq P * Q.im - P.im * Complex.normSq Q) /
      (2 * (P.re * Q.im - P.im * Q.re)) := rfl

private lemma circ_im (P Q : ℂ) :
    (circ P Q).im = (Complex.normSq Q * P.re - Complex.normSq P * Q.re) /
      (2 * (P.re * Q.im - P.im * Q.re)) := rfl

private lemma eq_circ_of_dist {P Q o : ℂ} (hdet : (star P * Q).im ≠ 0)
    (hP : ‖o‖ = ‖o - P‖) (hQ : ‖o‖ = ‖o - Q‖) :
    o = circ P Q := by
  have hP_eq := norm_eq_sub_iff_inner o P hP
  have hQ_eq := norm_eq_sub_iff_inner o Q hQ
  have hdet' : P.re * Q.im - P.im * Q.re ≠ 0 := by
    rwa [conj_mul_im_eq] at hdet
  have hre_mul : o.re * (P.re * Q.im - P.im * Q.re) =
      (Complex.normSq P / 2) * Q.im - (Complex.normSq Q / 2) * P.im := by
    linear_combination (Q.im / 2) * hP_eq - (P.im / 2) * hQ_eq
  have him_mul : o.im * (P.im * Q.re - P.re * Q.im) =
      (Complex.normSq P / 2) * Q.re - (Complex.normSq Q / 2) * P.re := by
    linear_combination (Q.re / 2) * hP_eq - (P.re / 2) * hQ_eq
  have hre : o.re = (Complex.normSq P * Q.im - P.im * Complex.normSq Q) /
      (2 * (P.re * Q.im - P.im * Q.re)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hdet')]
    nlinarith [hre_mul]
  have him : o.im = (Complex.normSq Q * P.re - Complex.normSq P * Q.re) /
      (2 * (P.re * Q.im - P.im * Q.re)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hdet')]
    nlinarith [him_mul]
  apply Complex.ext
  · exact hre
  · exact him

private lemma normSq_D (s : ℝ) (hs2 : s ^ 2 = 1) (t : ℂ) :
    Complex.normSq ((1 : ℂ) - (s : ℂ) * Complex.I * t) =
      t.re ^ 2 + t.im ^ 2 + 1 + 2 * s * t.im := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im]
  ring_nf
  nlinarith [hs2]

private lemma f_from_htf {s : ℝ} (hs2 : s ^ 2 = 1) {t f : ℂ}
    (hD : (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0)
    (htf : t - f = (s : ℂ) * Complex.I * t * (1 - f)) :
    f.re = (t.re ^ 2 + t.im ^ 2 + t.re + s * t.im) /
        (t.re ^ 2 + t.im ^ 2 + 1 + 2 * s * t.im) ∧
      f.im = (t.im + s * (t.re ^ 2 + t.im ^ 2 - t.re)) /
        (t.re ^ 2 + t.im ^ 2 + 1 + 2 * s * t.im) ∧
      Complex.normSq f = 2 * (t.re ^ 2 + t.im ^ 2) /
        (t.re ^ 2 + t.im ^ 2 + 1 + 2 * s * t.im) := by
  let x := t.re
  let y := t.im
  let a := f.re
  let b := f.im
  let Δ := x ^ 2 + y ^ 2 + 1 + 2 * s * y
  have hΔne : Δ ≠ 0 := by
    have hnorm : 0 < Complex.normSq ((1 : ℂ) - (s : ℂ) * Complex.I * t) :=
      Complex.normSq_pos.mpr hD
    rw [normSq_D s hs2 t] at hnorm
    exact ne_of_gt hnorm
  have hre := congrArg Complex.re htf
  have him := congrArg Complex.im htf
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im] at hre him
  have hre' : x - a = -(s * y * (1 - a)) + s * x * b := by
    simpa [x, y, a, b] using hre
  have him' : y - b = s * y * b + s * x * (1 - a) := by
    simpa [x, y, a, b] using him
  have hE1 : (1 + s * y) * a + (s * x) * b = x + s * y := by
    linear_combination -hre'
  have hE2 : (-(s * x)) * a + (1 + s * y) * b = y - s * x := by
    linear_combination -him'
  have hΔ_eq : (1 + s * y) ^ 2 + (s * x) ^ 2 = Δ := by
    ring_nf
    nlinarith [hs2]
  have ha_mul : a * Δ = (x ^ 2 + y ^ 2 + x + s * y) := by
    rw [← hΔ_eq]
    have hgoal : a * ((1 + s * y) ^ 2 + (s * x) ^ 2) =
        (x + s * y) * (1 + s * y) + (y - s * x) * (-(s * x)) := by
      linear_combination (1 + s * y) * hE1 - (s * x) * hE2
    rw [hgoal]
    ring_nf
    nlinarith [hs2]
  have hb_mul : b * Δ = (y + s * (x ^ 2 + y ^ 2 - x)) := by
    rw [← hΔ_eq]
    have hgoal : b * ((1 + s * y) ^ 2 + (s * x) ^ 2) =
        (x + s * y) * (s * x) + (y - s * x) * (1 + s * y) := by
      linear_combination (s * x) * hE1 + (1 + s * y) * hE2
    rw [hgoal]
    ring_nf
  have hfre : a = (x ^ 2 + y ^ 2 + x + s * y) / Δ := by
    rw [eq_div_iff hΔne]
    exact ha_mul
  have hfim : b = (y + s * (x ^ 2 + y ^ 2 - x)) / Δ := by
    rw [eq_div_iff hΔne]
    exact hb_mul
  have hfre_f : f.re = (x ^ 2 + y ^ 2 + x + s * y) / Δ := by
    simpa [a, x, y] using hfre
  have hfim_f : f.im = (y + s * (x ^ 2 + y ^ 2 - x)) / Δ := by
    simpa [b, x, y] using hfim
  let A := x ^ 2 + y ^ 2 + x + s * y
  let B := y + s * (x ^ 2 + y ^ 2 - x)
  have hsum : A ^ 2 + B ^ 2 = 2 * (x ^ 2 + y ^ 2) * Δ := by
    have hs_pm : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs2
    rcases hs_pm with rfl | rfl <;> dsimp [A, B, Δ] <;> ring
  have hsum' : (x ^ 2 + y ^ 2 + x + s * y) ^ 2 +
      (y + s * (x ^ 2 + y ^ 2 - x)) ^ 2 = 2 * (x ^ 2 + y ^ 2) * Δ := by
    simpa [A, B] using hsum
  have hnsf : Complex.normSq f = 2 * (x ^ 2 + y ^ 2) / Δ := by
    rw [Complex.normSq_apply, hfre_f, hfim_f, ← pow_two, ← pow_two]
    rw [div_pow, div_pow, ← add_div, hsum']
    field_simp [hΔne]
  refine ⟨?_, ?_, ?_⟩
  · simpa [x, y, Δ] using hfre_f
  · simpa [x, y, Δ] using hfim_f
  · simpa [x, y, Δ] using hnsf

private lemma norm_one_sub_sign_I (e : ℂ) (he : e = 1 ∨ e = -1) :
    ‖(1 : ℂ) - e * Complex.I‖ = Real.sqrt 2 := by
  rcases he with rfl | rfl
  · rw [Complex.norm_def]
    have h : Complex.normSq ((1 : ℂ) - 1 * Complex.I) = 2 := by
      simp [Complex.normSq]
      norm_num
    rw [h]
  · rw [Complex.norm_def]
    have h : Complex.normSq ((1 : ℂ) - (-1) * Complex.I) = 2 := by
      simp [Complex.normSq]
      norm_num
    rw [h]

private lemma norm_sign (e : ℂ) (he : e = 1 ∨ e = -1) : ‖e‖ = 1 := by
  rcases he with rfl | rfl <;> norm_num

private lemma normalized_a (e t : ℂ) (he : e = 1 ∨ e = -1)
    (hD : (1 : ℂ) - e * Complex.I * t ≠ 0) :
    let f := t * (1 - e * Complex.I) / (1 - e * Complex.I * t)
    ‖t - 1‖ * ‖f‖ = Real.sqrt 2 * ‖t - f‖ := by
  intro f
  have hD' : (1 : ℂ) - t * e * Complex.I ≠ 0 := by
    rwa [show t * e * Complex.I = e * Complex.I * t by ring]
  have h1 : (t - 1) * f = (t - 1) * t * (1 - e * Complex.I) / (1 - e * Complex.I * t) := by
    dsimp [f]
    field_simp [hD]
  have h2 : t - f = e * Complex.I * t * (1 - t) / (1 - e * Complex.I * t) := by
    dsimp [f]
    field_simp [hD']
    ring
  have hnorm1 : ‖(1 : ℂ) - e * Complex.I‖ = Real.sqrt 2 := norm_one_sub_sign_I e he
  have hnorme : ‖e‖ = 1 := norm_sign e he
  calc ‖t - 1‖ * ‖f‖ = ‖(t - 1) * f‖ := (norm_mul _ _).symm
    _ = ‖(t - 1) * t * (1 - e * Complex.I) / (1 - e * Complex.I * t)‖ := by rw [h1]
    _ = ‖t - 1‖ * ‖t‖ * Real.sqrt 2 / ‖(1 : ℂ) - e * Complex.I * t‖ := by
        rw [norm_div, norm_mul, norm_mul, hnorm1, mul_assoc]
    _ = Real.sqrt 2 * (‖t‖ * ‖t - 1‖ / ‖(1 : ℂ) - e * Complex.I * t‖) := by ring
    _ = Real.sqrt 2 * ‖t - f‖ := by
        rw [h2, norm_div, norm_mul, norm_mul, norm_mul, hnorme, norm_I, norm_sub_rev]
        ring

private lemma normalized_b {s : ℝ} (hs2 : s ^ 2 = 1) {t f : ℂ}
    (hD : (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0)
    (htf : t - f = (s : ℂ) * Complex.I * t * (1 - f))
    (hB1 : f.im ≠ 0)
    (hden : t.re * f.im - t.im * f.re ≠ 0) :
    (circ 1 f).re * (circ t f).re + (circ 1 f).im * (circ t f).im = 0 := by
  obtain ⟨hfre0, hfim0, hnsf0⟩ := f_from_htf hs2 hD htf
  let x := t.re
  let y := t.im
  let r2 := x ^ 2 + y ^ 2
  let Δ := r2 + 1 + 2 * s * y
  let A := r2 - x - s * y
  let B1 := y + s * (r2 - x)
  let den2 := s * (x - 1) - y
  have hfre : f.re = (r2 + x + s * y) / Δ := by
    simpa [x, y, r2, Δ] using hfre0
  have hfim : f.im = B1 / Δ := by
    simpa [x, y, r2, Δ, B1] using hfim0
  have hnsf : Complex.normSq f = 2 * r2 / Δ := by
    simpa [x, y, r2, Δ] using hnsf0
  have hΔne : Δ ≠ 0 := by
    have hnorm : 0 < Complex.normSq ((1 : ℂ) - (s : ℂ) * Complex.I * t) :=
      Complex.normSq_pos.mpr hD
    rw [normSq_D s hs2 t] at hnorm
    have hΔeq : t.re ^ 2 + t.im ^ 2 + 1 + 2 * s * t.im = Δ := rfl
    rw [hΔeq] at hnorm
    exact ne_of_gt hnorm
  have hB1eq : B1 = f.im * Δ := by
    rw [hfim]
    field_simp [hΔne]
  have hB1ne : B1 ≠ 0 := by
    rw [hB1eq]
    exact mul_ne_zero hB1 hΔne
  have hfim_ne : f.im ≠ 0 := by
    rw [hfim]
    exact div_ne_zero hB1ne hΔne
  have hden_eq : t.re * f.im - t.im * f.re = r2 * den2 / Δ := by
    rw [hfre, hfim]
    change x * (B1 / Δ) - y * ((r2 + x + s * y) / Δ) = r2 * den2 / Δ
    field_simp [hΔne]
    dsimp [B1, den2]
    ring
  have hden2 : den2 ≠ 0 := by
    intro h
    apply hden
    rw [hden_eq, h]
    simp
  have hr2ne : r2 ≠ 0 := by
    intro h
    apply hden
    rw [hden_eq, h]
    simp
  have hnst : Complex.normSq t = r2 := by
    simp [Complex.normSq_apply, x, y, r2]
    ring
  have hc1re : (circ 1 f).re = 1 / 2 := by
    rw [circ_re]
    simp only [Complex.normSq_apply, Complex.one_re, Complex.one_im]
    field_simp [hfim_ne]
    ring
  have hc1im : (circ 1 f).im = A / (2 * B1) := by
    have hns1 : Complex.normSq (1 : ℂ) = 1 := by simp [Complex.normSq_apply]
    rw [circ_im, hns1, hfre, hfim, hnsf]
    simp only [Complex.one_re, Complex.one_im]
    field_simp [hΔne, hB1ne]
    dsimp [A, B1, r2, Δ]
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> ring
  have hc2re : (circ t f).re = s * A / (2 * den2) := by
    rw [circ_re, hden_eq, hfim, hnsf, hnst]
    change (r2 * (B1 / Δ) - y * (2 * r2 / Δ)) / (2 * (r2 * den2 / Δ)) =
        s * A / (2 * den2)
    field_simp [hΔne, hden2, hr2ne]
    dsimp [A, B1, r2, Δ]
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> ring
  have hc2im : (circ t f).im = -(s * B1) / (2 * den2) := by
    rw [circ_im, hden_eq, hfre, hnsf, hnst]
    change ((2 * r2 / Δ) * x - r2 * ((r2 + x + s * y) / Δ)) /
        (2 * (r2 * den2 / Δ)) = -(s * B1) / (2 * den2)
    field_simp [hΔne, hden2, hr2ne]
    dsimp [A, B1, r2, Δ]
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> ring
  rw [hc1re, hc1im, hc2re, hc2im]
  field_simp [hB1ne, hden2]
  ring


private lemma f_eq_formula {s : ℝ} {t f : ℂ}
    (hD : (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0)
    (htf : t - f = (s : ℂ) * Complex.I * t * (1 - f)) :
    f = t * (1 - (s : ℂ) * Complex.I) / (1 - (s : ℂ) * Complex.I * t) := by
  have h : f * (1 - (s : ℂ) * Complex.I * t) = t * (1 - (s : ℂ) * Complex.I) := by
    linear_combination -htf
  rw [eq_div_iff hD]
  exact h

private lemma part_a_of_norm (A B C D : Plane) {U V Z t f : ℂ}
    (hUeq : U = toC (A - C)) (hVeq : V = toC (B - C)) (hZeq : Z = toC (D - C))
    (hV : V = t * U) (hZ : Z = f * U)
    (hnorm : ‖t - 1‖ * ‖f‖ = Real.sqrt 2 * ‖t - f‖) :
    dist A B * dist C D = Real.sqrt 2 * (dist A C * dist B D) := by
  have hAB : dist A B = ‖U‖ * ‖t - 1‖ := by
    rw [dist_eq_norm_toC_sub]
    have hABeq : A - B = (A - C) - (B - C) := by abel
    rw [hABeq, toC.map_sub, ← hUeq, ← hVeq, hV]
    rw [show U - t * U = (1 - t) * U by ring, norm_mul, norm_sub_rev (1 : ℂ) t]
    ring
  have hCD : dist C D = ‖U‖ * ‖f‖ := by
    rw [dist_comm, dist_eq_norm_toC_sub, ← hZeq, hZ, norm_mul]
    ring
  have hAC : dist A C = ‖U‖ := by
    rw [dist_eq_norm_toC_sub, ← hUeq]
  have hBD : dist B D = ‖U‖ * ‖t - f‖ := by
    rw [dist_eq_norm_toC_sub]
    have hBDeq : B - D = (B - C) - (D - C) := by abel
    rw [hBDeq, toC.map_sub, ← hVeq, ← hZeq, hV, hZ]
    rw [show t * U - f * U = (t - f) * U by ring, norm_mul]
    ring
  rw [hAB, hCD, hAC, hBD]
  calc (‖U‖ * ‖t - 1‖) * (‖U‖ * ‖f‖)
      = (‖U‖ * ‖U‖) * (‖t - 1‖ * ‖f‖) := by ring
    _ = (‖U‖ * ‖U‖) * (Real.sqrt 2 * ‖t - f‖) := by rw [hnorm]
    _ = Real.sqrt 2 * (‖U‖ * (‖U‖ * ‖t - f‖)) := by ring

private lemma dot_translate_scale (C O1 O2 : Plane) (U o1 o2 : ℂ)
    (hO1 : toC O1 - toC C = U * o1)
    (hO2 : toC O2 - toC C = U * o2) :
    dot (C - O1) (C - O2) =
      (Complex.normSq U : ℝ) * ((star o1 * o2).re) := by
  rw [dot_eq_re]
  have h1 : toC (C - O1) = -(U * o1) := by
    rw [toC.map_sub, show toC C - toC O1 = -(toC O1 - toC C) by ring, hO1]
  have h2 : toC (C - O2) = -(U * o2) := by
    rw [toC.map_sub, show toC C - toC O2 = -(toC O2 - toC C) by ring, hO2]
  rw [h1, h2]
  have hprod : star (-(U * o1)) * (-(U * o2)) = ((Complex.normSq U : ℝ) : ℂ) * (star o1 * o2) := by
    rw [star_neg, star_mul]
    have hUU : star U * U = ((Complex.normSq U : ℝ) : ℂ) :=
      (Complex.normSq_eq_conj_mul_self (z := U)).symm
    calc -(star o1 * star U) * -(U * o2) = (star U * U) * (star o1 * o2) := by ring
      _ = ((Complex.normSq U : ℝ) : ℂ) * (star o1 * o2) := by rw [hUU]
  rw [hprod]
  simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]


private lemma part_b_of_centers (A B C D O1 O2 : Plane) {U V Z t f : ℂ} {s : ℝ}
    (hUeq : U = toC (A - C)) (hVeq : V = toC (B - C)) (hZeq : Z = toC (D - C))
    (hU0 : U ≠ 0) (hV : V = t * U) (hZ : Z = f * U)
    (hs2 : s ^ 2 = 1) (hD : (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0)
    (htf : t - f = (s : ℂ) * Complex.I * t * (1 - f))
    (hB1 : f.im ≠ 0) (hden : t.re * f.im - t.im * f.re ≠ 0)
    (hO1 : isCircumcenter O1 A C D) (hO2 : isCircumcenter O2 B C D) :
    dot (C - O1) (C - O2) = 0 := by
  have hUsub : toC A - toC C = U := by rw [← toC.map_sub, ← hUeq]
  have hVsub : toC B - toC C = V := by rw [← toC.map_sub, ← hVeq]
  have hZsub : toC D - toC C = Z := by rw [← toC.map_sub, ← hZeq]
  let O1' := toC O1 - toC C
  let O2' := toC O2 - toC C
  let o1 := O1' / U
  let o2 := O2' / U
  have hO1scale : toC O1 - toC C = U * o1 := by
    dsimp [o1, O1']
    field_simp [hU0]
  have hO2scale : toC O2 - toC C = U * o2 := by
    dsimp [o2, O2']
    field_simp [hU0]
  have hO1A : toC O1 - toC A = U * o1 - U := by
    have hA' : toC A = toC C + U := by linear_combination hUsub
    have hO1' : toC O1 = toC C + U * o1 := by linear_combination hO1scale
    rw [hA', hO1']
    ring
  have hO1D : toC O1 - toC D = U * o1 - Z := by
    have hD' : toC D = toC C + Z := by linear_combination hZsub
    have hO1' : toC O1 = toC C + U * o1 := by linear_combination hO1scale
    rw [hD', hO1']
    ring
  have hO2B : toC O2 - toC B = U * o2 - V := by
    have hB' : toC B = toC C + V := by linear_combination hVsub
    have hO2' : toC O2 = toC C + U * o2 := by linear_combination hO2scale
    rw [hB', hO2']
    ring
  have hO2D : toC O2 - toC D = U * o2 - Z := by
    have hD' : toC D = toC C + Z := by linear_combination hZsub
    have hO2' : toC O2 = toC C + U * o2 := by linear_combination hO2scale
    rw [hD', hO2']
    ring
  have hO1Aeq : ‖U * o1 - U‖ = ‖U * o1‖ := by
    have h := hO1.2.1
    rw [dist_eq_norm_toC, dist_eq_norm_toC] at h
    rwa [hO1A, hO1scale] at h
  have hO1Deq : ‖U * o1‖ = ‖U * o1 - Z‖ := by
    have h := hO1.2.2
    rw [dist_eq_norm_toC, dist_eq_norm_toC] at h
    rwa [hO1scale, hO1D] at h
  have hO2Beq : ‖U * o2 - V‖ = ‖U * o2‖ := by
    have h := hO2.2.1
    rw [dist_eq_norm_toC, dist_eq_norm_toC] at h
    rwa [hO2B, hO2scale] at h
  have hO2Deq : ‖U * o2‖ = ‖U * o2 - Z‖ := by
    have h := hO2.2.2
    rw [dist_eq_norm_toC, dist_eq_norm_toC] at h
    rwa [hO2scale, hO2D] at h
  have hUnorm : 0 < ‖U‖ := norm_pos_iff.mpr hU0
  have hUne : ‖U‖ ≠ 0 := ne_of_gt hUnorm
  have ho1a : ‖o1‖ = ‖o1 - 1‖ := by
    have h := hO1Aeq
    have h1 : U * o1 - U = U * (o1 - 1) := by ring
    rw [h1, norm_mul, norm_mul] at h
    exact (mul_left_cancel₀ hUne h).symm
  have ho1b : ‖o1‖ = ‖o1 - f‖ := by
    have h := hO1Deq
    have h1 : U * o1 - Z = U * (o1 - f) := by rw [hZ]; ring
    rw [h1, norm_mul, norm_mul] at h
    exact mul_left_cancel₀ hUne h
  have ho2a : ‖o2‖ = ‖o2 - t‖ := by
    have h := hO2Beq
    have h1 : U * o2 - V = U * (o2 - t) := by rw [hV]; ring
    rw [h1, norm_mul, norm_mul] at h
    exact (mul_left_cancel₀ hUne h).symm
  have ho2b : ‖o2‖ = ‖o2 - f‖ := by
    have h := hO2Deq
    have h1 : U * o2 - Z = U * (o2 - f) := by rw [hZ]; ring
    rw [h1, norm_mul, norm_mul] at h
    exact mul_left_cancel₀ hUne h
  have hdet1 : (star (1 : ℂ) * f).im ≠ 0 := by
    simpa using hB1
  have hcirc1 : o1 = circ 1 f := eq_circ_of_dist hdet1 ho1a ho1b
  have hdet2 : (star t * f).im ≠ 0 := by
    rw [conj_mul_im_eq]
    exact hden
  have hcirc2 : o2 = circ t f := eq_circ_of_dist hdet2 ho2a ho2b
  have hdotc := normalized_b hs2 hD htf hB1 hden
  have hdot_norm : (star o1 * o2).re = 0 := by
    rw [hcirc1, hcirc2]
    have hstar : (star (circ 1 f) * circ t f).re =
        (circ 1 f).re * (circ t f).re + (circ 1 f).im * (circ t f).im := by
      simp [Complex.mul_re]
    rw [hstar]
    exact hdotc
  have hdot := dot_translate_scale C O1 O2 U o1 o2 hO1scale hO2scale
  rw [hdot, hdot_norm, mul_zero]


private lemma im_div_ofReal (z : ℂ) (r : ℝ) (hr : r ≠ 0) :
    (z / (r : ℂ)).im = z.im / r := by
  rw [Complex.div_im]
  simp [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]
  field_simp [hr]

private lemma conj_ratio_mul_ratio_im (u v w : Plane) (hu : toC u ≠ 0) :
    ((star (toC v / toC u)) * (toC w / toC u)).im = cross v w / ‖toC u‖ ^ 2 := by
  have hEq : star (toC v / toC u) * (toC w / toC u) =
      (star (toC v) * toC w) / ((Complex.normSq (toC u) : ℝ) : ℂ) := by
    have hstar : star (toC v / toC u) = star (toC v) / star (toC u) := by simp
    rw [hstar]
    field_simp [hu]
    have hUU : star (toC u) * toC u = ((Complex.normSq (toC u) : ℝ) : ℂ) :=
      (Complex.normSq_eq_conj_mul_self (z := toC u)).symm
    calc star (toC v) * toC w * ↑(Complex.normSq (toC u)) =
        star (toC v) * toC w * (star (toC u) * toC u) := by rw [hUU]
      _ = star (toC v) * star (toC u) * toC w * toC u := by ring
  rw [hEq, im_div_ofReal _ _ (ne_of_gt (Complex.normSq_pos.mpr hu)), cross_eq_im,
    Complex.normSq_eq_norm_sq]

private lemma normalized_denom_ne_zero (A B C : Plane) {U V t : ℂ} {s : ℝ}
    (hUeq : U = toC (A - C)) (hVeq : V = toC (B - C)) (hU0 : U ≠ 0)
    (hV : V = t * U) (hs2 : s ^ 2 = 1)
    (hBCA : angleAt B C A < Real.pi / 2) :
    (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0 := by
  intro hzero
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h
    have hsr : s = 0 := by exact_mod_cast h
    nlinarith [hs2]
  have h1 : (s : ℂ) * Complex.I * t = 1 := by linear_combination -hzero
  have ht : t = -(s : ℂ) * Complex.I := by
    have h3 : (-(s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I * t) = -(s : ℂ) * Complex.I := by
      rw [h1]; ring
    have hL : (-(s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I * t) = t := by
      have hs2c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs2
      calc (-(s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I * t)
          = -((s : ℂ) ^ 2) * Complex.I ^ 2 * t := by ring
        _ = t := by rw [hs2c, Complex.I_sq]; ring
    rw [hL] at h3
    exact h3
  have hVeq' : V = -(s : ℂ) * Complex.I * U := by
    rw [hV, ht]
  have hV0 : V ≠ 0 := by
    rw [hVeq']
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs0) Complex.I_ne_zero) hU0
  have hAsub : toC A - toC C = U := by rw [← toC.map_sub, ← hUeq]
  have hBsub : toC B - toC C = V := by rw [← toC.map_sub, ← hVeq]
  have hAng : angleAt B C A = Real.pi / 2 := by
    rw [angleAt_eq_toC, hBsub, hAsub]
    have hVU : V / U = -(s : ℂ) * Complex.I := by
      rw [hVeq']; field_simp [hU0]
    rw [Complex.angle_eq_abs_arg hV0 hU0, hVU]
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · simp [Complex.arg_neg_I]
      positivity
    · simp [Complex.arg_I]
      positivity
  rw [hAng] at hBCA
  linarith


public theorem imo_1993_p2 : statement := by
  intro A B C D hac hin hang hratio
  have hac0 := hac
  obtain ⟨hnc, _hABang, hBCA, _hCAB⟩ := hac
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hz, hs, hr, hcu, hcv, hcsr⟩ :=
    inside_cross_identities D A B C hin
  have hK : cross (A - C) (B - C) ≠ 0 := by
    intro h
    exact hnc (by rwa [← cross_AC_BC A B C])
  have hu0 : A - C ≠ 0 := by
    intro h
    apply hK
    simp [cross, h]
  have hv0 : B - C ≠ 0 := by
    intro h
    apply hK
    simp [cross, h]
  have hsr0 : cross (A - D) (B - D) ≠ 0 := by
    rw [hcsr]
    exact mul_ne_zero (ne_of_gt hγ) hK
  have hs0 : A - D ≠ 0 := by
    intro h
    apply hsr0
    simp [cross, h]
  have hr0 : B - D ≠ 0 := by
    intro h
    apply hsr0
    simp [cross, h]
  let U := toC (A - C)
  let V := toC (B - C)
  let Z := toC (D - C)
  let S := toC (A - D)
  let R := toC (B - D)
  let t := V / U
  let f := Z / U
  have hUeq : U = toC (A - C) := rfl
  have hVeq : V = toC (B - C) := rfl
  have hZeq : Z = toC (D - C) := rfl
  have hU0 : U ≠ 0 := by
    intro h
    apply hu0
    apply toC.injective
    show toC (A - C) = toC 0
    rw [toC.map_zero, ← hUeq]
    exact h
  have hS0 : S ≠ 0 := by
    intro h
    apply hs0
    apply toC.injective
    show toC (A - D) = toC 0
    rw [toC.map_zero]
    change S = 0
    exact h
  have hV : V = t * U := by
    dsimp [t]
    field_simp [hU0]
  have hZ : Z = f * U := by
    dsimp [f]
    field_simp [hU0]
  have hp := p_eq_pm_I_q A B C D hac0 hin hang hratio
  have hp' : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      R / S = (s : ℂ) * Complex.I * (V / U) := by
    rcases hp with hp | hp
    · refine ⟨1, Or.inl rfl, ?_⟩
      simpa [R, S, V, U] using hp
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have hpR := hp
      simp only [R, S, V, U] at hpR ⊢
      calc toC (B - D) / toC (A - D)
          = -(Complex.I * (toC (B - C) / toC (A - C))) := hpR
        _ = ((-1 : ℝ) : ℂ) * Complex.I * (toC (B - C) / toC (A - C)) := by
            push_cast
            ring
  obtain ⟨s, hs_pm, hps⟩ := hp'
  have hs2 : s ^ 2 = 1 := by
    rcases hs_pm with rfl | rfl <;> norm_num
  have hRU : R * U = (s : ℂ) * Complex.I * (V * S) := by
    have h := hps
    field_simp [hS0, hU0] at h
    ring_nf at h ⊢
    exact h
  have hRsub : R = V - Z := by
    dsimp [R, V, Z]
    rw [show B - D = (B - C) - (D - C) by abel, toC.map_sub]
  have hSsub : S = U - Z := by
    dsimp [S, U, Z]
    rw [show A - D = (A - C) - (D - C) by abel, toC.map_sub]
  have htf : t - f = (s : ℂ) * Complex.I * t * (1 - f) := by
    have h := hRU
    rw [hRsub, hSsub] at h
    dsimp [t, f]
    field_simp [hU0]
    ring_nf at h ⊢
    exact h
  have hD : (1 : ℂ) - (s : ℂ) * Complex.I * t ≠ 0 :=
    normalized_denom_ne_zero A B C (U := U) (V := V) (t := t) hUeq hVeq hU0 hV hs2 hBCA
  have hfim : f.im = cross (A - C) (D - C) / ‖U‖ ^ 2 := by
    dsimp [f, Z, U]
    exact im_div_eq_cross_div_normSq (A - C) (D - C)
  have hB1 : f.im ≠ 0 := by
    rw [hfim, hcu]
    exact div_ne_zero (mul_ne_zero (ne_of_gt hβ) hK)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hU0))
  have hden_eq : t.re * f.im - t.im * f.re = cross (B - C) (D - C) / ‖U‖ ^ 2 := by
    rw [← conj_mul_im_eq t f]
    dsimp [t, f]
    exact conj_ratio_mul_ratio_im (A - C) (B - C) (D - C) hU0
  have hden : t.re * f.im - t.im * f.re ≠ 0 := by
    rw [hden_eq, hcv]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hα)) hK)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hU0))
  have hf_formula : f = t * (1 - (s : ℂ) * Complex.I) / (1 - (s : ℂ) * Complex.I * t) :=
    f_eq_formula hD htf
  have he : (s : ℂ) = 1 ∨ (s : ℂ) = -1 := by
    rcases hs_pm with rfl | rfl
    · left; norm_num
    · right; norm_num
  have hnorma : ‖t - 1‖ * ‖f‖ = Real.sqrt 2 * ‖t - f‖ := by
    have h := normalized_a (e := (s : ℂ)) (t := t) he hD
    dsimp only at h
    rwa [← hf_formula] at h
  have ha : dist A B * dist C D = Real.sqrt 2 * (dist A C * dist B D) :=
    part_a_of_norm A B C D hUeq hVeq hZeq hV hZ hnorma
  refine ⟨ha, ?_⟩
  intro O1 O2 hO1 hO2
  exact part_b_of_centers A B C D O1 O2 hUeq hVeq hZeq hU0 hV hZ hs2 hD htf hB1 hden hO1 hO2

end Imo1993P2
