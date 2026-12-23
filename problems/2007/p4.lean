/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2007/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2007P4` -> `Imo2007P4`; `public theorem main`
-> `public theorem imo_2007_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

open scoped RealInnerProductSpace

namespace Imo2007P4

/-- Points of the Euclidean plane in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- `X` lies on the circumcircle of the nondegenerate triangle `ABC`. -/
@[expose] public def onCircumcircle (A B C X : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r ∧ dist O X = r

/-- The internal bisector ray of `∠ACB` at `C`, written using the sum of the
unit vectors in the directions `CA` and `CB`. -/
@[expose] public noncomputable def internalBisectorRay (A B C X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    X = C + t • ((‖A - C‖)⁻¹ • (A - C) + (‖B - C‖)⁻¹ • (B - C))

/-- The area of triangle `XYZ`, with the usual planar cross product. -/
@[expose] public noncomputable def area (X Y Z : Plane) : ℝ :=
  |cross (Y - X) (Z - X)| / 2

/-- Complete statement of IMO 2007 Problem 4 in the coordinate model of the
Euclidean plane.

`ABC` is a nondegenerate triangle. `R`, `P`, and `Q` lie on the internal angle
bisector ray of `∠BCA` at `C`: `R` is the second intersection of that ray with
the circumcircle of `ABC` (`R ≠ C` and `R` is on the circumcircle), `P` lies on
the perpendicular bisector of `BC` (`dist P B = dist P C`), and `Q` lies on
the perpendicular bisector of `AC` (`dist Q A = dist Q C`). `K` and `L` are
the midpoints of `BC` and `AC`, respectively. The conclusion is that the
triangles `RPK` and `RQL` have the same area. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C R P Q K L : Plane,
    noncollinear A B C →
    R ≠ C →
    onCircumcircle A B C R →
    internalBisectorRay A B C R →
    internalBisectorRay A B C P →
    dist P B = dist P C →
    internalBisectorRay A B C Q →
    dist Q A = dist Q C →
    K = midpoint B C →
    L = midpoint A C →
    area R P K = area R Q L

private lemma inner_eq (U V : Plane) : ⟪U, V⟫ = U 0 * V 0 + U 1 * V 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma cross_add_left (U V W : Plane) :
    cross (U + V) W = cross U W + cross V W := by
  simp only [cross, PiLp.add_apply]
  ring

private lemma cross_add_right (U V W : Plane) :
    cross U (V + W) = cross U V + cross U W := by
  simp only [cross, PiLp.add_apply]
  ring

private lemma cross_smul_left (c : ℝ) (U V : Plane) :
    cross (c • U) V = c * cross U V := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_smul_right (c : ℝ) (U V : Plane) :
    cross U (c • V) = c * cross U V := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_neg_right (U V : Plane) : cross U (-V) = - cross U V := by
  simp only [cross, PiLp.neg_apply]
  ring

private lemma cross_sub_right (U V W : Plane) :
    cross U (V - W) = cross U V - cross U W := by
  rw [sub_eq_add_neg, cross_add_right, cross_neg_right, sub_eq_add_neg]

private lemma inner_smul_smul (r s : ℝ) (X Y : Plane) :
    ⟪r • X, s • Y⟫ = r * s * ⟪X, Y⟫ := by
  rw [inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  ring

private lemma inner_eq_of_dist_eq {X B C : Plane} (h : dist X B = dist X C) :
    2 * ⟪X - C, B - C⟫ = ‖B - C‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm] at h
  have hsq : ‖X - B‖ ^ 2 = ‖X - C‖ ^ 2 := by rw [h]
  have hXB : X - B = (X - C) - (B - C) := by abel
  rw [hXB, norm_sub_sq_real] at hsq
  linarith

private lemma cross_w1_u {u v : Plane} : cross (u + v) u = - cross u v := by
  simp only [cross, PiLp.add_apply]
  ring

private lemma cross_w1_v {u v : Plane} : cross (u + v) v = cross u v := by
  simp only [cross, PiLp.add_apply]
  ring

public theorem imo_2007_p4 : statement := by
  intro A B C R P Q K L hnoncol hRC hcirc hR hP hPB hQ hQA hK hL
  -- Basic non-degeneracy
  have hA_ne_C : A ≠ C := by
    intro h
    apply hnoncol
    simp [h, cross]
  have hB_ne_C : B ≠ C := by
    intro h
    apply hnoncol
    rw [h]
    simp only [cross, PiLp.sub_apply]
    ring
  set a : Plane := A - C with ha
  set b : Plane := B - C with hb
  have ha_ne : a ≠ 0 := by
    intro h
    apply hA_ne_C
    rw [ha] at h
    exact sub_eq_zero.mp h
  have hb_ne : b ≠ 0 := by
    intro h
    apply hB_ne_C
    rw [hb] at h
    exact sub_eq_zero.mp h
  set p : ℝ := ‖a‖ with hp
  set q : ℝ := ‖b‖ with hq
  have hp_pos : 0 < p := by rw [hp]; exact norm_pos_iff.mpr ha_ne
  have hq_pos : 0 < q := by rw [hq]; exact norm_pos_iff.mpr hb_ne
  set u : Plane := p⁻¹ • a with hu
  set v : Plane := q⁻¹ • b with hv
  have hu_norm : ‖u‖ = 1 := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos]
    have hpa : ‖a‖ = p := hp.symm
    rw [hpa, inv_mul_cancel₀ hp_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq_pos]
    have hpb : ‖b‖ = q := hq.symm
    rw [hpb, inv_mul_cancel₀ hq_pos.ne']
  have hu_self : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu_norm]
    norm_num
  have hv_self : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv_norm]
    norm_num
  have hcross_ab : cross a b ≠ 0 := by
    have h : cross a b = cross (B - A) (C - A) := by
      simp only [a, b, cross, PiLp.sub_apply]
      ring
    rwa [h]
  have hcross_uv : cross u v = (p⁻¹ * q⁻¹) * cross a b := by
    rw [hu, hv]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcross_uv_ne : cross u v ≠ 0 := by
    rw [hcross_uv]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hp_pos.ne') (inv_ne_zero hq_pos.ne')) hcross_ab
  -- Affine forms of A, B, K, L
  have hA_eq : A = C + p • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul, ha]
    abel
  have hB_eq : B = C + q • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul, hb]
    abel
  have hK_eq : K = C + (q / 2) • v := by
    rw [hK, midpoint, hB_eq]
    module
  have hL_eq : L = C + (p / 2) • u := by
    rw [hL, midpoint, hA_eq]
    module
  -- The bisector direction w1 = u + v
  set w1 : Plane := u + v with hw1
  have hw1_cross_u : cross w1 u = -cross u v := by
    rw [hw1]; exact cross_w1_u
  have hw1_cross_v : cross w1 v = cross u v := by
    rw [hw1]; exact cross_w1_v
  have hw1_cross_w1 : cross w1 w1 = 0 := by
    simp only [cross]; ring
  have hw1_ne : w1 ≠ 0 := by
    intro h
    have h0 : cross u w1 = 0 := by rw [h]; simp [cross]
    have hcw : cross u w1 = cross u v := by
      rw [hw1]; simp only [cross, PiLp.add_apply]; ring
    rw [hcw] at h0
    exact hcross_uv_ne h0
  -- C2 = 1 + <u,v>
  set C2 : ℝ := 1 + ⟪u, v⟫ with hC2
  have hC2u : ⟪w1, u⟫ = C2 := by
    rw [hw1, hC2]
    simp only [inner_add_left, hu_self, real_inner_comm u v]
  have hC2v : ⟪w1, v⟫ = C2 := by
    rw [hw1, hC2]
    simp only [inner_add_left, hv_self]
    ring
  have hw1_self : ⟪w1, w1⟫ = 2 * C2 := by
    rw [hw1, hC2]
    simp only [inner_add_left, inner_add_right, hu_self, hv_self, real_inner_comm u v]
    ring
  have hw1_norm_sq : ‖w1‖ ^ 2 = 2 * C2 := by
    rw [← real_inner_self_eq_norm_sq, hw1_self]
  have hC2pos : 0 < C2 := by
    have hpos : 0 < ‖w1‖ ^ 2 := by
      have : 0 < ‖w1‖ := norm_pos_iff.mpr hw1_ne
      positivity
    rw [hw1_norm_sq] at hpos
    linarith
  -- Parameters along the bisector ray
  obtain ⟨tR, htRpos, hR'⟩ := hR
  have hR_eq : R = C + tR • w1 := by
    simpa only [w1, hu, hv, ha, hb, hp, hq] using hR'
  obtain ⟨tP, htPpos, hP'⟩ := hP
  have hP_eq : P = C + tP • w1 := by
    simpa only [w1, hu, hv, ha, hb, hp, hq] using hP'
  obtain ⟨tQ, htQpos, hQ'⟩ := hQ
  have hQ_eq : Q = C + tQ • w1 := by
    simpa only [w1, hu, hv, ha, hb, hp, hq] using hQ'
  -- Difference vectors
  have hAC_eq : A - C = p • u := by rw [hA_eq]; module
  have hBC_eq : B - C = q • v := by rw [hB_eq]; module
  have hPC_eq : P - C = tP • w1 := by rw [hP_eq]; module
  have hQC_eq : Q - C = tQ • w1 := by rw [hQ_eq]; module
  have hRC_eq : R - C = tR • w1 := by rw [hR_eq]; module
  have hAC_norm : ‖A - C‖ ^ 2 = p ^ 2 := by
    rw [hAC_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos, hu_norm]
    ring
  have hBC_norm : ‖B - C‖ ^ 2 = q ^ 2 := by
    rw [hBC_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hq_pos, hv_norm]
    ring
  have hqv_norm : ‖q • v‖ ^ 2 = q ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq_pos, hv_norm]
    ring
  have hpu_norm : ‖p • u‖ ^ 2 = p ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp_pos, hu_norm]
    ring
  -- P, Q parameter values from the distance conditions
  have hP_inner := inner_eq_of_dist_eq (X := P) (B := B) (C := C) hPB
  rw [hPC_eq, hBC_eq, hqv_norm, inner_smul_smul, hC2v] at hP_inner
  have htP_eq : 2 * tP * C2 = q := by
    have hqne : q ≠ 0 := hq_pos.ne'
    have h : q * (2 * tP * C2) = q * q := by
      calc q * (2 * tP * C2) = 2 * (tP * q * C2) := by ring
        _ = q ^ 2 := hP_inner
        _ = q * q := by ring
    exact mul_left_cancel₀ hqne h
  have hQ_inner := inner_eq_of_dist_eq (X := Q) (B := A) (C := C) hQA
  rw [hQC_eq, hAC_eq, hpu_norm, inner_smul_smul, hC2u] at hQ_inner
  have htQ_eq : 2 * tQ * C2 = p := by
    have hpne : p ≠ 0 := hp_pos.ne'
    have h : p * (2 * tQ * C2) = p * p := by
      calc p * (2 * tQ * C2) = 2 * (tQ * p * C2) := by ring
        _ = p ^ 2 := hQ_inner
        _ = p * p := by ring
    exact mul_left_cancel₀ hpne h
  -- Circumcircle: O, and the equations for o = O - C
  obtain ⟨O, r0, hr0pos, hOA, hOB, hOC, hOR⟩ := hcirc
  set o : Plane := O - C with ho
  have hOA_dist : dist O A = dist O C := by rw [hOA, hOC]
  have hOB_dist : dist O B = dist O C := by rw [hOB, hOC]
  have hOR_dist : dist O R = dist O C := by rw [hOR, hOC]
  have hOA_inner := inner_eq_of_dist_eq (X := O) (B := A) (C := C) hOA_dist
  rw [← ho, hAC_eq, hpu_norm, inner_smul_right] at hOA_inner
  have ho_u : ⟪o, u⟫ = p / 2 := by
    have hpne : p ≠ 0 := hp_pos.ne'
    have h : p * (2 * ⟪o, u⟫) = p * p := by
      calc p * (2 * ⟪o, u⟫) = 2 * (p * ⟪o, u⟫) := by ring
        _ = p ^ 2 := hOA_inner
        _ = p * p := by ring
    have h' : 2 * ⟪o, u⟫ = p := mul_left_cancel₀ hpne h
    linarith
  have hOB_inner := inner_eq_of_dist_eq (X := O) (B := B) (C := C) hOB_dist
  rw [← ho, hBC_eq, hqv_norm, inner_smul_right] at hOB_inner
  have ho_v : ⟪o, v⟫ = q / 2 := by
    have hqne : q ≠ 0 := hq_pos.ne'
    have h : q * (2 * ⟪o, v⟫) = q * q := by
      calc q * (2 * ⟪o, v⟫) = 2 * (q * ⟪o, v⟫) := by ring
        _ = q ^ 2 := hOB_inner
        _ = q * q := by ring
    have h' : 2 * ⟪o, v⟫ = q := mul_left_cancel₀ hqne h
    linarith
  have ho_w1 : ⟪o, w1⟫ = (p + q) / 2 := by
    rw [hw1, inner_add_right, ho_u, ho_v]
    ring
  have hOR_inner := inner_eq_of_dist_eq (X := O) (B := R) (C := C) hOR_dist
  have htw_norm_sq : ‖tR • w1‖ ^ 2 = tR ^ 2 * (2 * C2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos htRpos, mul_pow, hw1_norm_sq]
  rw [← ho, hRC_eq, htw_norm_sq, inner_smul_right, ho_w1] at hOR_inner
  have htR_eq : 2 * tR * C2 = p + q := by
    have htRne : tR ≠ 0 := htRpos.ne'
    have hcancel : tR * (p + q) = tR * (tR * (2 * C2)) := by
      calc tR * (p + q) = 2 * (tR * ((p + q) / 2)) := by ring
        _ = tR ^ 2 * (2 * C2) := hOR_inner
        _ = tR * (tR * (2 * C2)) := by ring
    have h' : p + q = tR * (2 * C2) := mul_left_cancel₀ htRne hcancel
    linarith
  -- WLOG-free setup complete; now the cross-product computation
  have hPR : P - R = (tP - tR) • w1 := by rw [hP_eq, hR_eq]; module
  have hKR : K - R = (q / 2) • v - tR • w1 := by rw [hK_eq, hR_eq]; module
  have hQR : Q - R = (tQ - tR) • w1 := by rw [hQ_eq, hR_eq]; module
  have hLR : L - R = (p / 2) • u - tR • w1 := by rw [hL_eq, hR_eq]; module
  have hcross_RPK : cross (P - R) (K - R) = (tP - tR) * (q / 2) * cross w1 v := by
    rw [hPR, hKR]
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcross_RQL : cross (Q - R) (L - R) = (tQ - tR) * (p / 2) * cross w1 u := by
    rw [hQR, hLR]
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hkey : (tP - tR) * q = (tQ - tR) * p := by
    have hden : 2 * C2 ≠ 0 := by linarith [hC2pos]
    have h1 : (tP - tR) * (2 * C2) = -p := by linarith
    have h2 : (tQ - tR) * (2 * C2) = -q := by linarith
    have h3 : ((tP - tR) * q - (tQ - tR) * p) * (2 * C2) = 0 := by
      calc ((tP - tR) * q - (tQ - tR) * p) * (2 * C2)
          = q * ((tP - tR) * (2 * C2)) - p * ((tQ - tR) * (2 * C2)) := by ring
        _ = q * (-p) - p * (-q) := by rw [h1, h2]
        _ = 0 := by ring
    have h4 : (tP - tR) * q - (tQ - tR) * p = 0 :=
      (mul_eq_zero.mp h3).resolve_right hden
    linarith
  have hcross_RQL_neg : cross (Q - R) (L - R) = - cross (P - R) (K - R) := by
    rw [hcross_RQL, hcross_RPK, hw1_cross_u, hw1_cross_v]
    have h1 : (tQ - tR) * p = (tP - tR) * q := by linarith [hkey]
    calc (tQ - tR) * (p / 2) * (-cross u v)
        = -(((tQ - tR) * p) / 2 * cross u v) := by ring
      _ = -(((tP - tR) * q) / 2 * cross u v) := by rw [h1]
      _ = -((tP - tR) * (q / 2) * cross u v) := by ring
  have harea : area R P K = area R Q L := by
    unfold area
    rw [hcross_RQL_neg, abs_neg]
  exact harea

end Imo2007P4
