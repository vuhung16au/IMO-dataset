/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2007/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2007P2` -> `Imo2007P2`; `public theorem main`
-> `public theorem imo_2007_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module
public import Mathlib.Analysis.Real.Sqrt

open scoped RealInnerProductSpace

namespace Imo2007P2

/-- Points of the Euclidean plane in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `ABCD` is a nondegenerate parallelogram with its vertices in the given order. -/
@[expose] public def parallelogram (A B C D : Plane) : Prop :=
  A + C = B + D ∧ noncollinear A B C

/-- Four points are concyclic when some circle with positive radius passes
through all four. -/
@[expose] public def concyclic (P Q R S : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O P = r ∧ dist O Q = r ∧ dist O R = r ∧ dist O S = r

/-- `BCED` is a cyclic quadrilateral: the four points are distinct and
concyclic. -/
@[expose] public def cyclicQuad (B C E D : Plane) : Prop :=
  concyclic B C E D ∧
    B ≠ C ∧ B ≠ E ∧ B ≠ D ∧ C ≠ E ∧ C ≠ D ∧ E ≠ D

/-- `F` lies strictly inside the segment `DC`. -/
@[expose] public def strictlyInsideSegment (F D C : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ F = (1 - t) • D + t • C

/-- `G` lies on the line through `B` and `C`. -/
@[expose] public def onLine (B C G : Plane) : Prop :=
  ∃ t : ℝ, G = B + t • (C - B)

/-- `A`, `F`, and `G` are collinear, with `A ≠ F`, so they determine the same
line. -/
@[expose] public def collinearAFG (A F G : Plane) : Prop :=
  A ≠ F ∧ ∃ t : ℝ, G = A + t • (F - A)

/-- The internal bisector ray of `∠ACB` at `C`, written using the sum of the
unit vectors in the directions `CA` and `CB`. -/
@[expose] public noncomputable def internalBisectorRay (A B C X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    X = C + t • ((‖A - C‖)⁻¹ • (A - C) + (‖B - C‖)⁻¹ • (B - C))

/-- The non-oriented angle at the first argument P between the rays PQ and PR
(i.e. the angle normally written `∠QPR`). -/
@[expose] public noncomputable def angleAt (P Q R : Plane) : ℝ :=
  InnerProductGeometry.angle (Q - P) (R - P)

/-- Complete statement of IMO 2007 Problem 2 in the coordinate model of the
Euclidean plane.

`ABCD` is a nondegenerate parallelogram, so in particular `A, B, C, D` are
distinct and `AB ∥ DC`, `AD ∥ BC`. `BCED` is a cyclic quadrilateral with the
four vertices distinct. `F` lies strictly inside segment `DC` and `G` lies on
line `BC`; the line `AFG` (with `A ≠ F`) is the line `ℓ` of the problem. The
length condition is `EF = EG = EC`. The conclusion is that `AF` bisects
`∠DAB`, encoded as `∠DAF = ∠FAB`. Since `F` is inside the parallelogram and
lies on segment `DC`, the ray `AF` is the ray of `ℓ` inside `∠DAB`, so this
angle equality is exactly the bisector statement. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E F G : Plane,
    parallelogram A B C D →
    cyclicQuad B C E D →
    strictlyInsideSegment F D C →
    onLine B C G →
    collinearAFG A F G →
    dist E F = dist E G ∧ dist E G = dist E C →
    angleAt A D F = angleAt A F B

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

private lemma cross_self (U : Plane) : cross U U = 0 := by
  simp only [cross]
  ring

private lemma gram_identity (u v x y : Plane) :
    (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) * ⟪x, y⟫ =
      ⟪v, v⟫ * ⟪x, u⟫ * ⟪y, u⟫
        - ⟪u, v⟫ * (⟪x, u⟫ * ⟪y, v⟫ + ⟪x, v⟫ * ⟪y, u⟫)
        + ⟪u, u⟫ * ⟪x, v⟫ * ⟪y, v⟫ := by
  simp only [inner_eq]
  ring

private lemma lagrange_plane (U V : Plane) :
    ⟪U, U⟫ * ⟪V, V⟫ - ⟪U, V⟫ * ⟪U, V⟫ = (cross U V) ^ 2 := by
  simp only [inner_eq, cross]
  ring

private lemma inner_eq_of_dist_eq {X B C : Plane} (h : dist X B = dist X C) :
    2 * ⟪X - C, B - C⟫ = ‖B - C‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm] at h
  have hsq : ‖X - B‖ ^ 2 = ‖X - C‖ ^ 2 := by rw [h]
  have hXB : X - B = (X - C) - (B - C) := by abel
  rw [hXB, norm_sub_sq_real] at hsq
  linarith

private lemma inner_eq_of_norm_sub_eq {h f c : Plane} (hn : ‖h - f‖ = ‖h - c‖) :
    2 * ⟪h, c - f⟫ = ‖c‖ ^ 2 - ‖f‖ ^ 2 := by
  have hsq : ‖h - f‖ ^ 2 = ‖h - c‖ ^ 2 := by rw [hn]
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq
  have hi : ⟪h, c - f⟫ = ⟪h, c⟫ - ⟪h, f⟫ := by rw [inner_sub_right]
  linarith

set_option maxHeartbeats 1000000 in
public theorem imo_2007_p2 : statement := by
  intro A B C D E F G hpar hcyc hFint hGline hcoll hEFG
  obtain ⟨hpar_eq, hnoncol⟩ := hpar
  have hcrossABC : cross (B - A) (C - A) ≠ 0 := hnoncol
  set u : Plane := B - A with hu
  set v : Plane := D - A with hv
  have hB_eq : B = A + u := by rw [hu]; abel
  have hD_eq : D = A + v := by rw [hv]; abel
  have hC_eq : C = A + (u + v) := by
    have h := hpar_eq
    rw [hB_eq, hD_eq] at h
    have h' : A + C = A + (A + (u + v)) := by
      rw [h]
      abel
    exact add_left_cancel h'
  have hC_sub : C - A = u + v := by rw [hC_eq]; abel
  have hcross_uv : cross u v ≠ 0 := by
    have h : cross u v = cross (B - A) (C - A) := by
      rw [hu, hC_sub]
      simp only [cross, PiLp.add_apply]
      ring
    rwa [h]
  have hu_ne : u ≠ 0 := by
    intro h
    apply hcross_uv
    rw [h]
    simp [cross]
  have hv_ne : v ≠ 0 := by
    intro h
    apply hcross_uv
    rw [h]
    simp [cross]
  set p : ℝ := ⟪u, u⟫ with hp
  set q : ℝ := ⟪v, v⟫ with hq
  set r : ℝ := ⟪u, v⟫ with hr
  have hp_pos : 0 < p := by
    rw [hp, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hu_ne) 2
  have hq_pos : 0 < q := by
    rw [hq, real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hv_ne) 2
  set disc : ℝ := p * q - r ^ 2 with hdisc
  have hdisc_pos : 0 < disc := by
    rw [hdisc, hp, hq, hr]
    rw [show ⟪u, v⟫ ^ 2 = ⟪u, v⟫ * ⟪u, v⟫ from by ring]
    rw [lagrange_plane u v, ← sq_abs]
    exact pow_pos (abs_pos.mpr hcross_uv) 2
  -- Parameterise F on DC
  obtain ⟨t, ht0, ht1, hF_eq⟩ := hFint
  have hF_sub : F - A = t • u + v := by
    rw [hF_eq, hD_eq, hC_eq]
    module
  -- Parameterise G on BC and use collinearity AFG
  obtain ⟨σ, hG_eq⟩ := hGline
  have hCB : C - B = v := by
    have h : C - B = (C - A) - (B - A) := by abel
    rw [h, hC_sub, hu]
    abel
  have hG_sub : G - A = u + σ • v := by
    rw [hG_eq, hCB, hB_eq]
    module
  obtain ⟨hAF, lam, hG_col⟩ := hcoll
  have hG_col' : G - A = lam • (t • u + v) := by
    rw [hG_col, hF_sub]
    abel
  have hEq : u + σ • v = lam • (t • u + v) := by
    rw [← hG_sub, hG_col']
  have hlamt : lam * t = 1 := by
    have h1 : cross (u + σ • v) v = cross (lam • (t • u + v)) v := by rw [hEq]
    simp only [cross_add_left, cross_smul_left, cross_self, mul_zero, add_zero,
      cross_smul_left, cross_add_left, cross_smul_left, cross_self, mul_zero,
      add_zero] at h1
    have h2 : (lam * t) * cross u v = (1 : ℝ) * cross u v := by
      rw [one_mul]
      calc (lam * t) * cross u v = lam * (t * cross u v) := by ring
        _ = cross u v := h1.symm
    exact mul_right_cancel₀ hcross_uv h2
  have hsiglam : σ = lam := by
    have h1 : cross (u + σ • v) u = cross (lam • (t • u + v)) u := by rw [hEq]
    simp only [cross_add_left, cross_smul_left, cross_self, mul_zero, zero_add] at h1
    have hvu : cross v u ≠ 0 := by
      have h : cross v u = -cross u v := by simp only [cross]; ring
      rw [h]
      exact neg_ne_zero.mpr hcross_uv
    exact mul_right_cancel₀ hvu h1
  have hlam : lam = 1 / t := by
    rw [eq_div_iff ht0.ne']
    exact hlamt
  have hσ : σ = 1 / t := by rw [hsiglam, hlam]
  have hG_sub' : G - A = u + (1 / t) • v := by rw [hG_sub, hσ]
  -- Unpack the cyclic quadrilateral and set h = E - A, o = O - A
  obtain ⟨hconcyc, _⟩ := hcyc
  obtain ⟨O, r0, hr0pos, hOB, hOC, hOE, hOD⟩ := hconcyc
  set h : Plane := E - A with hh
  set o : Plane := O - A with ho
  have hOC_vec : O - C = o - (u + v) := by
    have h' : O - C = (O - A) - (C - A) := by abel
    rw [h', ← ho, hC_sub]
  have hBC_vec : B - C = -v := by
    have h' : B - C = (B - A) - (C - A) := by abel
    rw [h', ← hu, hC_sub]
    abel
  have hDC_vec : D - C = -u := by
    have h' : D - C = (D - A) - (C - A) := by abel
    rw [h', ← hv, hC_sub]
    abel
  have hE_C : E - C = h - (u + v) := by rw [hh, ← hC_sub]; abel
  have hE_F : E - F = h - (t • u + v) := by rw [hh, ← hF_sub]; abel
  have hE_G : E - G = h - (u + (1 / t) • v) := by rw [hh, ← hG_sub']; abel
  -- Norm identities
  have hnorm_uv : ‖u + v‖ ^ 2 = p + 2 * r + q := by
    rw [norm_add_sq_real]
    rw [← real_inner_self_eq_norm_sq u, ← hp, ← real_inner_self_eq_norm_sq v, ← hq, ← hr]
  have hnorm_tuv : ‖t • u + v‖ ^ 2 = t ^ 2 * p + 2 * t * r + q := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow]
    rw [← real_inner_self_eq_norm_sq u, ← hp, ← real_inner_self_eq_norm_sq v, ← hq]
    rw [inner_smul_left, ← hr]
    simp only [RCLike.conj_to_real]
    ring
  have htinv_pos : 0 < 1 / t := one_div_pos.mpr ht0
  have hnorm_g : ‖u + (1 / t) • v‖ ^ 2 = p + 2 * (1 / t) * r + (1 / t ^ 2) * q := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos htinv_pos, mul_pow]
    rw [← real_inner_self_eq_norm_sq u, ← hp, ← real_inner_self_eq_norm_sq v, ← hq]
    rw [inner_smul_right, ← hr]
    ring
  -- Equations from EF = EC and EG = EC
  have hEFC : dist E F = dist E C := hEFG.1.trans hEFG.2
  have hEFC_norm : ‖E - F‖ = ‖E - C‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hEFC
    exact hEFC
  have hnorm_ef : ‖h - (t • u + v)‖ = ‖h - (u + v)‖ := by
    rw [← hE_F, ← hE_C]
    exact hEFC_norm
  have hE1raw := inner_eq_of_norm_sub_eq hnorm_ef
  have hcf : (u + v) - (t • u + v) = (1 - t) • u := by module
  rw [hcf, hnorm_uv, hnorm_tuv, inner_smul_right] at hE1raw
  have hE1 : 2 * ⟪h, u⟫ = (t + 1) * p + 2 * r := by
    have hdiff : (p + 2 * r + q) - (t ^ 2 * p + 2 * t * r + q) =
        ((t + 1) * p + 2 * r) * (1 - t) := by ring
    rw [hdiff] at hE1raw
    have h1t : (1 - t) ≠ 0 := by linarith
    have h2 : (2 * ⟪h, u⟫) * (1 - t) = ((t + 1) * p + 2 * r) * (1 - t) := by
      rw [← hE1raw]
      ring
    exact mul_right_cancel₀ h1t h2
  have hEGC : dist E G = dist E C := hEFG.2
  have hEGC_norm : ‖E - G‖ = ‖E - C‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hEGC
    exact hEGC
  have hnorm_eg : ‖h - (u + (1 / t) • v)‖ = ‖h - (u + v)‖ := by
    rw [← hE_G, ← hE_C]
    exact hEGC_norm
  have hE2raw := inner_eq_of_norm_sub_eq hnorm_eg
  have hcg : (u + v) - (u + (1 / t) • v) = (1 - 1 / t) • v := by module
  rw [hcg, hnorm_uv, hnorm_g, inner_smul_right] at hE2raw
  have hE2 : 2 * t * ⟪h, v⟫ = q * (t + 1) + 2 * t * r := by
    have hdiff : (p + 2 * r + q) - (p + 2 * (1 / t) * r + (1 / t ^ 2) * q) =
        (1 - 1 / t) * (2 * r + (1 + 1 / t) * q) := by
      field_simp [ht0.ne']
      ring
    rw [hdiff] at hE2raw
    have h1mt : (1 - 1 / t) ≠ 0 := by
      intro hh1
      have h' : (1 / t) = 1 := by linarith
      field_simp [ht0.ne'] at h'
      linarith
    have h2 : (2 * ⟪h, v⟫) * (1 - 1 / t) = (2 * r + (1 + 1 / t) * q) * (1 - 1 / t) := by
      rw [show (2 * ⟪h, v⟫) * (1 - 1 / t) = 2 * ((1 - 1 / t) * ⟪h, v⟫) by ring]
      rw [hE2raw]
      ring
    have h3 : 2 * ⟪h, v⟫ = 2 * r + (1 + 1 / t) * q := mul_right_cancel₀ h1mt h2
    have h4 : t * (2 * ⟪h, v⟫) = t * (2 * r + (1 + 1 / t) * q) := by rw [h3]
    have h5 : t * (2 * r + (1 + 1 / t) * q) = q * (t + 1) + 2 * t * r := by
      field_simp [ht0.ne']
      ring
    rw [h5] at h4
    have h6 : 2 * t * ⟪h, v⟫ = q * (t + 1) + 2 * t * r := by
      rw [show 2 * t * ⟪h, v⟫ = t * (2 * ⟪h, v⟫) by ring]
      exact h4
    exact h6
  -- Equations from the cyclic quadrilateral
  have hOBc : dist O B = dist O C := by rw [hOB, hOC]
  have hOB_inner := inner_eq_of_dist_eq (X := O) (B := B) (C := C) hOBc
  rw [hOC_vec, hBC_vec] at hOB_inner
  have hOV : 2 * ⟪o, v⟫ = 2 * r + q := by
    have hinner : ⟪o - (u + v), -v⟫ = -⟪o, v⟫ + r + q := by
      simp only [inner_sub_left, inner_neg_right, inner_add_left]
      rw [← hr, ← hq]
      ring
    have hnorm_negv : ‖-v‖ ^ 2 = q := by
      rw [norm_neg, ← real_inner_self_eq_norm_sq v, ← hq]
    rw [hinner, hnorm_negv] at hOB_inner
    linarith
  have hODc : dist O D = dist O C := by rw [hOD, hOC]
  have hOD_inner := inner_eq_of_dist_eq (X := O) (B := D) (C := C) hODc
  rw [hOC_vec, hDC_vec] at hOD_inner
  have hOU : 2 * ⟪o, u⟫ = p + 2 * r := by
    have hinner : ⟪o - (u + v), -u⟫ = -⟪o, u⟫ + p + r := by
      simp only [inner_sub_left, inner_neg_right, inner_add_left]
      rw [← hp, real_inner_comm u v, ← hr]
      ring
    have hnorm_negu : ‖-u‖ ^ 2 = p := by
      rw [norm_neg, ← real_inner_self_eq_norm_sq u, ← hp]
    rw [hinner, hnorm_negu] at hOD_inner
    linarith
  have hOEc : dist O E = dist O C := by rw [hOE, hOC]
  have hOE_inner := inner_eq_of_dist_eq (X := O) (B := E) (C := C) hOEc
  rw [hOC_vec, hE_C] at hOE_inner
  have hoU : ⟪o, u + v⟫ = (p + q) / 2 + 2 * r := by
    have h1 : ⟪o, u⟫ = (p + 2 * r) / 2 := by linarith
    have h2 : ⟪o, v⟫ = (2 * r + q) / 2 := by linarith
    rw [inner_add_right, h1, h2]
    ring
  have hcyc : 2 * ⟪o, h⟫ = ⟪h, h⟫ + 2 * r := by
    rw [norm_sub_sq_real] at hOE_inner
    simp only [inner_sub_left, inner_sub_right] at hOE_inner
    rw [real_inner_comm (u + v) h] at hOE_inner
    rw [real_inner_self_eq_norm_sq (u + v)] at hOE_inner
    rw [hoU, hnorm_uv] at hOE_inner
    rw [← real_inner_self_eq_norm_sq h] at hOE_inner
    linarith
  -- The key algebraic identity
  have hhu : ⟪h, u⟫ = ((t + 1) * p + 2 * r) / 2 := by linarith
  have hhv : ⟪h, v⟫ = r + (1 + 1 / t) * q / 2 := by
    have h := hE2
    field_simp [ht0.ne'] at h ⊢
    linarith
  have hou : ⟪o, u⟫ = (p + 2 * r) / 2 := by linarith
  have hov : ⟪o, v⟫ = (q + 2 * r) / 2 := by linarith
  have hkey : 4 * t ^ 2 * (disc * (2 * ⟪o, h⟫ - ⟪h, h⟫ - 2 * r)) =
      -p * q * (t - 1) * (t + 1) * (p * t ^ 2 - q) := by
    have hg1 := gram_identity u v o h
    have hg2 := gram_identity u v h h
    rw [← hp, ← hq, ← hr, ← hdisc] at hg1 hg2
    have hL : 4 * t ^ 2 * (disc * (2 * ⟪o, h⟫ - ⟪h, h⟫ - 2 * r)) =
        4 * t ^ 2 * (2 * (disc * ⟪o, h⟫) - disc * ⟪h, h⟫ - 2 * r * disc) := by ring
    rw [hL, hg1, hg2, hhu, hhv, hou, hov]
    field_simp [ht0.ne']
    ring
  have hzero : 4 * t ^ 2 * (disc * (2 * ⟪o, h⟫ - ⟪h, h⟫ - 2 * r)) = 0 := by
    rw [hcyc]
    ring
  rw [hzero] at hkey
  have hprod : p * q * (t - 1) * (t + 1) * (p * t ^ 2 - q) = 0 := by linarith [hkey]
  have ht1ne : t - 1 ≠ 0 := by linarith
  have ht1p : t + 1 ≠ 0 := by linarith
  have hpq : p * q ≠ 0 := mul_ne_zero hp_pos.ne' hq_pos.ne'
  have h123 : p * q * (t - 1) ≠ 0 := mul_ne_zero hpq ht1ne
  have hfac : p * q * (t - 1) * (t + 1) ≠ 0 := mul_ne_zero h123 ht1p
  have hlast : p * t ^ 2 - q = 0 := (mul_eq_zero.mp hprod).resolve_left hfac
  have hpt2 : p * t ^ 2 = q := by linarith [hlast]
  -- From p t^2 = q, deduce the angle equality
  have hq_tp : q = t ^ 2 * p := by linarith [hpt2]
  have hY_ne : t • u + v ≠ 0 := by
    intro hY
    apply hcross_uv
    have hc : cross u (t • u + v) = cross u v := by
      rw [cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add]
    rw [hY] at hc
    simpa [cross] using hc.symm
  have hnv : ‖v‖ = t * ‖u‖ := by
    have hsq : ‖v‖ ^ 2 = (t * ‖u‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq v, ← real_inner_self_eq_norm_sq u, ← hq, ← hp]
      exact hq_tp
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ = Real.sqrt ((t * ‖u‖) ^ 2) := by rw [hsq]
      _ = t * ‖u‖ := Real.sqrt_sq (mul_nonneg ht0.le (norm_nonneg u))
  have hinner_v : ⟪v, t • u + v⟫ = t * r + q := by
    rw [inner_add_right, inner_smul_right, real_inner_comm u v, ← hr, ← hq]
  have hinner_u : ⟪t • u + v, u⟫ = t * p + r := by
    rw [inner_add_left, inner_smul_left, real_inner_comm u v, ← hp, ← hr]
    simp only [RCLike.conj_to_real]
  have hinner_rel : ⟪v, t • u + v⟫ = t * ⟪t • u + v, u⟫ := by
    rw [hinner_v, hinner_u, hq_tp]
    ring
  have hY_norm_ne : ‖t • u + v‖ ≠ 0 := norm_ne_zero_iff.mpr hY_ne
  have hu_norm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu_ne
  have hratio : ⟪v, t • u + v⟫ / (‖v‖ * ‖t • u + v‖) =
      ⟪t • u + v, u⟫ / (‖t • u + v‖ * ‖u‖) := by
    rw [hnv, hinner_rel]
    field_simp [hY_norm_ne, hu_norm_ne, ht0.ne']
  have hDA : D - A = v := by rw [hD_eq]; abel
  have hBA : B - A = u := hu.symm
  unfold angleAt
  rw [hDA, hF_sub, hBA]
  unfold InnerProductGeometry.angle
  rw [hratio]

end Imo2007P2
