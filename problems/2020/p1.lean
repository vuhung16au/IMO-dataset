/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2020/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2020P1` -> `Imo2020P1`; `public theorem main`
-> `public theorem imo_2020_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

namespace Imo2020P1

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `ABCD` is a strictly convex quadrilateral in the cyclic order `A,B,C,D`:
all four consecutive turns have the same (positive) orientation. -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  0 < cross (B - A) (C - B) ∧
  0 < cross (C - B) (D - C) ∧
  0 < cross (D - C) (A - D) ∧
  0 < cross (A - D) (B - A)

/-- `P` is in the strict interior of the convex quadrilateral `ABCD` oriented
counterclockwise, i.e. it lies strictly to the left of each directed side. -/
@[expose] public def inConvexInterior (P A B C D : Plane) : Prop :=
  0 < cross (B - A) (P - A) ∧
  0 < cross (C - B) (P - B) ∧
  0 < cross (D - C) (P - C) ∧
  0 < cross (A - D) (P - D)

/-- The non-oriented angle `∠UVW`, with vertex at `V`. -/
@[expose] public noncomputable def angleAt (V U W : Plane) : ℝ :=
  InnerProductGeometry.angle (U - V) (W - V)

/-- The direction of the internal bisector of `∠UVW`: the sum of the unit
vectors along `VU` and `VW`. -/
@[expose] public noncomputable def bisectorDir (V U W : Plane) : Plane :=
  (1 / ‖U - V‖) • (U - V) + (1 / ‖W - V‖) • (W - V)

/-- `X` lies on the (supporting) line of the internal bisector of `∠UVW`. -/
@[expose] public noncomputable def onInternalBisector
    (V U W X : Plane) : Prop :=
  ∃ t : ℝ, X = V + t • bisectorDir V U W

/-- Complete statement of IMO 2020 Problem 1.

The plane is `ℝ²` with its usual Euclidean metric; angles are the non-oriented
angles of Mathlib. The four vertices are in the cyclic order `A,B,C,D`, the
quadrilateral is strictly convex, and `P` is strictly inside it. The two ratio
equalities are encoded with independent positive scales `x` and `y`, because
the notation `∠PAD : ∠PBA : ∠DPA = 1 : 2 : 3 = ∠CBP : ∠BAP : ∠BPC` fixes the
proportions within each triple but does not require the two triples to share a
common scale. The conclusion says that the supporting line of the internal
bisector of `∠ADP`, the supporting line of the internal bisector of `∠PCB`, and
the perpendicular bisector of `AB` (the locus `dist X A = dist X B`) meet in a
common point `X`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D P : Plane,
    convexQuadrilateral A B C D →
    inConvexInterior P A B C D →
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      angleAt A P D = x ∧
      angleAt B P A = 2 * x ∧
      angleAt P D A = 3 * x ∧
      angleAt B C P = y ∧
      angleAt A B P = 2 * y ∧
      angleAt P B C = 3 * y) →
    ∃ X : Plane,
      dist X A = dist X B ∧
      onInternalBisector D A P X ∧
      onInternalBisector C P B X

private lemma inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma cross_sq_add_inner_sq (u v : Plane) :
    cross u v ^ 2 + inner ℝ u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [cross, inner_plane, norm_sq_plane]
  ring

private lemma norm_pos_of_cross_pos {u v : Plane} (h : 0 < cross u v) :
    0 < ‖u‖ ∧ 0 < ‖v‖ := by
  have hu : u ≠ 0 := by
    intro hu0
    rw [hu0] at h
    simp [cross] at h
  have hv : v ≠ 0 := by
    intro hv0
    rw [hv0] at h
    simp [cross] at h
  exact ⟨norm_pos_iff.mpr hu, norm_pos_iff.mpr hv⟩

private lemma sin_angle_of_cross_pos {u v : Plane} (h : 0 < cross u v) :
    Real.sin (InnerProductGeometry.angle u v) = cross u v / (‖u‖ * ‖v‖) := by
  obtain ⟨hu, hv⟩ := norm_pos_of_cross_pos h
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      (cross u v / (‖u‖ * ‖v‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    rw [InnerProductGeometry.cos_angle] at h1
    have h2 := cross_sq_add_inner_sq u v
    field_simp [hden.ne'] at h1 ⊢
    linarith
  have hrhs : 0 ≤ cross u v / (‖u‖ * ‖v‖) := div_nonneg h.le hden.le
  nlinarith

private lemma cross_rot_identity (u v w : Plane) :
    ‖v‖ ^ 2 * inner ℝ w u = inner ℝ w v * inner ℝ v u + cross v w * cross v u := by
  simp only [norm_sq_plane, inner_plane, cross]
  ring

private lemma cross_expand (z w u : Plane) :
    ‖u‖ ^ 2 * cross z w = inner ℝ z u * cross u w + cross z u * inner ℝ w u := by
  simp only [norm_sq_plane, inner_plane, cross]
  ring

private lemma exists_circumcenter (A B P : Plane) (h : 0 < cross (B - A) (P - A)) :
    ∃ O : Plane, dist O A = dist O B ∧ dist O A = dist O P := by
  set u : Plane := B - A
  set v : Plane := P - A
  set d : ℝ := cross u v
  set a : ℝ := ‖u‖ ^ 2 / 2
  set b : ℝ := ‖v‖ ^ 2 / 2
  set w : Plane := !₂[(a * v 1 - b * u 1) / d, (u 0 * b - v 0 * a) / d]
  refine ⟨A + w, ?_, ?_⟩
  · have hwu : 2 * inner ℝ w u = ‖u‖ ^ 2 := by
      have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := h.ne'
      simp only [inner_plane, w, a, b, d, cross, norm_sq_plane]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hd]
      ring
    have hsq : ‖A + w - A‖ ^ 2 = ‖A + w - B‖ ^ 2 := by
      have h1 : A + w - A = w := by abel
      have h2 : A + w - B = w - u := by simp [u]; abel
      rw [h1, h2]
      simp only [norm_sq_plane]
      have hwu' : 2 * (w 0 * u 0 + w 1 * u 1) = u 0 ^ 2 + u 1 ^ 2 := by
        simpa [inner_plane, norm_sq_plane] using hwu
      have : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 =
          w 0 ^ 2 + w 1 ^ 2 - 2 * (w 0 * u 0 + w 1 * u 1) + (u 0 ^ 2 + u 1 ^ 2) := by ring
      simp only [PiLp.sub_apply]
      linarith
    have hd1 : 0 ≤ dist (A + w) A := dist_nonneg
    have hd2 : 0 ≤ dist (A + w) B := dist_nonneg
    simp only [dist_eq_norm] at hd1 hd2 ⊢
    nlinarith
  · have hwv : 2 * inner ℝ w v = ‖v‖ ^ 2 := by
      have hd : u 0 * v 1 - u 1 * v 0 ≠ 0 := h.ne'
      simp only [inner_plane, w, a, b, d, cross, norm_sq_plane]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hd]
      ring
    have hsq : ‖A + w - A‖ ^ 2 = ‖A + w - P‖ ^ 2 := by
      have h1 : A + w - A = w := by abel
      have h2 : A + w - P = w - v := by simp [v]; abel
      rw [h1, h2]
      simp only [norm_sq_plane]
      have hwv' : 2 * (w 0 * v 0 + w 1 * v 1) = v 0 ^ 2 + v 1 ^ 2 := by
        simpa [inner_plane, norm_sq_plane] using hwv
      have : (w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2 =
          w 0 ^ 2 + w 1 ^ 2 - 2 * (w 0 * v 0 + w 1 * v 1) + (v 0 ^ 2 + v 1 ^ 2) := by ring
      simp only [PiLp.sub_apply]
      linarith
    have hd1 : 0 ≤ dist (A + w) A := dist_nonneg
    have hd2 : 0 ≤ dist (A + w) P := dist_nonneg
    simp only [dist_eq_norm] at hd1 hd2 ⊢
    nlinarith

private lemma triangle_angle_sum_pi (A P D : Plane) (h : 0 < cross (A - D) (P - D)) :
    angleAt D A P + angleAt A P D + angleAt P D A = Real.pi := by
  set u := P - A
  set v := D - A
  set w := D - P
  have h1 : cross (P - A) (D - A) = cross (A - D) (P - D) := by
    simp only [cross, PiLp.sub_apply]; ring
  have h2 : cross (D - P) (A - P) = cross (A - D) (P - D) := by
    simp only [cross, PiLp.sub_apply]; ring
  have hc1 : 0 < cross (P - A) (D - A) := h1.symm ▸ h
  have hc2 : 0 < cross (D - P) (A - P) := h2.symm ▸ h
  obtain ⟨hDA, hDP⟩ := norm_pos_of_cross_pos h
  obtain ⟨hPA, _⟩ := norm_pos_of_cross_pos hc1
  have hAD_eq : ‖A - D‖ = ‖v‖ := by
    have : A - D = -v := by simp [v]
    rw [this, norm_neg]
  have hPD_eq : ‖P - D‖ = ‖w‖ := by
    have : P - D = -w := by simp [w]
    rw [this, norm_neg]
  have hAP_eq : ‖A - P‖ = ‖u‖ := by
    have : A - P = -u := by simp [u]
    rw [this, norm_neg]
  set α := angleAt D A P
  set β := angleAt A P D
  set γ := angleAt P D A
  have hsinα : Real.sin α = cross (A - D) (P - D) / (‖A - D‖ * ‖P - D‖) :=
    sin_angle_of_cross_pos h
  have hsinβ : Real.sin β = cross (P - A) (D - A) / (‖P - A‖ * ‖D - A‖) :=
    sin_angle_of_cross_pos hc1
  have hsinγ : Real.sin γ = cross (D - P) (A - P) / (‖D - P‖ * ‖A - P‖) :=
    sin_angle_of_cross_pos hc2
  have hsin_bg : Real.sin (β + γ) = Real.sin α := by
    rw [Real.sin_add, hsinβ, hsinγ, hsinα]
    dsimp only [α, β, γ, angleAt]
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    rw [h1, h2]
    have hinner : inner ℝ (D - P) (A - P) + inner ℝ (P - A) (D - A) = ‖P - A‖ ^ 2 := by
      simp only [inner_plane, norm_sq_plane, PiLp.sub_apply]; ring
    have hAP_norm : ‖A - P‖ = ‖P - A‖ := norm_sub_rev A P
    have hDA_norm : ‖D - A‖ = ‖A - D‖ := norm_sub_rev D A
    have hDP_norm : ‖D - P‖ = ‖P - D‖ := norm_sub_rev D P
    rw [hAP_norm, hDA_norm, hDP_norm]
    field_simp [hPA.ne', hDA.ne', hDP.ne']
    linarith [hinner]
  have hsin_bg_pos : 0 < Real.sin (β + γ) := by
    rw [hsin_bg, hsinα]
    exact div_pos h (mul_pos hDA hDP)
  have hβ0 : 0 < β := by
    by_contra hle
    have hβ_eq : β = 0 := le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg _ _)
    rw [hβ_eq, Real.sin_zero] at hsinβ
    have : 0 < cross (P - A) (D - A) / (‖P - A‖ * ‖D - A‖) := by
      exact div_pos hc1 (mul_pos hPA (norm_sub_rev D A ▸ hDA))
    linarith
  have hγ0 : 0 < γ := by
    by_contra hle
    have hγ_eq : γ = 0 := le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg _ _)
    rw [hγ_eq, Real.sin_zero] at hsinγ
    have : 0 < cross (D - P) (A - P) / (‖D - P‖ * ‖A - P‖) := by
      exact div_pos hc2 (mul_pos (norm_sub_rev D P ▸ hDP) (norm_sub_rev A P ▸ hPA))
    linarith
  have hβ_pi : β ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hγ_pi : γ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hbg_lt_pi : β + γ < Real.pi := by
    by_contra hge
    have hge' : Real.pi ≤ β + γ := not_lt.mp hge
    have hsub_nn : 0 ≤ β + γ - Real.pi := by linarith
    have hsub_le : β + γ - Real.pi ≤ Real.pi := by linarith
    have hsin_sub : 0 ≤ Real.sin (β + γ - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hsub_nn hsub_le
    rw [Real.sin_sub_pi] at hsin_sub
    linarith
  have hcos_bg : Real.cos (β + γ) = Real.cos (Real.pi - α) := by
    rw [Real.cos_add, Real.cos_pi_sub, hsinβ, hsinγ]
    dsimp only [α, β, γ, angleAt]
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
      InnerProductGeometry.cos_angle]
    rw [h1, h2]
    have hAP_norm : ‖A - P‖ = ‖P - A‖ := norm_sub_rev A P
    have hDA_norm : ‖D - A‖ = ‖A - D‖ := norm_sub_rev D A
    have hDP_norm : ‖D - P‖ = ‖P - D‖ := norm_sub_rev D P
    rw [hAP_norm, hDA_norm, hDP_norm]
    have hsq : cross (A - D) (P - D) ^ 2 =
        ‖P - A‖ ^ 2 * ‖A - D‖ ^ 2 - inner ℝ (P - A) (D - A) ^ 2 := by
      have := cross_sq_add_inner_sq (P - A) (D - A)
      rw [h1, hDA_norm] at this
      linarith
    have hid : inner ℝ (P - A) (D - A) * inner ℝ (D - P) (A - P) -
        (‖P - A‖ ^ 2 * ‖A - D‖ ^ 2 - inner ℝ (P - A) (D - A) ^ 2) =
        -(‖P - A‖ ^ 2 * inner ℝ (A - D) (P - D)) := by
      simp only [inner_plane, norm_sq_plane, PiLp.sub_apply]; ring
    field_simp [hPA.ne', hDA.ne', hDP.ne']
    nlinarith [hsq, hid]
  have hbg_mem : β + γ ∈ Set.Icc 0 Real.pi := ⟨by linarith, hbg_lt_pi.le⟩
  have hpa_mem : Real.pi - α ∈ Set.Icc 0 Real.pi :=
    ⟨sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _),
     sub_le_self _ (InnerProductGeometry.angle_nonneg _ _)⟩
  have heq := Real.injOn_cos hbg_mem hpa_mem hcos_bg
  linarith

private lemma onInternalBisector_of_cross_eq_zero {V U W X : Plane}
    (hb : bisectorDir V U W ≠ 0) (hc : cross (bisectorDir V U W) (X - V) = 0) :
    onInternalBisector V U W X := by
  let b := bisectorDir V U W
  refine ⟨inner ℝ (X - V) b / ‖b‖ ^ 2, ?_⟩
  have hb_norm : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hns : b 0 ^ 2 + b 1 ^ 2 ≠ 0 := by simpa [norm_sq_plane] using hb_norm
  have hc' : b 0 * (X.ofLp 1 - V.ofLp 1) - b 1 * (X.ofLp 0 - V.ofLp 0) = 0 := by
    simpa [cross, b, PiLp.sub_apply] using hc
  ext i
  fin_cases i
  · change X 0 = V 0 + (inner ℝ (X - V) b / ‖b‖ ^ 2) * b 0
    simp only [inner_plane, norm_sq_plane, PiLp.sub_apply]
    field_simp [hns]
    linear_combination -(b 1) * hc'
  · change X 1 = V 1 + (inner ℝ (X - V) b / ‖b‖ ^ 2) * b 1
    simp only [inner_plane, norm_sq_plane, PiLp.sub_apply]
    field_simp [hns]
    linear_combination b 0 * hc'

private lemma circumcenter_on_bisector
    (A P D B O : Plane) (x : ℝ)
    (hx0 : 0 < x)
    (hAPB : 0 < cross (B - A) (P - A))
    (hADP : 0 < cross (A - D) (P - D))
    (hOA : dist O A = dist O B)
    (hOP : dist O A = dist O P)
    (hA : angleAt A P D = x)
    (hB : angleAt B P A = 2 * x)
    (hP : angleAt P D A = 3 * x) :
    onInternalBisector D A P O := by
  have hsum : angleAt D A P + angleAt A P D + angleAt P D A = Real.pi :=
    triangle_angle_sum_pi A P D hADP
  rw [hA, hP] at hsum
  have hα_pos : 0 < angleAt D A P := by
    by_contra hle
    have hα0 : angleAt D A P = 0 :=
      le_antisymm (not_lt.mp hle) (InnerProductGeometry.angle_nonneg _ _)
    have hsin := sin_angle_of_cross_pos hADP
    rw [angleAt] at hα0
    rw [hα0, Real.sin_zero] at hsin
    obtain ⟨hDA, hDP⟩ := norm_pos_of_cross_pos hADP
    have : 0 < cross (A - D) (P - D) / (‖A - D‖ * ‖P - D‖) := div_pos hADP (mul_pos hDA hDP)
    linarith
  have h4x_lt : 4 * x < Real.pi := by linarith
  have h2x_pos : 0 < 2 * x := by linarith
  have h2x_lt : 2 * x < Real.pi := by linarith
  have hsin2x_pos : 0 < Real.sin (2 * x) := Real.sin_pos_of_pos_of_lt_pi h2x_pos h2x_lt
  set u := P - A
  set v := B - A
  have hu_pos : 0 < ‖u‖ := (norm_pos_of_cross_pos hAPB).2
  have hPBA_cross : cross (P - B) (A - B) = cross v u := by
    simp only [cross, v, u, PiLp.sub_apply]; ring
  have hPBA_pos : 0 < cross (P - B) (A - B) := hPBA_cross ▸ hAPB
  obtain ⟨hPB, hAB⟩ := norm_pos_of_cross_pos hPBA_pos
  have hsin2x : Real.sin (2 * x) = cross v u / (‖P - B‖ * ‖A - B‖) := by
    rw [← hB, angleAt, sin_angle_of_cross_pos hPBA_pos, hPBA_cross]
  have hcos2x : Real.cos (2 * x) = inner ℝ (P - B) (A - B) / (‖P - B‖ * ‖A - B‖) := by
    rw [← hB, angleAt, InnerProductGeometry.cos_angle]
  have htrigB : inner ℝ (P - B) (A - B) * Real.sin (2 * x) = cross v u * Real.cos (2 * x) := by
    rw [hsin2x, hcos2x]
    field_simp [(mul_pos hPB hAB).ne']
  have hOAu : 2 * inner ℝ (O - A) u = ‖u‖ ^ 2 := by
    have hsq : ‖O - A‖ ^ 2 = ‖O - P‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hOP]
    have hOP_eq : O - P = (O - A) - u := by simp [u]
    rw [hOP_eq] at hsq
    simp only [norm_sq_plane, inner_plane, PiLp.sub_apply] at hsq ⊢
    linarith
  have hOAv : 2 * inner ℝ (O - A) v = ‖v‖ ^ 2 := by
    have hsq : ‖O - A‖ ^ 2 = ‖O - B‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, hOA]
    have hOB_eq : O - B = (O - A) - v := by simp [v]
    rw [hOB_eq] at hsq
    simp only [norm_sq_plane, inner_plane, PiLp.sub_apply] at hsq ⊢
    linarith
  have hOPu : 2 * inner ℝ (O - P) u = -(‖u‖ ^ 2) := by
    have hOP_eq : O - P = (O - A) - u := by simp [u]
    rw [hOP_eq]
    simp only [inner_plane, norm_sq_plane, PiLp.sub_apply] at hOAu ⊢
    linarith
  have hcross_uOA : 2 * cross u (O - A) * Real.sin (2 * x) = -(‖u‖ ^ 2 * Real.cos (2 * x)) := by
    have hrot := cross_rot_identity v u (O - A)
    have hcross_uv : cross u v = -(cross v u) := by simp only [cross]; ring
    have hinner_sub : ‖u‖ ^ 2 * (‖v‖ ^ 2 - inner ℝ u v) = ‖u‖ ^ 2 * inner ℝ (P - B) (A - B) := by
      simp only [norm_sq_plane, inner_plane, u, v, PiLp.sub_apply]; ring
    have h1 : 2 * cross u (O - A) * (-cross v u) = ‖u‖ ^ 2 * inner ℝ (P - B) (A - B) := by
      have hrot2 : ‖u‖ ^ 2 * (2 * inner ℝ (O - A) v) =
          (2 * inner ℝ (O - A) u) * inner ℝ u v + 2 * cross u (O - A) * cross u v := by
        linear_combination 2 * hrot
      rw [hOAv, hOAu, hcross_uv] at hrot2
      linear_combination -hrot2 + hinner_sub
    have h2 : 2 * cross u (O - A) * (-cross v u) * Real.sin (2 * x) =
        ‖u‖ ^ 2 * (inner ℝ (P - B) (A - B) * Real.sin (2 * x)) := by
      linear_combination Real.sin (2 * x) * h1
    rw [htrigB] at h2
    have hc_ne : cross v u ≠ 0 := hAPB.ne'
    have h3 : cross v u * (2 * cross u (O - A) * Real.sin (2 * x)) =
        cross v u * (-(‖u‖ ^ 2 * Real.cos (2 * x))) := by
      linear_combination -h2
    exact mul_left_cancel₀ hc_ne h3
  have hcross_uOP : 2 * cross u (O - P) * Real.sin (2 * x) = -(‖u‖ ^ 2 * Real.cos (2 * x)) := by
    have hOP_eq : O - P = (O - A) - u := by simp [u]
    have hce : cross u (O - P) = cross u (O - A) := by
      rw [hOP_eq]
      simp only [cross, PiLp.sub_apply]; ring
    rw [hce, hcross_uOA]
  set a := A - D
  set p := P - D
  obtain ⟨ha_pos, hp_pos⟩ := norm_pos_of_cross_pos hADP
  have hca_eq : cross a u = cross (P - A) (D - A) := by
    simp only [cross, a, u, PiLp.sub_apply]; ring
  have hca_pos : 0 < cross a u := by
    rw [hca_eq]
    have : cross (P - A) (D - A) = cross (A - D) (P - D) := by
      simp only [cross, PiLp.sub_apply]; ring
    linarith
  have hsinx : Real.sin x = cross a u / (‖u‖ * ‖a‖) := by
    rw [← hA, angleAt, sin_angle_of_cross_pos (hca_eq ▸ hca_pos), hca_eq, norm_sub_rev D A]
  have hcosx : Real.cos x = -(inner ℝ a u) / (‖u‖ * ‖a‖) := by
    rw [← hA, angleAt, InnerProductGeometry.cos_angle]
    have hi : inner ℝ (P - A) (D - A) = -(inner ℝ a u) := by
      simp only [inner_plane, a, u, PiLp.sub_apply]; ring
    rw [hi, norm_sub_rev D A]
  have hcp_eq : cross p u = cross (D - P) (A - P) := by
    simp only [cross, p, u, PiLp.sub_apply]; ring
  have hcp_pos : 0 < cross p u := by
    rw [hcp_eq]
    have : cross (D - P) (A - P) = cross (A - D) (P - D) := by
      simp only [cross, PiLp.sub_apply]; ring
    linarith
  have hsin3x : Real.sin (3 * x) = cross p u / (‖p‖ * ‖u‖) := by
    rw [← hP, angleAt, sin_angle_of_cross_pos (hcp_eq ▸ hcp_pos), hcp_eq, norm_sub_rev D P,
      norm_sub_rev A P]
  have hcos3x : Real.cos (3 * x) = inner ℝ p u / (‖p‖ * ‖u‖) := by
    rw [← hP, angleAt, InnerProductGeometry.cos_angle]
    have hi : inner ℝ (D - P) (A - P) = inner ℝ p u := by
      simp only [inner_plane, p, u, PiLp.sub_apply]; ring
    rw [hi, norm_sub_rev D P, norm_sub_rev A P]
  have hterm_a : 2 * Real.sin (2 * x) * cross a (O - A) = ‖a‖ * ‖u‖ * Real.cos x := by
    have hex := cross_expand a (O - A) u
    have hex2 : 2 * ‖u‖ ^ 2 * Real.sin (2 * x) * cross a (O - A) =
        inner ℝ a u * (2 * cross u (O - A) * Real.sin (2 * x)) +
        cross a u * Real.sin (2 * x) * (2 * inner ℝ (O - A) u) := by
      linear_combination 2 * Real.sin (2 * x) * hex
    rw [hcross_uOA, hOAu] at hex2
    have htrig_a : cross a u * Real.sin (2 * x) - inner ℝ a u * Real.cos (2 * x) =
        ‖a‖ * ‖u‖ * Real.cos x := by
      have h1 : cross a u = ‖u‖ * ‖a‖ * Real.sin x := by
        rw [hsinx]; field_simp [(mul_pos hu_pos ha_pos).ne']
      have h2 : inner ℝ a u = -(‖u‖ * ‖a‖ * Real.cos x) := by
        rw [hcosx]; field_simp [(mul_pos hu_pos ha_pos).ne']
      rw [h1, h2]
      have hcos_sub := Real.cos_sub (2 * x) x
      have h2xx : 2 * x - x = x := by ring
      rw [h2xx] at hcos_sub
      linear_combination -(‖a‖ * ‖u‖) * hcos_sub
    have hu2_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hex3 : ‖u‖ ^ 2 * (2 * Real.sin (2 * x) * cross a (O - A)) =
        ‖u‖ ^ 2 * (‖a‖ * ‖u‖ * Real.cos x) := by
      calc ‖u‖ ^ 2 * (2 * Real.sin (2 * x) * cross a (O - A))
          = 2 * ‖u‖ ^ 2 * Real.sin (2 * x) * cross a (O - A) := by ring
        _ = ‖u‖ ^ 2 * (cross a u * Real.sin (2 * x) - inner ℝ a u * Real.cos (2 * x)) := by
            rw [hex2]; ring
        _ = ‖u‖ ^ 2 * (‖a‖ * ‖u‖ * Real.cos x) := by rw [htrig_a]
    exact mul_left_cancel₀ hu2_ne hex3
  have hterm_p : 2 * Real.sin (2 * x) * cross p (O - P) = -(‖p‖ * ‖u‖ * Real.cos x) := by
    have hex := cross_expand p (O - P) u
    have hex2 : 2 * ‖u‖ ^ 2 * Real.sin (2 * x) * cross p (O - P) =
        inner ℝ p u * (2 * cross u (O - P) * Real.sin (2 * x)) +
        cross p u * Real.sin (2 * x) * (2 * inner ℝ (O - P) u) := by
      linear_combination 2 * Real.sin (2 * x) * hex
    rw [hcross_uOP, hOPu] at hex2
    have htrig_p : -(inner ℝ p u * Real.cos (2 * x) + cross p u * Real.sin (2 * x)) =
        -(‖p‖ * ‖u‖ * Real.cos x) := by
      have h1 : cross p u = ‖p‖ * ‖u‖ * Real.sin (3 * x) := by
        rw [hsin3x]; field_simp [(mul_pos hp_pos hu_pos).ne']
      have h2 : inner ℝ p u = ‖p‖ * ‖u‖ * Real.cos (3 * x) := by
        rw [hcos3x]; field_simp [(mul_pos hp_pos hu_pos).ne']
      rw [h1, h2]
      have hcos_sub := Real.cos_sub (3 * x) (2 * x)
      have h32x : 3 * x - 2 * x = x := by ring
      rw [h32x] at hcos_sub
      linear_combination (‖p‖ * ‖u‖) * hcos_sub
    have hu2_ne : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 hu_pos.ne'
    have hex3 : ‖u‖ ^ 2 * (2 * Real.sin (2 * x) * cross p (O - P)) =
        ‖u‖ ^ 2 * (-(‖p‖ * ‖u‖ * Real.cos x)) := by
      calc ‖u‖ ^ 2 * (2 * Real.sin (2 * x) * cross p (O - P))
          = 2 * ‖u‖ ^ 2 * Real.sin (2 * x) * cross p (O - P) := by ring
        _ = ‖u‖ ^ 2 * (-(inner ℝ p u * Real.cos (2 * x) + cross p u * Real.sin (2 * x))) := by
            rw [hex2]; ring
        _ = ‖u‖ ^ 2 * (-(‖p‖ * ‖u‖ * Real.cos x)) := by rw [htrig_p]
    exact mul_left_cancel₀ hu2_ne hex3
  have hcross_bis : cross (bisectorDir D A P) (O - D) = 0 := by
    have hca : cross a (O - D) = cross a (O - A) := by
      have : O - D = (O - A) + a := by dsimp [a]; abel
      rw [this]; simp only [cross, PiLp.add_apply]; ring
    have hcp : cross p (O - D) = cross p (O - P) := by
      have : O - D = (O - P) + p := by dsimp [p]; abel
      rw [this]; simp only [cross, PiLp.add_apply]; ring
    have hsplit : cross (bisectorDir D A P) (O - D) =
        (1 / ‖a‖) * cross a (O - A) + (1 / ‖p‖) * cross p (O - P) := by
      rw [← hca, ← hcp]
      simp only [bisectorDir, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, p]
      ring
    have hmul : 2 * Real.sin (2 * x) * cross (bisectorDir D A P) (O - D) = 0 := by
      rw [hsplit]
      calc 2 * Real.sin (2 * x) * ((1 / ‖a‖) * cross a (O - A) + (1 / ‖p‖) * cross p (O - P))
          = (1 / ‖a‖) * (2 * Real.sin (2 * x) * cross a (O - A)) +
            (1 / ‖p‖) * (2 * Real.sin (2 * x) * cross p (O - P)) := by ring
        _ = (1 / ‖a‖) * (‖a‖ * ‖u‖ * Real.cos x) +
            (1 / ‖p‖) * (-(‖p‖ * ‖u‖ * Real.cos x)) := by rw [hterm_a, hterm_p]
        _ = 0 := by field_simp [ha_pos.ne', hp_pos.ne']; ring
    have h2sin_ne : 2 * Real.sin (2 * x) ≠ 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left h2sin_ne
  have hb_ne : bisectorDir D A P ≠ 0 := by
    intro hb0
    have h0 : cross a (bisectorDir D A P) = 0 := by rw [hb0]; simp [cross]
    have hpos : cross a (bisectorDir D A P) = (1 / ‖p‖) * cross a p := by
      simp only [bisectorDir, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, p]
      ring
    rw [h0] at hpos
    have hpos2 : 0 < (1 / ‖p‖) * cross a p := mul_pos (one_div_pos.mpr hp_pos) hADP
    linarith
  exact onInternalBisector_of_cross_eq_zero hb_ne hcross_bis

private def swapXY (p : Plane) : Plane := !₂[p 1, p 0]

private lemma swapXY_sub (u v : Plane) : swapXY (u - v) = swapXY u - swapXY v := by
  ext i; fin_cases i <;> simp [swapXY]

private lemma swapXY_cross (u v : Plane) : cross (swapXY u) (swapXY v) = -(cross u v) := by
  simp only [cross, swapXY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma swapXY_norm (u : Plane) : ‖swapXY u‖ = ‖u‖ := by
  have h1 : ‖swapXY u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [norm_sq_plane, swapXY, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hn1 : 0 ≤ ‖swapXY u‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

private lemma swapXY_dist (u v : Plane) : dist (swapXY u) (swapXY v) = dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← swapXY_sub, swapXY_norm]

private lemma swapXY_inner (u v : Plane) : inner ℝ (swapXY u) (swapXY v) = inner ℝ u v := by
  simp only [inner_plane, swapXY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private lemma swapXY_angleAt (V U W : Plane) :
    angleAt (swapXY V) (swapXY U) (swapXY W) = angleAt V U W := by
  simp only [angleAt, ← swapXY_sub]
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    swapXY_inner, swapXY_norm, swapXY_norm]

private lemma swapXY_bisectorDir (V U W : Plane) :
    swapXY (bisectorDir V U W) = bisectorDir (swapXY V) (swapXY U) (swapXY W) := by
  rw [bisectorDir, bisectorDir, ← swapXY_sub, ← swapXY_sub, swapXY_norm, swapXY_norm]
  ext i
  fin_cases i <;> simp [swapXY]

private lemma swapXY_onInternalBisector {V U W X : Plane}
    (h : onInternalBisector (swapXY V) (swapXY U) (swapXY W) (swapXY X)) :
    onInternalBisector V U W X := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [← swapXY_bisectorDir] at ht
  ext i
  fin_cases i
  · have := congrArg (fun p : Plane => p 1) ht
    simpa [swapXY] using this
  · have := congrArg (fun p : Plane => p 0) ht
    simpa [swapXY] using this

private lemma angleAt_comm (V U W : Plane) : angleAt V U W = angleAt V W U := by
  simp only [angleAt, InnerProductGeometry.angle_comm]

private lemma onInternalBisector_comm {V U W X : Plane}
    (h : onInternalBisector V U W X) : onInternalBisector V W U X := by
  rcases h with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  simpa [bisectorDir, add_comm] using ht

public theorem imo_2020_p1 : statement := by
  intro A B C D P _hconv hP ⟨x, y, hx0, hy0, hAPD, hBPA, hPDA, hBCP, hABP, hPBC⟩
  obtain ⟨O, hOA, hOP⟩ := exists_circumcenter A B P hP.1
  refine ⟨O, hOA, ?_, ?_⟩
  · exact circumcenter_on_bisector A P D B O x hx0 hP.1 hP.2.2.2 hOA hOP hAPD hBPA hPDA
  · have hAPB' : 0 < cross (swapXY A - swapXY B) (swapXY P - swapXY B) := by
      rw [← swapXY_sub, ← swapXY_sub, swapXY_cross]
      have : -(cross (A - B) (P - B)) = cross (B - A) (P - A) := by
        simp only [cross, PiLp.sub_apply]; ring
      linarith [hP.1]
    have hBCP' : 0 < cross (swapXY B - swapXY C) (swapXY P - swapXY C) := by
      rw [← swapXY_sub, ← swapXY_sub, swapXY_cross]
      have : -(cross (B - C) (P - C)) = cross (C - B) (P - B) := by
        simp only [cross, PiLp.sub_apply]; ring
      linarith [hP.2.1]
    have hOB : dist O B = dist O A := hOA.symm
    have hOBP : dist O B = dist O P := hOA.symm.trans hOP
    have h1 := circumcenter_on_bisector (swapXY B) (swapXY P) (swapXY C) (swapXY A) (swapXY O)
      y hy0 hAPB' hBCP'
      (by rw [swapXY_dist, swapXY_dist]; exact hOB)
      (by rw [swapXY_dist, swapXY_dist]; exact hOBP)
      (by rw [swapXY_angleAt, angleAt_comm]; exact hBCP)
      (by rw [swapXY_angleAt, angleAt_comm]; exact hABP)
      (by rw [swapXY_angleAt, angleAt_comm]; exact hPBC)
    exact onInternalBisector_comm (swapXY_onInternalBisector h1)

end Imo2020P1
