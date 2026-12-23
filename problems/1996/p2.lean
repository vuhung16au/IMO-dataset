/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1996/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1996P2` -> `Imo1996P2`; `public theorem main`
-> `public theorem imo_1996_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Imo1996P2

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `X` lies on the line through `P` and `Q`; with `P = Q` this degenerates to
the singleton `{P}`. In the statement the defining points of every line are
distinct in the configurations considered. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt P A B` is `∠APB`, `angleAt C A B` is `∠ACB`,
`angleAt P A C` is `∠APC`, and `angleAt B A C` is `∠ABC`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- `P` lies strictly inside the triangle `ABC`: `P = α•A + β•B + γ•C` with
`α, β, γ > 0` and `α + β + γ = 1`. -/
@[expose] public def insideTriangle (A B C P : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ P = α • A + β • B + γ • C

/-- The incenter of the (non-degenerate) triangle `X Y Z`, given by the
barycentric formula with weights the side lengths: the weight of `X` is
`|YZ|`, that of `Y` is `|ZX|`, and that of `Z` is `|XY|`. -/
@[expose] public noncomputable def incenter (X Y Z : Plane) : Plane :=
  let wX : ℝ := dist Y Z
  let wY : ℝ := dist Z X
  let wZ : ℝ := dist X Y
  ((wX + wY + wZ)⁻¹) • (wX • X + wY • Y + wZ • Z)

/-- Complete statement of IMO 1996 Problem 2.

`A, B, C` are the vertices of a non-degenerate triangle and `P` is a point
strictly inside it. `D = incenter A P B` is the incenter of triangle `APB`
and `E = incenter A P C` is the incenter of triangle `APC`. The angle
condition `∠APB - ∠ACB = ∠APC - ∠ABC` is
`angleAt P A B - angleAt C A B = angleAt P A C - angleAt B A C`, with all
angles in radians. The conclusion that `AP`, `BD` and `CE` meet at a point is
encoded as the existence of a point `X` lying on the three lines `AP`, `BD`
and `CE` (through `A` and `P`, `B` and `D`, `C` and `E` respectively). -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C P : Plane,
    noncollinear A B C →
    insideTriangle A B C P →
    angleAt P A B - angleAt C A B = angleAt P A C - angleAt B A C →
    ∃ X : Plane,
      onLine A P X ∧ onLine B (incenter A P B) X ∧ onLine C (incenter A P C) X

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_plane (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma lagrange_plane (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (cross u v) ^ 2 := by
  rw [norm_sq_plane, norm_sq_plane, inner_plane, cross]
  ring

private lemma cross_ne_zero_left {u v : Plane} (h : 0 < cross u v) : u ≠ 0 := by
  intro hu
  subst hu
  simp [cross] at h

private lemma cross_ne_zero_right {u v : Plane} (h : 0 < cross u v) : v ≠ 0 := by
  intro hv
  subst hv
  simp [cross] at h

private lemma sin_angle_eq_of_cross_pos {u v : Plane} (h : 0 < cross u v) :
    Real.sin (InnerProductGeometry.angle u v) = cross u v / (‖u‖ * ‖v‖) := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (cross_ne_zero_left h)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (cross_ne_zero_right h)
  have hden : 0 < ‖u‖ * ‖v‖ := mul_pos hu hv
  have hsin_nonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)
  have hsq : Real.sin (InnerProductGeometry.angle u v) ^ 2 = (cross u v / (‖u‖ * ‖v‖)) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    rw [InnerProductGeometry.cos_angle] at h1
    have hlag := lagrange_plane u v
    field_simp [hden.ne'] at h1 ⊢
    linarith
  have hrhs_nonneg : 0 ≤ cross u v / (‖u‖ * ‖v‖) := div_nonneg h.le hden.le
  nlinarith

private lemma angle_pos_and_lt_pi_of_cross_pos {u v : Plane} (h : 0 < cross u v) :
    0 < InnerProductGeometry.angle u v ∧ InnerProductGeometry.angle u v < Real.pi := by
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (cross_ne_zero_left h)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (cross_ne_zero_right h)
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    rw [sin_angle_eq_of_cross_pos h]
    exact div_pos h (mul_pos hu hv)
  have hle1 := InnerProductGeometry.angle_nonneg u v
  have hle2 := InnerProductGeometry.angle_le_pi u v
  refine ⟨lt_of_le_of_ne hle1 ?_, lt_of_le_of_ne hle2 ?_⟩
  · intro h0
    rw [← h0, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · intro hpi
    rw [hpi, Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin

private lemma sin_pos_imp_lt_pi_of_lt_two_pi {θ : ℝ}
    (_h0 : 0 ≤ θ) (h2pi : θ < 2 * Real.pi) (hsin : 0 < Real.sin θ) : θ ≤ Real.pi := by
  by_contra hgt
  push Not at hgt
  have hsub : 0 < θ - Real.pi := by linarith
  have hsub_lt : θ - Real.pi < Real.pi := by linarith
  have hsin_sub : 0 < Real.sin (θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi hsub hsub_lt
  have heq : Real.sin θ = -Real.sin (θ - Real.pi) := by
    have := Real.sin_add (θ - Real.pi) Real.pi
    simp only [Real.sin_pi, Real.cos_pi, mul_zero, mul_neg, mul_one, add_zero] at this
    convert this using 2
    ring
  linarith

private lemma angle_add_of_cross_pos {u v w : Plane}
    (huv : 0 < cross u v) (hvw : 0 < cross v w) (huw : 0 < cross u w) :
    InnerProductGeometry.angle u v + InnerProductGeometry.angle v w =
      InnerProductGeometry.angle u w := by
  set θ1 := InnerProductGeometry.angle u v
  set θ2 := InnerProductGeometry.angle v w
  set θ3 := InnerProductGeometry.angle u w
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (cross_ne_zero_left huv)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (cross_ne_zero_right huv)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (cross_ne_zero_right huw)
  have h1 := angle_pos_and_lt_pi_of_cross_pos huv
  have h2 := angle_pos_and_lt_pi_of_cross_pos hvw
  have h3 := angle_pos_and_lt_pi_of_cross_pos huw
  have hsin1 := sin_angle_eq_of_cross_pos huv
  have hsin2 := sin_angle_eq_of_cross_pos hvw
  have hsin3 := sin_angle_eq_of_cross_pos huw
  have hcos1 : Real.cos θ1 = inner ℝ u v / (‖u‖ * ‖v‖) := InnerProductGeometry.cos_angle u v
  have hcos2 : Real.cos θ2 = inner ℝ v w / (‖v‖ * ‖w‖) := InnerProductGeometry.cos_angle v w
  have hcos3 : Real.cos θ3 = inner ℝ u w / (‖u‖ * ‖w‖) := InnerProductGeometry.cos_angle u w
  have hid_sin : cross u v * inner ℝ v w + inner ℝ u v * cross v w = ‖v‖ ^ 2 * cross u w := by
    rw [inner_plane, inner_plane, norm_sq_plane, cross, cross, cross]
    ring
  have hid_cos : inner ℝ u v * inner ℝ v w - cross u v * cross v w = ‖v‖ ^ 2 * inner ℝ u w := by
    rw [inner_plane, inner_plane, inner_plane, norm_sq_plane, cross, cross]
    ring
  have hsin_add : Real.sin (θ1 + θ2) = Real.sin θ3 := by
    rw [Real.sin_add, hsin1, hsin2, hsin3, hcos1, hcos2]
    field_simp [hu.ne', hv.ne', hw.ne']
    nlinarith [hid_sin]
  have hcos_add : Real.cos (θ1 + θ2) = Real.cos θ3 := by
    rw [Real.cos_add, hcos1, hcos2, hcos3, hsin1, hsin2]
    field_simp [hu.ne', hv.ne', hw.ne']
    nlinarith [hid_cos]
  have hsin_add_pos : 0 < Real.sin (θ1 + θ2) := by
    rw [hsin_add, hsin3]
    exact div_pos huw (mul_pos hu hw)
  have hle_pi : θ1 + θ2 ≤ Real.pi :=
    sin_pos_imp_lt_pi_of_lt_two_pi (by linarith) (by linarith) hsin_add_pos
  exact Real.injOn_cos ⟨by linarith, hle_pi⟩ ⟨h3.1.le, h3.2.le⟩ hcos_add

private lemma triangle_angle_sum_of_cross_pos {U V W : Plane}
    (h : 0 < cross (V - U) (W - U)) :
    angleAt U V W + angleAt V W U + angleAt W U V = Real.pi := by
  have h2 : 0 < cross (W - V) (U - V) := by
    have heq : cross (W - V) (U - V) = cross (V - U) (W - U) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  have h3 : 0 < cross (U - W) (V - W) := by
    have heq : cross (U - W) (V - W) = cross (V - U) (W - U) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  set A := angleAt U V W
  set B := angleAt V W U
  set C := angleAt W U V
  have hA := angle_pos_and_lt_pi_of_cross_pos h
  have hB := angle_pos_and_lt_pi_of_cross_pos h2
  have hC := angle_pos_and_lt_pi_of_cross_pos h3
  change 0 < A ∧ A < Real.pi at hA
  change 0 < B ∧ B < Real.pi at hB
  change 0 < C ∧ C < Real.pi at hC
  have hu : 0 < ‖V - U‖ := norm_pos_iff.mpr (cross_ne_zero_left h)
  have hv : 0 < ‖W - U‖ := norm_pos_iff.mpr (cross_ne_zero_right h)
  have hw : 0 < ‖W - V‖ := norm_pos_iff.mpr (cross_ne_zero_left h2)
  have hUV_norm : ‖U - V‖ = ‖V - U‖ := norm_sub_rev U V
  have hUW_norm : ‖U - W‖ = ‖W - U‖ := norm_sub_rev U W
  have hVW_norm : ‖V - W‖ = ‖W - V‖ := norm_sub_rev V W
  have hsinA : Real.sin A = cross (V - U) (W - U) / (‖V - U‖ * ‖W - U‖) :=
    sin_angle_eq_of_cross_pos h
  have hsinB : Real.sin B = cross (W - V) (U - V) / (‖W - V‖ * ‖U - V‖) :=
    sin_angle_eq_of_cross_pos h2
  have hsinC : Real.sin C = cross (U - W) (V - W) / (‖U - W‖ * ‖V - W‖) :=
    sin_angle_eq_of_cross_pos h3
  have hcosA : Real.cos A = inner ℝ (V - U) (W - U) / (‖V - U‖ * ‖W - U‖) :=
    InnerProductGeometry.cos_angle _ _
  have hcosB : Real.cos B = inner ℝ (W - V) (U - V) / (‖W - V‖ * ‖U - V‖) :=
    InnerProductGeometry.cos_angle _ _
  have hcosC : Real.cos C = inner ℝ (U - W) (V - W) / (‖U - W‖ * ‖V - W‖) :=
    InnerProductGeometry.cos_angle _ _
  have hid_sin :
      cross (V - U) (W - U) * inner ℝ (W - V) (U - V) +
        inner ℝ (V - U) (W - U) * cross (W - V) (U - V) =
      ‖V - U‖ ^ 2 * cross (U - W) (V - W) := by
    rw [inner_plane, inner_plane, norm_sq_plane]
    simp only [cross, PiLp.sub_apply]
    ring
  have hid_cos :
      inner ℝ (V - U) (W - U) * inner ℝ (W - V) (U - V) -
        cross (V - U) (W - U) * cross (W - V) (U - V) =
      -(‖V - U‖ ^ 2 * inner ℝ (U - W) (V - W)) := by
    rw [inner_plane, inner_plane, inner_plane, norm_sq_plane]
    simp only [cross, PiLp.sub_apply]
    ring
  have hsin_add : Real.sin (A + B) = Real.sin C := by
    rw [Real.sin_add, hsinA, hsinB, hsinC, hcosA, hcosB, hUV_norm, hUW_norm, hVW_norm]
    field_simp [hu.ne', hv.ne', hw.ne']
    nlinarith [hid_sin]
  have hcos_add : Real.cos (A + B) = Real.cos (Real.pi - C) := by
    rw [Real.cos_pi_sub, Real.cos_add, hcosA, hcosB, hcosC, hsinA, hsinB,
      hUV_norm, hUW_norm, hVW_norm]
    field_simp [hu.ne', hv.ne', hw.ne']
    nlinarith [hid_cos]
  have hsin_add_pos : 0 < Real.sin (A + B) := by
    rw [hsin_add, hsinC]
    exact div_pos h3 (mul_pos (norm_pos_iff.mpr (cross_ne_zero_left h3))
      (norm_pos_iff.mpr (cross_ne_zero_right h3)))
  have hle_pi : A + B ≤ Real.pi :=
    sin_pos_imp_lt_pi_of_lt_two_pi (by linarith) (by linarith) hsin_add_pos
  have hAB : A + B = Real.pi - C :=
    Real.injOn_cos ⟨by linarith, hle_pi⟩ ⟨by linarith, by linarith⟩ hcos_add
  linarith

private lemma law_of_sines_of_cross_pos {U V W : Plane}
    (h : 0 < cross (V - U) (W - U)) :
    dist U W * Real.sin (angleAt U V W) = dist V W * Real.sin (angleAt V W U) := by
  have h2 : 0 < cross (W - V) (U - V) := by
    have heq : cross (W - V) (U - V) = cross (V - U) (W - U) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  have hu : 0 < ‖V - U‖ := norm_pos_iff.mpr (cross_ne_zero_left h)
  have hv : 0 < ‖W - U‖ := norm_pos_iff.mpr (cross_ne_zero_right h)
  have hw : 0 < ‖W - V‖ := norm_pos_iff.mpr (cross_ne_zero_left h2)
  simp only [angleAt]
  rw [sin_angle_eq_of_cross_pos h, sin_angle_eq_of_cross_pos h2]
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev U W, norm_sub_rev V W, norm_sub_rev U V]
  have hcross : cross (W - V) (U - V) = cross (V - U) (W - U) := by
    simp only [cross, PiLp.sub_apply]
    ring
  rw [hcross]
  field_simp [hu.ne', hv.ne', hw.ne']

private lemma trig_id_7 (p B C ω : ℝ) :
    Real.sin ω * (Real.sin (p + C + 2 * ω) * Real.sin B -
      Real.sin (p - B) * Real.sin C) =
    Real.sin B * Real.sin (p + 2 * ω) * Real.sin (C + ω) -
      Real.sin C * Real.sin p * Real.sin (B + ω) := by
  have hcos_sq : Real.cos ω ^ 2 = 1 - Real.sin ω ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ω]
  have hcos_cu : Real.cos ω ^ 3 = Real.cos ω * (1 - Real.sin ω ^ 2) := by
    calc Real.cos ω ^ 3 = Real.cos ω * Real.cos ω ^ 2 := by ring
      _ = Real.cos ω * (1 - Real.sin ω ^ 2) := by rw [hcos_sq]
  have h2ω : 2 * ω = ω + ω := by ring
  rw [h2ω]
  simp only [Real.sin_add, Real.cos_add, Real.sin_sub]
  ring_nf
  rw [hcos_sq, hcos_cu]
  ring

private lemma trig_id_5 (p B C ω : ℝ) :
    Real.sin (p + C + ω) * Real.sin (B + ω) -
      Real.sin (p + ω - B) * Real.sin (C + ω) =
    Real.sin (p + C + 2 * ω) * Real.sin B - Real.sin (p - B) * Real.sin C := by
  have hcos_sq : Real.cos ω ^ 2 = 1 - Real.sin ω ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ω]
  have h2ω : 2 * ω = ω + ω := by ring
  rw [h2ω]
  simp only [Real.sin_add, Real.cos_add, Real.sin_sub]
  ring_nf
  rw [hcos_sq]
  ring

private lemma onLine_seg (U V : Plane) (a b : ℝ) (hab : a + b ≠ 0) :
    onLine U V ((a + b)⁻¹ • (a • U + b • V)) := by
  refine ⟨b / (a + b), ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hab]
  ring

private lemma onLine_incenter (U V W : Plane) (a b c : ℝ) (hab : a + b ≠ 0) (habc : a + b + c ≠ 0) :
    onLine W ((a + b + c)⁻¹ • (a • U + b • V + c • W)) ((a + b)⁻¹ • (a • U + b • V)) := by
  refine ⟨(a + b + c) / (a + b), ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hab, habc]
  ring

private lemma weighted_eq_of_cross_mul (U V : Plane) (a b c d : ℝ)
    (hab : a + b ≠ 0) (hcd : c + d ≠ 0) (h : a * d = c * b) :
    (a + b)⁻¹ • (a • U + b • V) = (c + d)⁻¹ • (c • U + d • V) := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hab, hcd]
  have hsub : (a * U.ofLp i + b * V.ofLp i) * (c + d) -
      (a + b) * (U.ofLp i * c + V.ofLp i * d) =
      (a * d - c * b) * (U.ofLp i - V.ofLp i) := by ring
  rw [h] at hsub
  linarith

private lemma main_pos (A B C P : Plane)
    (hcross : 0 < cross (B - A) (C - A))
    (hins : insideTriangle A B C P)
    (hang : angleAt P A B - angleAt C A B = angleAt P A C - angleAt B A C) :
    ∃ X : Plane,
      onLine A P X ∧ onLine B (incenter A P B) X ∧ onLine C (incenter A P C) X := by
  rcases hins with ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩
  have hPA : P - A = β • (B - A) + γ • (C - A) := by
    have : A = (α + β + γ) • A := by rw [hsum, one_smul]
    rw [hP]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [show A i = (α + β + γ) * A i by rw [hsum]; ring]
  have hPB : P - B = α • (A - B) + γ • (C - B) := by
    rw [hP]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [show B i = (α + β + γ) * B i by rw [hsum]; ring]
  have hPC : P - C = α • (A - C) + β • (B - C) := by
    rw [hP]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [show C i = (α + β + γ) * C i by rw [hsum]; ring]
  have hBA_PA : 0 < cross (B - A) (P - A) := by
    have heq : cross (B - A) (P - A) = γ * cross (B - A) (C - A) := by
      rw [hPA]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hγ hcross
  have hPA_CA : 0 < cross (P - A) (C - A) := by
    have heq : cross (P - A) (C - A) = β * cross (B - A) (C - A) := by
      rw [hPA]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hβ hcross
  have hCB_AB : 0 < cross (C - B) (A - B) := by
    have heq : cross (C - B) (A - B) = cross (B - A) (C - A) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  have hCB_PB : 0 < cross (C - B) (P - B) := by
    have heq : cross (C - B) (P - B) = α * cross (C - B) (A - B) := by
      rw [hPB]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hα hCB_AB
  have hPB_AB : 0 < cross (P - B) (A - B) := by
    have heq : cross (P - B) (A - B) = γ * cross (C - B) (A - B) := by
      rw [hPB]
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact mul_pos hγ hCB_AB
  have hAP_BP : 0 < cross (A - P) (B - P) := by
    have heq : cross (A - P) (B - P) = cross (B - A) (P - A) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  have hCP_AP : 0 < cross (C - P) (A - P) := by
    have heq : cross (C - P) (A - P) = cross (P - A) (C - A) := by
      simp only [cross, PiLp.sub_apply]
      ring
    linarith
  -- Angles
  set Aang := angleAt A B C
  set Bang := angleAt B A C
  set Cang := angleAt C A B
  set x := angleAt A B P
  set y := angleAt A P C
  set p := angleAt B P A
  set q := angleAt C A P
  set pbc := angleAt B C P
  set ω := angleAt P A B - Cang
  have hA_split : x + y = Aang := angle_add_of_cross_pos hBA_PA hPA_CA hcross
  have hBCA_eq : angleAt B C A = Bang := InnerProductGeometry.angle_comm (C - B) (A - B)
  have hB_split : pbc + p = Bang := by
    rw [← hBCA_eq]
    exact angle_add_of_cross_pos hCB_PB hPB_AB hCB_AB
  have hABC_sum : Aang + Bang + Cang = Real.pi := by
    rw [← hBCA_eq]
    exact triangle_angle_sum_of_cross_pos hcross
  have hAPB_sum : x + p + angleAt P A B = Real.pi := triangle_angle_sum_of_cross_pos hBA_PA
  have hAPC_sum_raw : y + angleAt P C A + q = Real.pi := triangle_angle_sum_of_cross_pos hPA_CA
  have hPCA_eq : angleAt P C A = angleAt P A C := InnerProductGeometry.angle_comm (C - P) (A - P)
  have hAPC_sum : y + angleAt P A C + q = Real.pi := by linarith
  have hAPC_eq : angleAt P A C = Bang + ω := by linarith
  have hAPB_eq : angleAt P A B = Cang + ω := by linarith
  have hy_pos : 0 < y := (angle_pos_and_lt_pi_of_cross_pos hPA_CA).1
  have hpbc_pos : 0 < pbc := (angle_pos_and_lt_pi_of_cross_pos hCB_PB).1
  have hCang_pos : 0 < Cang := by
    have heq : cross (A - C) (B - C) = cross (B - A) (C - A) := by
      simp only [cross, PiLp.sub_apply]
      ring
    exact (angle_pos_and_lt_pi_of_cross_pos (by linarith : 0 < cross (A - C) (B - C))).1
  have hAPB_bounds := angle_pos_and_lt_pi_of_cross_pos hAP_BP
  change 0 < angleAt P A B ∧ angleAt P A B < Real.pi at hAPB_bounds
  have hAPC_bounds := angle_pos_and_lt_pi_of_cross_pos hCP_AP
  change 0 < angleAt P C A ∧ angleAt P C A < Real.pi at hAPC_bounds
  rw [hPCA_eq] at hAPC_bounds
  have hω_pos : 0 < ω := by linarith
  have hω_lt : ω < Real.pi := by linarith [hAPB_bounds.2]
  have hsinω_pos : 0 < Real.sin ω := Real.sin_pos_of_pos_of_lt_pi hω_pos hω_lt
  have hsinAPB_pos : 0 < Real.sin (Cang + ω) := by
    rw [← hAPB_eq]
    exact Real.sin_pos_of_pos_of_lt_pi hAPB_bounds.1 hAPB_bounds.2
  have hsinAPC_pos : 0 < Real.sin (Bang + ω) := by
    rw [← hAPC_eq]
    exact Real.sin_pos_of_pos_of_lt_pi hAPC_bounds.1 hAPC_bounds.2
  have hpq : p + q = Real.pi - 2 * ω := by linarith
  have hy_eq : y = p + ω - Bang := by linarith
  have hx_eq : x = Real.pi - (p + Cang + ω) := by linarith
  have hq_eq : q = Real.pi - (p + 2 * ω) := by linarith
  -- Law of Sines
  have hlos_ABC : dist A B * Real.sin Bang = dist A C * Real.sin Cang := by
    have h := law_of_sines_of_cross_pos hCB_AB
    rw [dist_comm B A, dist_comm C A, hBCA_eq] at h
    exact h
  have hlos_ABP_1 : dist B P * Real.sin (Cang + ω) = dist A B * Real.sin x := by
    have h := law_of_sines_of_cross_pos hAP_BP
    rw [dist_comm P B, hAPB_eq] at h
    exact h
  have hlos_ABP_2 : dist A P * Real.sin (Cang + ω) = dist A B * Real.sin p := by
    have h := law_of_sines_of_cross_pos hPB_AB
    rw [dist_comm B A, dist_comm P A, hAPB_eq] at h
    exact h.symm
  have hlos_APC_1 : dist C P * Real.sin (Bang + ω) = dist A C * Real.sin y := by
    have h := law_of_sines_of_cross_pos hPA_CA
    rw [dist_comm P C, hPCA_eq, hAPC_eq] at h
    exact h.symm
  have hlos_APC_2 : dist A P * Real.sin (Bang + ω) = dist A C * Real.sin q := by
    have h := law_of_sines_of_cross_pos hCP_AP
    rw [dist_comm P A, dist_comm C A, hPCA_eq, hAPC_eq] at h
    exact h
  -- Positive distances
  have hAB_pos : 0 < dist A B := dist_pos.mpr (by
    intro heq
    have : B - A = 0 := sub_eq_zero.mpr heq.symm
    exact cross_ne_zero_left hcross this)
  have hAC_pos : 0 < dist A C := dist_pos.mpr (by
    intro heq
    have : C - A = 0 := sub_eq_zero.mpr heq.symm
    exact cross_ne_zero_right hcross this)
  have hAP_pos : 0 < dist A P := dist_pos.mpr (by
    intro heq
    have : P - A = 0 := sub_eq_zero.mpr heq.symm
    exact cross_ne_zero_right hBA_PA this)
  -- Equation (3)
  have h3 : Real.sin Cang * Real.sin p * Real.sin (Bang + ω) =
      Real.sin Bang * Real.sin q * Real.sin (Cang + ω) := by
    have hmul : dist A P * (Real.sin Cang * Real.sin p * Real.sin (Bang + ω)) =
        dist A P * (Real.sin Bang * Real.sin q * Real.sin (Cang + ω)) := by
      calc dist A P * (Real.sin Cang * Real.sin p * Real.sin (Bang + ω))
          = (dist A P * Real.sin (Bang + ω)) * Real.sin Cang * Real.sin p := by ring
        _ = (dist A C * Real.sin q) * Real.sin Cang * Real.sin p := by rw [hlos_APC_2]
        _ = (dist A C * Real.sin Cang) * Real.sin p * Real.sin q := by ring
        _ = (dist A B * Real.sin Bang) * Real.sin p * Real.sin q := by rw [← hlos_ABC]
        _ = (dist A B * Real.sin p) * Real.sin Bang * Real.sin q := by ring
        _ = (dist A P * Real.sin (Cang + ω)) * Real.sin Bang * Real.sin q := by rw [← hlos_ABP_2]
        _ = dist A P * (Real.sin Bang * Real.sin q * Real.sin (Cang + ω)) := by ring
    exact mul_left_cancel₀ hAP_pos.ne' hmul
  -- Trig identity (7)
  have h7 := trig_id_7 p Bang Cang ω
  -- Equation (6)
  have h6 : Real.sin (p + Cang + 2 * ω) * Real.sin Bang = Real.sin (p - Bang) * Real.sin Cang := by
    have hsinq : Real.sin q = Real.sin (p + 2 * ω) := by
      rw [hq_eq, Real.sin_pi_sub]
    have hrhs : Real.sin Bang * Real.sin (p + 2 * ω) * Real.sin (Cang + ω) -
        Real.sin Cang * Real.sin p * Real.sin (Bang + ω) = 0 := by
      rw [← hsinq]
      linarith
    rw [hrhs] at h7
    rcases mul_eq_zero.mp h7 with h0 | h0
    · exact absurd h0 hsinω_pos.ne'
    · linarith
  -- Equation (5)
  have h5 : Real.sin (p + Cang + ω) * Real.sin (Bang + ω) =
      Real.sin (p + ω - Bang) * Real.sin (Cang + ω) := by
    have hdiff := trig_id_5 p Bang Cang ω
    linarith
  -- Equation (2)
  have h2 : Real.sin x * Real.sin (Bang + ω) = Real.sin y * Real.sin (Cang + ω) := by
    rw [hx_eq, Real.sin_pi_sub, hy_eq]
    exact h5
  -- Equation (1): dist A B * dist C P = dist A C * dist B P
  have hratio : dist A B * dist C P = dist A C * dist B P := by
    have hmul : (dist A B * dist C P) * (Real.sin (Bang + ω) * Real.sin (Cang + ω)) =
        (dist A C * dist B P) * (Real.sin (Bang + ω) * Real.sin (Cang + ω)) := by
      calc (dist A B * dist C P) * (Real.sin (Bang + ω) * Real.sin (Cang + ω))
          = dist A B * (dist C P * Real.sin (Bang + ω)) * Real.sin (Cang + ω) := by ring
        _ = dist A B * (dist A C * Real.sin y) * Real.sin (Cang + ω) := by rw [hlos_APC_1]
        _ = dist A B * dist A C * (Real.sin y * Real.sin (Cang + ω)) := by ring
        _ = dist A B * dist A C * (Real.sin x * Real.sin (Bang + ω)) := by rw [← h2]
        _ = dist A C * (dist A B * Real.sin x) * Real.sin (Bang + ω) := by ring
        _ = dist A C * (dist B P * Real.sin (Cang + ω)) * Real.sin (Bang + ω) := by rw [← hlos_ABP_1]
        _ = (dist A C * dist B P) * (Real.sin (Bang + ω) * Real.sin (Cang + ω)) := by ring
    exact mul_right_cancel₀ (mul_pos hsinAPC_pos hsinAPB_pos).ne' hmul
  -- Construct X
  set sB := dist P B + dist B A
  set sC := dist P C + dist C A
  have hsB_pos : 0 < sB := by
    have h1 : 0 ≤ dist P B := dist_nonneg
    have h2' : 0 < dist B A := by rw [dist_comm]; exact hAB_pos
    linarith
  have hsC_pos : 0 < sC := by
    have h1 : 0 ≤ dist P C := dist_nonneg
    have h2' : 0 < dist C A := by rw [dist_comm]; exact hAC_pos
    linarith
  have hSB_pos : 0 < dist P B + dist B A + dist A P := by linarith [hAP_pos]
  have hSC_pos : 0 < dist P C + dist C A + dist A P := by linarith [hAP_pos]
  set X : Plane := sB⁻¹ • (dist P B • A + dist B A • P)
  refine ⟨X, ?_, ?_, ?_⟩
  · exact onLine_seg A P (dist P B) (dist B A) hsB_pos.ne'
  · exact onLine_incenter A P B (dist P B) (dist B A) (dist A P) hsB_pos.ne' hSB_pos.ne'
  · have hcross_dist : dist P B * dist C A = dist P C * dist B A := by
      rw [dist_comm C A, dist_comm B A, dist_comm P C, dist_comm P B]
      linarith [hratio]
    have hX_C : X = sC⁻¹ • (dist P C • A + dist C A • P) :=
      weighted_eq_of_cross_mul A P (dist P B) (dist B A) (dist P C) (dist C A)
        hsB_pos.ne' hsC_pos.ne' hcross_dist
    rw [hX_C]
    exact onLine_incenter A P C (dist P C) (dist C A) (dist A P) hsC_pos.ne' hSC_pos.ne'

public theorem imo_1996_p2 : statement := by
  intro A B C P hnc hins hang
  rcases lt_or_gt_of_ne hnc with hlt | hgt
  · have hcross' : 0 < cross (C - A) (B - A) := by
      have heq : cross (C - A) (B - A) = -cross (B - A) (C - A) := by
        simp only [cross]
        ring
      linarith
    have hins' : insideTriangle A C B P := by
      rcases hins with ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩
      refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
      rw [hP]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rcases main_pos A C B P hcross' hins' hang.symm with ⟨X, h1, h2, h3⟩
    exact ⟨X, h1, h3, h2⟩
  · exact main_pos A B C P hgt hins hang

end Imo1996P2
