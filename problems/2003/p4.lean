/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2003/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2003P4` -> `Imo2003P4`; `public theorem main`
-> `public theorem imo_2003_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Field
public import Mathlib.Tactic.Positivity

open scoped InnerProductSpace RealInnerProductSpace

namespace Imo2003P4

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The signed orientation of the ordered triple `A, B, C`. -/
@[expose] public def orient (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- The angle at the first argument `V` between the rays `V → A` and `V → B`. -/
@[expose] public noncomputable def angleAt (V A B : Plane) : ℝ :=
  InnerProductGeometry.angle (A - V) (B - V)

/-- `X` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B X : Plane) : Prop :=
  ∃ t : ℝ, X = (1 - t) • A + t • B

/-- The four points `A, B, C, D` lie on one circle (in some order). -/
@[expose] public noncomputable def concyclic4 (A B C D : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r ∧ dist O D = r

/-- The four points occur on their common circle in the cyclic order
`A, B, C, D` (or its reverse). -/
@[expose] public def cyclicOrder4 (A B C D : Plane) : Prop :=
  (0 < orient A B C ∧ 0 < orient B C D ∧
      0 < orient C D A ∧ 0 < orient D A B) ∨
    (orient A B C < 0 ∧ orient B C D < 0 ∧
      orient C D A < 0 ∧ orient D A B < 0)

/-- `A B C D` is a cyclic quadrilateral with vertices in the stated cyclic
order. -/
@[expose] public noncomputable def cyclicQuadrilateral (A B C D : Plane) : Prop :=
  concyclic4 A B C D ∧ cyclicOrder4 A B C D

/-- `P` is the foot of the perpendicular from `D` to the line `AB`. -/
@[expose] public noncomputable def footOnLine (D A B P : Plane) : Prop :=
  onLine A B P ∧ dot (D - P) (B - A) = 0

/-- `X` lies strictly inside the angle at `V` spanned by the rays `V → A` and
`V → B`: it is a positive linear combination of the two ray vectors. -/
@[expose] public noncomputable def inAngle (V A B X : Plane) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    X - V = α • (A - V) + β • (B - V)

/-- `X` lies on the internal angle bisector at `V` of the angle spanned by
`V → A` and `V → B`: it lies inside the angle and makes equal angles with the
two sides. -/
@[expose] public noncomputable def onInternalAngleBisector
    (V A B X : Plane) : Prop :=
  inAngle V A B X ∧ angleAt V A X = angleAt V X B

/-- Complete statement of IMO 2003 Problem 4.

`A B C D` is a cyclic quadrilateral in cyclic order. The points `P`, `Q`,
`R` are the feet of the perpendiculars from `D` to `AB`, `BC`, `CA`
respectively. The conclusion states that `RP = RQ` if and only if there is a
point `X` on the line `AC` lying on both internal angle bisectors, namely
the bisector of `∠ABC` and the bisector of `∠CDA`. The calls
`onInternalAngleBisector B A C X` and `onInternalAngleBisector D C A X`
encode those two bisectors with the vertex as the first argument. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D P Q R : Plane,
    cyclicQuadrilateral A B C D →
    footOnLine D A B P →
    footOnLine D B C Q →
    footOnLine D C A R →
    (dist R P = dist R Q ↔
      ∃ X : Plane, onLine A C X ∧
        onInternalAngleBisector B A C X ∧
        onInternalAngleBisector D C A X)

/-! ### Proof-stage auxiliary lemmas -/

private lemma dot_eq_inner (u v : Plane) : dot u v = ⟪u, v⟫_ℝ := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]

private lemma gram_identity (u v z : Plane) :
    (dot z u) ^ 2 * dot v v + (dot z v) ^ 2 * dot u u
        - 2 * (dot z u) * (dot z v) * (dot u v)
      = dot z z * (cross u v) ^ 2 := by
  simp [dot, cross]
  ring

private lemma dot_sub_left (x y z : Plane) : dot (x - y) z = dot x z - dot y z := by
  simp [dot]
  ring

private lemma dot_smul_left (r : ℝ) (x y : Plane) : dot (r • x) y = r * dot x y := by
  simp [dot]
  ring

private lemma foot_dist_zero {u v z P Q : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (hPline : ∃ t : ℝ, P = t • u) (hPdot : dot (z - P) u = 0)
    (hQline : ∃ s : ℝ, Q = s • v) (hQdot : dot (z - Q) v = 0) :
    ‖P - Q‖ = ‖z‖ * |cross u v| / (‖u‖ * ‖v‖) := by
  obtain ⟨t, rfl⟩ := hPline
  obtain ⟨s, rfl⟩ := hQline
  have hu2 : 0 < dot u u := by
    rw [← norm_sq_eq_dot]
    exact pow_pos (norm_pos_iff.mpr hu) 2
  have hv2 : 0 < dot v v := by
    rw [← norm_sq_eq_dot]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hPdot' : t * dot u u = dot z u := by
    have h := hPdot
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
    have h' : (z 0 - t * u 0) * u 0 + (z 1 - t * u 1) * u 1 = 0 := h
    simp only [dot]
    nlinarith [h']
  have hQdot' : s * dot v v = dot z v := by
    have h := hQdot
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h
    have h' : (z 0 - s * v 0) * v 0 + (z 1 - s * v 1) * v 1 = 0 := h
    simp only [dot]
    nlinarith [h']
  have htsub : t • u - s • v = (dot z u / dot u u) • u - (dot z v / dot v v) • v := by
    have htu : t = dot z u / dot u u := by
      field_simp [ne_of_gt hu2]
      linarith
    have hsv : s = dot z v / dot v v := by
      field_simp [ne_of_gt hv2]
      linarith
    rw [htu, hsv]
  have hsq : ‖(dot z u / dot u u) • u - (dot z v / dot v v) • v‖ ^ 2
      = dot z z * (cross u v) ^ 2 / (dot u u * dot v v) := by
    rw [norm_sq_eq_dot]
    have hexpand : dot ((dot z u / dot u u) • u - (dot z v / dot v v) • v)
        ((dot z u / dot u u) • u - (dot z v / dot v v) • v)
        = (dot z u / dot u u) ^ 2 * dot u u
          + (dot z v / dot v v) ^ 2 * dot v v
          - 2 * (dot z u / dot u u) * (dot z v / dot v v) * dot u v := by
      simp [dot]
      ring
    rw [hexpand]
    have hg := gram_identity u v z
    have hu2n : dot u u ≠ 0 := ne_of_gt hu2
    have hv2n : dot v v ≠ 0 := ne_of_gt hv2
    field_simp [hu2n, hv2n]
    linarith [hg]
  have hright_nonneg : 0 ≤ ‖z‖ * |cross u v| / (‖u‖ * ‖v‖) := by
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  have hright_sq : (‖z‖ * |cross u v| / (‖u‖ * ‖v‖)) ^ 2
      = dot z z * (cross u v) ^ 2 / (dot u u * dot v v) := by
    rw [← norm_sq_eq_dot u, ← norm_sq_eq_dot v, ← norm_sq_eq_dot z]
    rw [div_pow, mul_pow, mul_pow, sq_abs]
  rw [htsub]
  exact (sq_eq_sq₀ (norm_nonneg _) hright_nonneg).mp (hsq.trans hright_sq.symm)

private lemma dot_neg_right (x y : Plane) : dot x (-y) = -dot x y := by
  simp [dot]
  ring

private lemma footOnLine_comm {D A B P : Plane} :
    footOnLine D A B P ↔ footOnLine D B A P := by
  constructor
  · rintro ⟨⟨t, ht⟩, hdot⟩
    refine ⟨⟨1 - t, ?_⟩, ?_⟩
    · rw [ht]
      module
    · rw [show A - B = -(B - A) by abel, dot_neg_right, neg_eq_zero]
      exact hdot
  · rintro ⟨⟨t, ht⟩, hdot⟩
    refine ⟨⟨1 - t, ?_⟩, ?_⟩
    · rw [ht]
      module
    · rw [show B - A = -(A - B) by abel, dot_neg_right, neg_eq_zero]
      exact hdot

private lemma foot_dist_eq {V A B D P Q : Plane}
    (hVA : V ≠ A) (hVB : V ≠ B)
    (hP : footOnLine D V A P) (hQ : footOnLine D V B Q) :
    dist P Q = dist V D * |orient V A B| / (dist V A * dist V B) := by
  let u : Plane := A - V
  let v : Plane := B - V
  let z : Plane := D - V
  let P' : Plane := P - V
  let Q' : Plane := Q - V
  have hu : u ≠ 0 := by
    dsimp [u]
    exact sub_ne_zero.mpr (Ne.symm hVA)
  have hv : v ≠ 0 := by
    dsimp [v]
    exact sub_ne_zero.mpr (Ne.symm hVB)
  have hPline : ∃ t : ℝ, P' = t • u := by
    obtain ⟨t, ht⟩ := hP.1
    refine ⟨t, ?_⟩
    dsimp [P', u]
    rw [ht]
    module
  have hPdot : dot (z - P') u = 0 := by
    have hEq : z - P' = D - P := by dsimp [z, P']; abel
    rw [hEq]
    exact hP.2
  have hQline : ∃ s : ℝ, Q' = s • v := by
    obtain ⟨s, hs⟩ := hQ.1
    refine ⟨s, ?_⟩
    dsimp [Q', v]
    rw [hs]
    module
  have hQdot : dot (z - Q') v = 0 := by
    have hEq : z - Q' = D - Q := by dsimp [z, Q']; abel
    rw [hEq]
    exact hQ.2
  have hzero := foot_dist_zero hu hv hPline hPdot hQline hQdot
  have hdiff : P' - Q' = P - Q := by dsimp [P', Q']; abel
  rw [hdiff] at hzero
  have hzdist : ‖z‖ = dist V D := by
    dsimp [z]
    rw [dist_comm, dist_eq_norm]
  have hudist : ‖u‖ = dist V A := by
    dsimp [u]
    rw [dist_comm, dist_eq_norm]
  have hvdist : ‖v‖ = dist V B := by
    dsimp [v]
    rw [dist_comm, dist_eq_norm]
  have horient : cross u v = orient V A B := by
    dsimp [u, v, orient]
  rw [hzdist, hudist, hvdist, horient] at hzero
  rw [dist_eq_norm]
  exact hzero

private lemma dot_add_left (x y z : Plane) : dot (x + y) z = dot x z + dot y z := by
  simp [dot]
  ring

private lemma dot_add_right (x y z : Plane) : dot x (y + z) = dot x y + dot x z := by
  simp [dot]
  ring

private lemma dot_smul_right (r : ℝ) (x y : Plane) : dot x (r • y) = r * dot x y := by
  simp [dot]
  ring

private lemma dot_sq_add_cross_sq (u v : Plane) :
    (dot u v) ^ 2 + (cross u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_dot u, norm_sq_eq_dot v]
  simp [dot, cross]
  ring

private lemma dot_lt_norm_mul_norm_of_cross_ne_zero {u v : Plane} (h : cross u v ≠ 0) :
    dot u v < ‖u‖ * ‖v‖ := by
  have hsq := dot_sq_add_cross_sq u v
  have hc2 : 0 < (cross u v) ^ 2 := sq_pos_of_ne_zero h
  have hlt_sq : (dot u v) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
    have hdiff : (‖u‖ * ‖v‖) ^ 2 - (dot u v) ^ 2 = (cross u v) ^ 2 := by nlinarith [hsq]
    nlinarith [hdiff, hc2]
  exact (abs_lt_of_sq_lt_sq' hlt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))).2

private lemma ne_of_orient_ne_zero {P Q R : Plane} (h : orient P Q R ≠ 0) :
    P ≠ Q ∧ P ≠ R ∧ Q ≠ R := by
  constructor
  · intro hPQ
    apply h
    rw [hPQ]
    simp [orient, cross]
  constructor
  · intro hPR
    apply h
    rw [hPR]
    simp [orient, cross]
  · intro hQR
    apply h
    rw [hQR]
    simp [orient, cross]
    ring

private lemma angle_eq_iff_dot_ratio {u v u' v' : Plane} :
    InnerProductGeometry.angle u v = InnerProductGeometry.angle u' v' ↔
      dot u v / (‖u‖ * ‖v‖) = dot u' v' / (‖u'‖ * ‖v'‖) := by
  have hb_uv : |dot u v / (‖u‖ * ‖v‖)| ≤ 1 := by
    simpa [dot_eq_inner] using abs_real_inner_div_norm_mul_norm_le_one u v
  have hb_uv' : |dot u' v' / (‖u'‖ * ‖v'‖)| ≤ 1 := by
    simpa [dot_eq_inner] using abs_real_inner_div_norm_mul_norm_le_one u' v'
  constructor
  · intro h
    unfold InnerProductGeometry.angle at h
    simp only [← dot_eq_inner] at h
    exact (Real.arccos_inj (abs_le.mp hb_uv).1 (abs_le.mp hb_uv).2
      (abs_le.mp hb_uv').1 (abs_le.mp hb_uv').2).mp h
  · intro h
    unfold InnerProductGeometry.angle
    simp only [← dot_eq_inner, h]

private lemma ratio_algebra {a b c d t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht0 : 0 < t) (ht1 : t < 1) (hd : d < a * c) :
    ((1 - t) * a ^ 2 + t * d) / (a * b) = ((1 - t) * d + t * c ^ 2) / (b * c)
      ↔ t / (1 - t) = a / c := by
  have h1t : 0 < 1 - t := by linarith
  have hdne : a * c - d ≠ 0 := by linarith
  constructor
  · intro h
    have h2 : ((1 - t) * a ^ 2 + t * d) * c = a * ((1 - t) * d + t * c ^ 2) := by
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc] at h
      exact h
    have h3 : (a * c - d) * ((1 - t) * a - t * c) = 0 := by nlinarith [h2]
    have h4 : (1 - t) * a - t * c = 0 := (mul_eq_zero.mp h3).resolve_left hdne
    field_simp [ne_of_gt hc, ne_of_gt h1t]
    nlinarith [h4]
  · intro h
    have h2 : t * c = a * (1 - t) := by
      field_simp [ne_of_gt hc, ne_of_gt h1t] at h
      nlinarith [h]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hc]
    nlinarith [h2]

private lemma bisector_ratio_iff {V A C X : Plane}
    (hVA : V ≠ A) (hVC : V ≠ C) (hVAC : orient V A C ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hX : X = (1 - t) • A + t • C) :
    onInternalAngleBisector V A C X ↔ t / (1 - t) = dist V A / dist V C := by
  let u : Plane := A - V
  let v : Plane := C - V
  let w : Plane := X - V
  have hu : u ≠ 0 := by
    dsimp [u]
    exact sub_ne_zero.mpr (Ne.symm hVA)
  have hv : v ≠ 0 := by
    dsimp [v]
    exact sub_ne_zero.mpr (Ne.symm hVC)
  have hvac : cross u v ≠ 0 := by
    dsimp [u, v, orient] at hVAC
    exact hVAC
  have hw_eq : w = (1 - t) • u + t • v := by
    dsimp [u, v, w]
    rw [hX]
    module
  have hw : w ≠ 0 := by
    intro h0
    have hc : cross w u = 0 := by
      rw [h0]
      simp [cross]
    have hc2 : cross w u = -t * cross u v := by
      rw [hw_eq]
      simp [cross]
      ring
    rw [hc2] at hc
    have hprod : t * cross u v = 0 := by linarith
    exact hvac ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt ht0))
  have hin : inAngle V A C X := by
    refine ⟨1 - t, t, by linarith, ht0, ?_⟩
    simpa [u, v, w] using hw_eq
  have hbis : onInternalAngleBisector V A C X ↔ angleAt V A X = angleAt V X C := by
    unfold onInternalAngleBisector
    rw [and_iff_right hin]
  have hangle_iff : (angleAt V A X = angleAt V X C) ↔
      dot u w / (‖u‖ * ‖w‖) = dot w v / (‖w‖ * ‖v‖) := by
    have h1 : angleAt V A X = InnerProductGeometry.angle u w := rfl
    have h2 : angleAt V X C = InnerProductGeometry.angle w v := rfl
    rw [h1, h2]
    exact angle_eq_iff_dot_ratio
  have hduw : dot u w = (1 - t) * dot u u + t * dot u v := by
    rw [hw_eq]
    rw [dot_add_right, dot_smul_right, dot_smul_right]
  have hdwv : dot w v = (1 - t) * dot u v + t * dot v v := by
    rw [hw_eq]
    rw [dot_add_left, dot_smul_left, dot_smul_left]
  have hU2 : dot u u = ‖u‖ ^ 2 := (norm_sq_eq_dot u).symm
  have hV2 : dot v v = ‖v‖ ^ 2 := (norm_sq_eq_dot v).symm
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hc : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hd : dot u v < ‖u‖ * ‖v‖ := dot_lt_norm_mul_norm_of_cross_ne_zero hvac
  have hr := ratio_algebra (a := ‖u‖) (b := ‖w‖) (c := ‖v‖) (d := dot u v) (t := t)
    ha hb hc ht0 ht1 hd
  have hu_dist : ‖u‖ = dist V A := by
    dsimp [u]
    rw [dist_comm, dist_eq_norm]
  have hv_dist : ‖v‖ = dist V C := by
    dsimp [v]
    rw [dist_comm, dist_eq_norm]
  rw [hbis, hangle_iff, hduw, hdwv, hU2, hV2, hr, hu_dist, hv_dist]

private lemma cross_add_left (x y z : Plane) : cross (x + y) z = cross x z + cross y z := by
  simp [cross]
  ring

private lemma cross_add_right (x y z : Plane) : cross x (y + z) = cross x y + cross x z := by
  simp [cross]
  ring

private lemma cross_smul_left (r : ℝ) (x y : Plane) : cross (r • x) y = r * cross x y := by
  simp [cross]
  ring

private lemma cross_smul_right (r : ℝ) (x y : Plane) : cross x (r • y) = r * cross x y := by
  simp [cross]
  ring

private lemma cross_self (x : Plane) : cross x x = 0 := by
  simp [cross]
  ring

private lemma cross_zero_left (v : Plane) : cross 0 v = 0 := by
  simp [cross]

private lemma cross_zero_right (u : Plane) : cross u 0 = 0 := by
  simp [cross]

private lemma orient_swap (P Q R : Plane) : orient Q P R = -orient P Q R := by
  simp [orient, cross]
  ring

private lemma orient_CBA_eq_neg (A B C : Plane) : orient C B A = -orient A B C := by
  simp [orient, cross]
  ring

private lemma cyclicOrder_facts {A B C D : Plane} (h : cyclicOrder4 A B C D) :
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ C ≠ D ∧ A ≠ D ∧ orient A B C ≠ 0 := by
  have hABC : orient A B C ≠ 0 := by
    rcases h with h | h
    · linarith [h.1]
    · linarith [h.1]
  have hBCD : orient B C D ≠ 0 := by
    rcases h with h | h
    · linarith [h.2.1]
    · linarith [h.2.1]
  have hCDA : orient C D A ≠ 0 := by
    rcases h with h | h
    · linarith [h.2.2.1]
    · linarith [h.2.2.1]
  obtain ⟨hAB, hAC, hBC⟩ := ne_of_orient_ne_zero hABC
  obtain ⟨_, _, hCD⟩ := ne_of_orient_ne_zero hBCD
  obtain ⟨_, _, hDA⟩ := ne_of_orient_ne_zero hCDA
  exact ⟨hAB, hAC, hBC, hCD, hDA.symm, hABC⟩

private lemma inAngle_coeffs {V A C X : Plane} (hVAC : orient V A C ≠ 0) {t : ℝ}
    (hX : X = (1 - t) • A + t • C) (hin : inAngle V A C X) :
    0 < t ∧ t < 1 := by
  obtain ⟨α, β, hα, hβ, hlin⟩ := hin
  let u : Plane := A - V
  let v : Plane := C - V
  have hvac : cross u v ≠ 0 := by
    dsimp [u, v, orient] at hVAC
    exact hVAC
  have hw : X - V = (1 - t) • u + t • v := by
    dsimp [u, v]
    rw [hX]
    module
  have hlin' : α • u + β • v = (1 - t) • u + t • v := hlin.symm.trans hw
  have hzero : (α - (1 - t)) • u + (β - t) • v = 0 := by
    have h1 : (α - (1 - t)) • u + (β - t) • v
        = (α • u + β • v) - ((1 - t) • u + t • v) := by module
    rw [h1, hlin', sub_self]
  have hc1 : (α - (1 - t)) * cross u v = 0 := by
    have h := congrArg (fun w => cross w v) hzero
    simp only [cross_add_left, cross_smul_left, cross_self, cross_zero_left, mul_zero, add_zero] at h
    exact h
  have hc2 : (β - t) * cross u v = 0 := by
    have h := congrArg (fun w => cross u w) hzero
    simp only [cross_add_right, cross_smul_right, cross_self, cross_zero_right, mul_zero, zero_add] at h
    exact h
  have hα_eq : α = 1 - t := by
    have : α - (1 - t) = 0 := (mul_eq_zero.mp hc1).resolve_right hvac
    linarith
  have hβ_eq : β = t := by
    have : β - t = 0 := (mul_eq_zero.mp hc2).resolve_right hvac
    linarith
  constructor <;> linarith

private lemma bisector_ratio_iff_D {D A C X : Plane}
    (hDC : D ≠ C) (hDA : D ≠ A) (hDCA : orient D C A ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hX : X = (1 - t) • A + t • C) :
    onInternalAngleBisector D C A X ↔ t / (1 - t) = dist D A / dist D C := by
  have hX' : X = (1 - (1 - t)) • C + (1 - t) • A := by
    rw [hX]
    module
  have h := bisector_ratio_iff (V := D) (A := C) (C := A) hDC hDA hDCA
    (by linarith : 0 < 1 - t) (by linarith : 1 - t < 1) hX'
  have hsimp : (1 - t) / (1 - (1 - t)) = dist D C / dist D A ↔
      t / (1 - t) = dist D A / dist D C := by
    have htne : t ≠ 0 := ne_of_gt ht0
    have h1tne : 1 - t ≠ 0 := ne_of_gt (by linarith : 0 < 1 - t)
    have hDAne : dist D A ≠ 0 := ne_of_gt (dist_pos.mpr hDA)
    have hDCne : dist D C ≠ 0 := ne_of_gt (dist_pos.mpr hDC)
    rw [show 1 - (1 - t) = t by ring]
    constructor
    · intro h
      field_simp [htne, h1tne, hDAne, hDCne] at h ⊢
      nlinarith [h]
    · intro h
      field_simp [htne, h1tne, hDAne, hDCne] at h ⊢
      nlinarith [h]
  exact h.trans hsimp

private lemma feet_ratio_iff {p q r s m o : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) (ho : 0 < o) :
    s * o / (p * m) = r * o / (q * m) ↔ p * r = s * q := by
  have hpne : p ≠ 0 := ne_of_gt hp
  have hqne : q ≠ 0 := ne_of_gt hq
  have hrne : r ≠ 0 := ne_of_gt hr
  have hsne : s ≠ 0 := ne_of_gt hs
  have hmne : m ≠ 0 := ne_of_gt hm
  have hone : o ≠ 0 := ne_of_gt ho
  constructor
  · intro h
    field_simp [hpne, hqne, hrne, hsne, hmne, hone] at h
    nlinarith [h]
  · intro h
    field_simp [hpne, hqne, hrne, hsne, hmne, hone]
    nlinarith [h]

public theorem imo_2003_p4 : statement := by
  intro A B C D P Q R hcyc hP hQ hR
  obtain ⟨hAB, hAC, hBC, hCD, hAD, hABC⟩ := cyclicOrder_facts hcyc.2
  have hCDA : orient C D A ≠ 0 := by
    rcases hcyc.2 with h | h
    · linarith [h.2.2.1]
    · linarith [h.2.2.1]
  have hBA : B ≠ A := hAB.symm
  have hCB : C ≠ B := hBC.symm
  have hCA : C ≠ A := hAC.symm
  have hDC : D ≠ C := hCD.symm
  have hDA : D ≠ A := hAD.symm
  have hBAC : orient B A C ≠ 0 := by
    rw [orient_swap]
    exact neg_ne_zero.mpr hABC
  have hDCA : orient D C A ≠ 0 := by
    have hswap : orient D C A = -orient C D A := orient_swap C D A
    rw [hswap]
    exact neg_ne_zero.mpr hCDA
  have hR' : footOnLine D A C R := by
    rw [footOnLine_comm]
    exact hR
  have hQ' : footOnLine D C B Q := by
    rw [footOnLine_comm]
    exact hQ
  have hRP : dist R P = dist A D * |orient A B C| / (dist A B * dist A C) := by
    have h := foot_dist_eq (V := A) (A := B) (B := C) (D := D) (P := P) (Q := R)
      hAB hAC hP hR'
    rwa [dist_comm P R] at h
  have hRQ : dist R Q = dist C D * |orient C B A| / (dist C B * dist C A) := by
    have h := foot_dist_eq (V := C) (A := B) (B := A) (D := D) (P := Q) (Q := R)
      hCB hCA hQ' hR
    rwa [dist_comm Q R] at h
  have hCBA_abs : |orient C B A| = |orient A B C| := by
    rw [orient_CBA_eq_neg, abs_neg]
  have hRQ' : dist R Q = dist C D * |orient A B C| / (dist B C * dist A C) := by
    rw [hRQ, hCBA_abs, dist_comm C B, dist_comm C A]
  have hp : 0 < dist A B := dist_pos.mpr hAB
  have hq : 0 < dist B C := dist_pos.mpr hBC
  have hr : 0 < dist C D := dist_pos.mpr hCD
  have hs : 0 < dist A D := dist_pos.mpr hAD
  have hm : 0 < dist A C := dist_pos.mpr hAC
  have ho : 0 < |orient A B C| := abs_pos.mpr hABC
  have hfeet_iff : dist R P = dist R Q ↔
      dist A B * dist C D = dist A D * dist B C := by
    rw [hRP, hRQ']
    exact feet_ratio_iff hp hq hr hs hm ho
  have hbis_iff : (∃ X : Plane, onLine A C X ∧
      onInternalAngleBisector B A C X ∧
      onInternalAngleBisector D C A X) ↔
      dist A B * dist C D = dist A D * dist B C := by
    constructor
    · rintro ⟨X, hXline, hBbis, hDbis⟩
      obtain ⟨t, hX⟩ := hXline
      have ht := inAngle_coeffs hBAC hX hBbis.1
      obtain ⟨ht0, ht1⟩ := ht
      have hB := (bisector_ratio_iff hBA hBC hBAC ht0 ht1 hX).mp hBbis
      have hD := (bisector_ratio_iff_D hDC hDA hDCA ht0 ht1 hX).mp hDbis
      have hB' : t / (1 - t) = dist A B / dist B C := by
        rw [hB, dist_comm B A]
      have hD' : t / (1 - t) = dist A D / dist C D := by
        rw [hD, dist_comm D A, dist_comm D C]
      have hratio : dist A B / dist B C = dist A D / dist C D := hB'.symm.trans hD'
      rw [div_eq_div_iff (ne_of_gt hq) (ne_of_gt hr)] at hratio
      exact hratio
    · intro hprod
      let t : ℝ := dist A B / (dist A B + dist B C)
      have hden : 0 < dist A B + dist B C := by linarith
      have ht0 : 0 < t := div_pos hp hden
      have ht1 : t < 1 := by
        dsimp [t]
        rw [div_lt_iff₀ hden]
        linarith
      let X : Plane := (1 - t) • A + t • C
      have hX : X = (1 - t) • A + t • C := rfl
      have hXline : onLine A C X := ⟨t, hX⟩
      have ht_ratio : t / (1 - t) = dist A B / dist B C := by
        dsimp [t]
        have hdenne : dist A B + dist B C ≠ 0 := ne_of_gt hden
        have hABne : dist A B ≠ 0 := ne_of_gt hp
        have hBCne : dist B C ≠ 0 := ne_of_gt hq
        field_simp [hdenne, hABne, hBCne]
        ring
      have hB' : t / (1 - t) = dist B A / dist B C := by
        rw [ht_ratio, dist_comm B A]
      have hBbis : onInternalAngleBisector B A C X :=
        (bisector_ratio_iff hBA hBC hBAC ht0 ht1 hX).mpr hB'
      have hratio : dist A D / dist C D = dist A B / dist B C := by
        rw [div_eq_div_iff (ne_of_gt hr) (ne_of_gt hq)]
        exact hprod.symm
      have ht_ratio_D : t / (1 - t) = dist D A / dist D C := by
        calc t / (1 - t) = dist A B / dist B C := ht_ratio
          _ = dist A D / dist C D := hratio.symm
          _ = dist D A / dist D C := by rw [dist_comm A D, dist_comm C D]
      have hDbis : onInternalAngleBisector D C A X :=
        (bisector_ratio_iff_D hDC hDA hDCA ht0 ht1 hX).mpr ht_ratio_D
      exact ⟨X, hXline, hBbis, hDbis⟩
  exact hfeet_iff.trans hbis_iff.symm

end Imo2003P4
