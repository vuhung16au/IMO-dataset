/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2018/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2018P1` -> `Imo2018P1`; `public theorem main`
-> `public theorem imo_2018_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Imo2018P1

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

/-- A non-degenerate acute-angled triangle. -/
@[expose] public noncomputable def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    angleAt A B C < Real.pi / 2 ∧
    angleAt B C A < Real.pi / 2 ∧
    angleAt C A B < Real.pi / 2

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- The point `P` lies on the open segment `AB`. -/
@[expose] public def onOpenSegment (P A B : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ P = (1 - t) • A + t • B

/-- `F` lies on the minor arc `AB` of the circle with centre `O` through `A`.
For an acute triangle, `O` is not on the line `AB`, and the minor arc `AB` is
precisely the part of the circle on the side of `AB` opposite to `O`. -/
@[expose] public noncomputable def onMinorArc (O A B F : Plane) : Prop :=
  dist O F = dist O A ∧
    cross (B - A) (F - A) * cross (B - A) (O - A) < 0

/-- Complete statement of IMO 2018 Problem 1.

`Γ` is represented by its circumcentre `O` and radius `OA`. Points `D` and `E`
lie on the open segments `AB` and `AC`, with `AD = AE`. Strict interiority is
the intended reading of the official hypotheses: the perpendicular bisectors
of `BD` and `CE` require `D ≠ B` and `E ≠ C`, and the line `DE` requires
`D ≠ E`, which for `D ∈ AB`, `E ∈ AC` forces `D, E ≠ A`. Without it, `D = B`
would make `FB = FD` vacuous and would allow an arbitrary point `F` on the
minor arc `AB`, a false statement. `F` is the point of the perpendicular
bisector of `BD` on the minor arc `AB` (encoded by `FB = FD`), and `G` is the
point of the perpendicular bisector of `CE` on the minor arc `AC` (encoded by
`GC = GE`).
The conclusion `cross (E - D) (G - F) = 0` says that `DE` and `FG` are
parallel or coincide, matching the official parenthetical. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E F G O : Plane,
    acuteTriangle A B C →
    isCircumcenter O A B C →
    onOpenSegment D A B →
    onOpenSegment E A C →
    dist A D = dist A E →
    0 < dist A D →
    onMinorArc O A B F →
    dist F B = dist F D →
    onMinorArc O A C G →
    dist G C = dist G E →
    cross (E - D) (G - F) = 0

private lemma inner_eq (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

private lemma dist_sq_eq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

private lemma inner_pos_of_angle_lt_pi_div_two {x y : Plane}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (h : InnerProductGeometry.angle x y < Real.pi / 2) :
    0 < inner ℝ x y := by
  have hcos : 0 < Real.cos (InnerProductGeometry.angle x y) :=
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [InnerProductGeometry.angle_nonneg x y, Real.pi_pos], h⟩
  rw [InnerProductGeometry.cos_angle] at hcos
  have hnorm : 0 < ‖x‖ * ‖y‖ := mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
  exact (div_pos_iff_of_pos_right hnorm).mp hcos

private lemma cross_smul_left (c : ℝ) (u v : Plane) :
    cross (c • u) v = c * cross u v := by
  simp [cross]
  ring

private lemma cross_sub_right (u v w : Plane) :
    cross u (v - w) = cross u v - cross u w := by
  simp [cross]
  ring

private lemma circumcenter_opposite_sides {A B C O : Plane}
    (hAcute : acuteTriangle A B C)
    (hCirc : isCircumcenter O A B C) :
    cross (B - A) (O - A) * cross (C - A) (O - A) < 0 := by
  rcases hAcute with ⟨hNC, hB, hC, _⟩
  rcases hCirc with ⟨_, hOA_OB, hOB_OC⟩
  have hOA_OC : dist O A = dist O C := hOA_OB.trans hOB_OC
  have hneAB : B - A ≠ 0 := by
    intro h
    apply hNC
    simp [cross, sub_eq_zero.mp h]
  have hneAC : C - A ≠ 0 := by
    intro h
    apply hNC
    simp [cross, sub_eq_zero.mp h]
  have hneBC : C - B ≠ 0 := by
    intro h
    have hBC : C = B := sub_eq_zero.mp h
    apply hNC
    simp [cross, hBC]
    ring
  have hneBA : A - B ≠ 0 := fun h => hneAB (by rw [sub_eq_zero.mp h, sub_self])
  have hneCA : A - C ≠ 0 := fun h => hneAC (by rw [sub_eq_zero.mp h, sub_self])
  have hneCB : B - C ≠ 0 := fun h => hneBC (by rw [sub_eq_zero.mp h, sub_self])
  have hAngB : 0 < inner ℝ (A - B) (C - B) :=
    inner_pos_of_angle_lt_pi_div_two hneBA hneBC hB
  have hAngC : 0 < inner ℝ (B - C) (A - C) :=
    inner_pos_of_angle_lt_pi_div_two hneCB hneCA hC
  have hd1 : dist O A ^ 2 = dist O B ^ 2 := by rw [hOA_OB]
  have hd2 : dist O A ^ 2 = dist O C ^ 2 := by rw [hOA_OC]
  rw [dist_sq_eq, dist_sq_eq] at hd1 hd2
  have hp2 : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneAB)
  have hq2 : 0 < ‖C - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneAC)
  have h1 :
      2 * (cross (B - A) (C - A) * cross (B - A) (O - A)) =
        ‖B - A‖ ^ 2 * inner ℝ (B - C) (A - C) := by
    simp only [cross, inner_eq, norm_sq_eq, PiLp.sub_apply] at hd1 hd2 ⊢
    have hid :
        2 * (((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) *
          ((B 0 - A 0) * (O 1 - A 1) - (B 1 - A 1) * (O 0 - A 0))) =
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
          ((B 0 - C 0) * (A 0 - C 0) + (B 1 - C 1) * (A 1 - C 1)) +
        ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) *
          ((O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 -
            ((O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2)) -
        ((B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1)) *
          ((O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 -
            ((O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2)) := by
      ring
    rw [sub_eq_zero.mpr hd1, sub_eq_zero.mpr hd2, mul_zero, mul_zero, add_zero, sub_zero] at hid
    exact hid
  have h2 :
      2 * (cross (C - A) (B - A) * cross (C - A) (O - A)) =
        ‖C - A‖ ^ 2 * inner ℝ (A - B) (C - B) := by
    simp only [cross, inner_eq, norm_sq_eq, PiLp.sub_apply] at hd1 hd2 ⊢
    have hid :
        2 * (((C 0 - A 0) * (B 1 - A 1) - (C 1 - A 1) * (B 0 - A 0)) *
          ((C 0 - A 0) * (O 1 - A 1) - (C 1 - A 1) * (O 0 - A 0))) =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) *
          ((A 0 - B 0) * (C 0 - B 0) + (A 1 - B 1) * (C 1 - B 1)) +
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) *
          ((O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 -
            ((O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2)) -
        ((C 0 - A 0) * (B 0 - A 0) + (C 1 - A 1) * (B 1 - A 1)) *
          ((O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 -
            ((O 0 - C 0) ^ 2 + (O 1 - C 1) ^ 2)) := by
      ring
    rw [sub_eq_zero.mpr hd1, sub_eq_zero.mpr hd2, mul_zero, mul_zero, add_zero, sub_zero] at hid
    exact hid
  have hp_pos : 0 < cross (B - A) (C - A) * cross (B - A) (O - A) := by
    have : 0 < ‖B - A‖ ^ 2 * inner ℝ (B - C) (A - C) := mul_pos hp2 hAngC
    linarith
  have hq_neg : cross (B - A) (C - A) * cross (C - A) (O - A) < 0 := by
    have hq_pos : 0 < cross (C - A) (B - A) * cross (C - A) (O - A) := by
      have : 0 < ‖C - A‖ ^ 2 * inner ℝ (A - B) (C - B) := mul_pos hq2 hAngB
      linarith
    have hswap : cross (C - A) (B - A) = - cross (B - A) (C - A) := by
      simp [cross]
      ring
    rw [hswap, neg_mul] at hq_pos
    linarith
  have hprod :
      (cross (B - A) (C - A)) ^ 2 *
        (cross (B - A) (O - A) * cross (C - A) (O - A)) < 0 := by
    nlinarith [mul_neg_of_pos_of_neg hp_pos hq_neg]
  have hnc_sq : 0 < (cross (B - A) (C - A)) ^ 2 := sq_pos_iff.mpr hNC
  nlinarith

private lemma chord_inner_eq {A B D F O : Plane} {t : ℝ}
    (ht1 : t < 1) (hD : D = (1 - t) • A + t • B)
    (hOB : dist O A = dist O B) (hFB : dist F B = dist F D) :
    2 * inner ℝ (F - O) (B - A) = t * ‖B - A‖ ^ 2 := by
  have hd1 : dist O A ^ 2 = dist O B ^ 2 := by rw [hOB]
  have hd2 : dist F B ^ 2 = dist F D ^ 2 := by rw [hFB]
  rw [dist_sq_eq, dist_sq_eq] at hd1 hd2
  simp only [inner_eq, norm_sq_eq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hD] at hd1 hd2 ⊢
  have hid :
      2 * (1 - t) * ((F 0 - O 0) * (B 0 - A 0) + (F 1 - O 1) * (B 1 - A 1)) -
        t * (1 - t) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) =
      ((F 0 - ((1 - t) * A 0 + t * B 0)) ^ 2 +
        (F 1 - ((1 - t) * A 1 + t * B 1)) ^ 2 -
        ((F 0 - B 0) ^ 2 + (F 1 - B 1) ^ 2)) -
      (1 - t) * ((O 0 - A 0) ^ 2 + (O 1 - A 1) ^ 2 -
        ((O 0 - B 0) ^ 2 + (O 1 - B 1) ^ 2)) := by
    ring
  have hzero :
      2 * (1 - t) * ((F 0 - O 0) * (B 0 - A 0) + (F 1 - O 1) * (B 1 - A 1)) =
        t * (1 - t) * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2) := by
    rw [sub_eq_zero.mpr hd1, sub_eq_zero.mpr hd2.symm, mul_zero, sub_zero] at hid
    linarith
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  nlinarith [mul_left_cancel₀ h1t (by linarith :
    (1 - t) * (2 * ((F 0 - O 0) * (B 0 - A 0) + (F 1 - O 1) * (B 1 - A 1))) =
      (1 - t) * (t * ((B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2)))]

private lemma parallel_of_circle_chords {u v f g : Plane} {L h1 : ℝ}
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1)
    (hfu : inner ℝ f u = L / 2) (hgv : inner ℝ g v = L / 2)
    (h1_eq : cross u f = h1) (h2_eq : cross v g = -h1) :
    cross (v - u) (g - f) = 0 := by
  simp only [cross, inner_eq, norm_sq_eq, PiLp.sub_apply] at hu hv hfu hgv h1_eq h2_eq ⊢
  have hf0 : f 0 = (L / 2) * u 0 - h1 * u 1 := by
    have hid : (u 0 ^ 2 + u 1 ^ 2) * f 0 =
        u 0 * (f 0 * u 0 + f 1 * u 1) - u 1 * (u 0 * f 1 - u 1 * f 0) := by ring
    rw [hu, one_mul, hfu, h1_eq] at hid
    linarith
  have hf1 : f 1 = (L / 2) * u 1 + h1 * u 0 := by
    have hid : (u 0 ^ 2 + u 1 ^ 2) * f 1 =
        u 1 * (f 0 * u 0 + f 1 * u 1) + u 0 * (u 0 * f 1 - u 1 * f 0) := by ring
    rw [hu, one_mul, hfu, h1_eq] at hid
    linarith
  have hg0 : g 0 = (L / 2) * v 0 + h1 * v 1 := by
    have hid : (v 0 ^ 2 + v 1 ^ 2) * g 0 =
        v 0 * (g 0 * v 0 + g 1 * v 1) - v 1 * (v 0 * g 1 - v 1 * g 0) := by ring
    rw [hv, one_mul, hgv, h2_eq] at hid
    linarith
  have hg1 : g 1 = (L / 2) * v 1 - h1 * v 0 := by
    have hid : (v 0 ^ 2 + v 1 ^ 2) * g 1 =
        v 1 * (g 0 * v 0 + g 1 * v 1) + v 0 * (v 0 * g 1 - v 1 * g 0) := by ring
    rw [hv, one_mul, hgv, h2_eq] at hid
    linarith
  rw [hf0, hf1, hg0, hg1]
  have hid :
      (v 0 - u 0) * ((L / 2) * v 1 - h1 * v 0 - ((L / 2) * u 1 + h1 * u 0)) -
        (v 1 - u 1) * ((L / 2) * v 0 + h1 * v 1 - ((L / 2) * u 0 - h1 * u 1)) =
      h1 * ((u 0 ^ 2 + u 1 ^ 2) - (v 0 ^ 2 + v 1 ^ 2)) := by
    ring
  rw [hid, hu, hv, sub_self, mul_zero]

public theorem imo_2018_p1 : statement := by
  intro A B C D E F G O hAcute hCirc hD hE hDE hADpos hF hFB hG hGE
  rcases hD with ⟨t, ht0, ht1, hDeq⟩
  rcases hE with ⟨s, hs0, hs1, hEeq⟩
  have hNC : noncollinear A B C := hAcute.1
  have hAB_ne : B - A ≠ 0 := by
    intro h
    apply hNC
    simp [cross, sub_eq_zero.mp h]
  have hAC_ne : C - A ≠ 0 := by
    intro h
    apply hNC
    simp [cross, sub_eq_zero.mp h]
  have hdAB_pos : 0 < dist A B := dist_pos.mpr (fun h => hAB_ne (sub_eq_zero.mpr h.symm))
  have hdAC_pos : 0 < dist A C := dist_pos.mpr (fun h => hAC_ne (sub_eq_zero.mpr h.symm))
  set L : ℝ := dist A D
  have hL_E : dist A E = L := hDE.symm
  have hAD_t : L = t * dist A B := by
    have hDA : D - A = t • (B - A) := by
      rw [hDeq]
      ext i
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [show L = dist D A from dist_comm A D, dist_eq_norm, hDA, norm_smul,
      Real.norm_of_nonneg ht0.le, ← dist_eq_norm, dist_comm]
  have hAE_s : L = s * dist A C := by
    have hEA : E - A = s • (C - A) := by
      rw [hEeq]
      ext i
      simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [← hL_E, show dist A E = dist E A from dist_comm A E, dist_eq_norm, hEA, norm_smul,
      Real.norm_of_nonneg hs0.le, ← dist_eq_norm, dist_comm]
  set u : Plane := (dist A B)⁻¹ • (B - A)
  set v : Plane := (dist A C)⁻¹ • (C - A)
  have hu_norm : ‖u‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdAB_pos.le),
      show ‖B - A‖ = dist A B from by rw [dist_comm, dist_eq_norm],
      inv_mul_cancel₀ hdAB_pos.ne', one_pow]
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdAC_pos.le),
      show ‖C - A‖ = dist A C from by rw [dist_comm, dist_eq_norm],
      inv_mul_cancel₀ hdAC_pos.ne', one_pow]
  have hED : E - D = L • (v - u) := by
    have hDA : D - A = L • u := by
      rw [hAD_t, hDeq]
      ext i
      simp [u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : dist A B ≠ 0 := hdAB_pos.ne'
      field_simp
      ring
    have hEA : E - A = L • v := by
      rw [hAE_s, hEeq]
      ext i
      simp [v, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hne : dist A C ≠ 0 := hdAC_pos.ne'
      field_simp
      ring
    calc
      E - D = (E - A) - (D - A) := by abel
      _ = L • v - L • u := by rw [hEA, hDA]
      _ = L • (v - u) := by rw [smul_sub]
  have hfu : inner ℝ (F - O) u = L / 2 := by
    have hch := chord_inner_eq ht1 hDeq hCirc.2.1 hFB
    have hnormAB : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
    have hinner : inner ℝ (F - O) (B - A) = t * dist A B ^ 2 / 2 := by
      rw [hnormAB] at hch
      linarith
    rw [inner_smul_right, hinner, hAD_t]
    have hne : dist A B ≠ 0 := hdAB_pos.ne'
    field_simp
  have hgv : inner ℝ (G - O) v = L / 2 := by
    have hOC : dist O A = dist O C := hCirc.2.1.trans hCirc.2.2
    have hch := chord_inner_eq hs1 hEeq hOC hGE
    have hnormAC : ‖C - A‖ = dist A C := by rw [dist_comm, dist_eq_norm]
    have hinner : inner ℝ (G - O) (C - A) = s * dist A C ^ 2 / 2 := by
      rw [hnormAC] at hch
      linarith
    rw [inner_smul_right, hinner, hAE_s]
    have hne : dist A C ≠ 0 := hdAC_pos.ne'
    field_simp
  set h1 : ℝ := cross u (F - O)
  set h2 : ℝ := cross v (G - O)
  have hh_sq : h1 ^ 2 = h2 ^ 2 := by
    have hf_sq : ‖F - O‖ ^ 2 = (L / 2) ^ 2 + h1 ^ 2 := by
      have hid : ‖u‖ ^ 2 * ‖F - O‖ ^ 2 =
          (inner ℝ (F - O) u) ^ 2 + (cross u (F - O)) ^ 2 := by
        simp [cross, inner_eq, norm_sq_eq]
        ring
      rw [hu_norm, one_mul, hfu] at hid
      exact hid
    have hg_sq : ‖G - O‖ ^ 2 = (L / 2) ^ 2 + h2 ^ 2 := by
      have hid : ‖v‖ ^ 2 * ‖G - O‖ ^ 2 =
          (inner ℝ (G - O) v) ^ 2 + (cross v (G - O)) ^ 2 := by
        simp [cross, inner_eq, norm_sq_eq]
        ring
      rw [hv_norm, one_mul, hgv] at hid
      exact hid
    have hFO_GO : ‖F - O‖ ^ 2 = ‖G - O‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm F O, dist_comm G O, hF.1, hG.1]
    linarith
  have h12_neg : h1 * h2 < 0 := by
    have hF_sign : cross u (F - A) * cross u (O - A) < 0 := by
      have hF2 := hF.2
      simp only [u, cross_smul_left]
      have hd2 : 0 < (dist A B)⁻¹ * (dist A B)⁻¹ :=
        mul_pos (inv_pos.mpr hdAB_pos) (inv_pos.mpr hdAB_pos)
      nlinarith
    have hG_sign : cross v (G - A) * cross v (O - A) < 0 := by
      have hG2 := hG.2
      simp only [v, cross_smul_left]
      have hd2 : 0 < (dist A C)⁻¹ * (dist A C)⁻¹ :=
        mul_pos (inv_pos.mpr hdAC_pos) (inv_pos.mpr hdAC_pos)
      nlinarith
    have hFO_sign : h1 * cross u (O - A) < 0 := by
      have hdecomp : h1 = cross u (F - A) - cross u (O - A) := by
        have : F - O = (F - A) - (O - A) := by abel
        rw [show h1 = cross u (F - O) from rfl, this, cross_sub_right]
      rw [hdecomp]
      nlinarith [sq_nonneg (cross u (O - A))]
    have hGO_sign : h2 * cross v (O - A) < 0 := by
      have hdecomp : h2 = cross v (G - A) - cross v (O - A) := by
        have : G - O = (G - A) - (O - A) := by abel
        rw [show h2 = cross v (G - O) from rfl, this, cross_sub_right]
      rw [hdecomp]
      nlinarith [sq_nonneg (cross v (O - A))]
    have huv_O : cross u (O - A) * cross v (O - A) < 0 := by
      have hO := circumcenter_opposite_sides hAcute hCirc
      simp only [u, v, cross_smul_left]
      have hd2 : 0 < (dist A B)⁻¹ * (dist A C)⁻¹ :=
        mul_pos (inv_pos.mpr hdAB_pos) (inv_pos.mpr hdAC_pos)
      nlinarith
    have hprod : (h1 * cross u (O - A)) * (h2 * cross v (O - A)) > 0 :=
      mul_pos_of_neg_of_neg hFO_sign hGO_sign
    nlinarith
  have hh2 : h2 = -h1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq h1 h2 hh_sq with h | h
    · exfalso
      rw [← h] at h12_neg
      nlinarith [sq_nonneg h1]
    · linarith
  have hcross_uv : cross (v - u) (G - F) = 0 := by
    have hGF : G - F = (G - O) - (F - O) := by abel
    rw [hGF]
    exact parallel_of_circle_chords hu_norm hv_norm hfu hgv rfl hh2
  rw [hED, cross_smul_left, hcross_uv, mul_zero]

end Imo2018P1
