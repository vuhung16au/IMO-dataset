/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1985/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1985P5` -> `Imo1985P5`; `public theorem main`
-> `public theorem imo_1985_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

namespace Imo1985P5

open scoped RealInnerProductSpace

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `A`, `B`, `C` are not collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `X` lies in the open segment from `A` to `B`. -/
@[expose] public def onOpenSegment (A B X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • A + t • B

/-- The non-oriented angle `∠XVY` in radians, with the vertex `V` as the
first argument. Thus `angleAt M O B` is the angle `∠OMB`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- `P,R` is the circumcircle of the non-degenerate triangle `XYZ`: the
centre is `P` and the radius is `R > 0`. -/
@[expose] public def isCircumcircle (P : Plane) (R : ℝ) (X Y Z : Plane) : Prop :=
  0 < R ∧ dist P X = R ∧ dist P Y = R ∧ dist P Z = R

/-- Complete statement of IMO 1985 Problem 5, in the coordinate model of the
Euclidean plane.

`ABC` is a non-degenerate triangle. A circle with centre `O` passes through
`A` and `C` and meets the open segments `AB` and `BC` again at `K` and `N`.
The circumcircles of `ABC` and `KBN` are required to meet at exactly the two
distinct points `B` and `M`; the two-circumference condition is encoded by
quantifying the two circles and requiring every common point to be `B` or
`M`. The conclusion is `∠OMB = π/2`. The official English PDF prints `EBN`
instead of `KBN`; `E` is not defined, and this statement uses the standard
`KBN` reading recorded in the batch audit. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C O K N M : Plane,
    noncollinear A B C →
    onOpenSegment A B K →
    onOpenSegment B C N →
    (∃ r : ℝ, 0 < r ∧ dist O A = r ∧ dist O C = r ∧
      dist O K = r ∧ dist O N = r) →
    (∃ (P Q : Plane) (R S : ℝ),
      isCircumcircle P R A B C ∧ isCircumcircle Q S K B N ∧
        M ≠ B ∧ dist P M = R ∧ dist Q M = S ∧
          ∀ X : Plane, dist P X = R ∧ dist Q X = S →
            X = B ∨ X = M) →
    angleAt M O B = Real.pi / 2

private def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

private lemma inner_eq_dot (u v : Plane) : ⟪u, v⟫ = dot u v := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [dot, mul_comm]

private lemma ext_plane {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma dist_rel {X Y B : Plane} : dist X Y = ‖(Y - B) - (X - B)‖ := by
  rw [dist_eq_norm]
  have h : (Y - B) - (X - B) = -(X - Y) := by abel
  rw [h, norm_neg]

private lemma seg_sub_left (A B K : Plane) (t : ℝ) (h : K = (1 - t) • A + t • B) :
    K - B = (1 - t) • (A - B) := by
  rw [h]
  simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
  abel

private lemma seg_sub_right (B C N : Plane) (t : ℝ) (h : N = (1 - t) • B + t • C) :
    N - B = t • (C - B) := by
  rw [h]
  simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
  abel

private lemma eq_zero_of_inner_eq_zero {a c x : Plane} (hac : cross a c ≠ 0)
    (h1 : ⟪x, a⟫ = 0) (h2 : ⟪x, c⟫ = 0) : x = 0 := by
  have h1d : x 0 * a 0 + x 1 * a 1 = 0 := by
    rw [inner_eq_dot] at h1
    simpa [dot] using h1
  have h2d : x 0 * c 0 + x 1 * c 1 = 0 := by
    rw [inner_eq_dot] at h2
    simpa [dot] using h2
  have hcross : a 0 * c 1 - a 1 * c 0 ≠ 0 := by simpa [cross] using hac
  have hx0 : x 0 = 0 := by
    have hmul : x 0 * (a 0 * c 1 - a 1 * c 0) = 0 := by
      linear_combination (c 1) * h1d - (a 1) * h2d
    exact (mul_eq_zero.mp hmul).resolve_right hcross
  have hx1 : x 1 = 0 := by
    have hmul : x 1 * (a 0 * c 1 - a 1 * c 0) = 0 := by
      linear_combination (a 0) * h2d - (c 0) * h1d
    exact (mul_eq_zero.mp hmul).resolve_right hcross
  exact ext_plane hx0 hx1

private lemma scalar_rel {a k o : Plane} {r s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk : k = s • a) (ha : ‖a - o‖ = r) (hko : ‖k - o‖ = r) :
    2 * ⟪a, o⟫ = (1 + s) * ‖a‖ ^ 2 := by
  have h2 : ‖s • a - o‖ = r := by rwa [hk] at hko
  have h1 : ‖a - o‖ ^ 2 = r ^ 2 := by rw [ha]
  have h2' : ‖s • a - o‖ ^ 2 = r ^ 2 := by rw [h2]
  rw [norm_sub_sq_real] at h1
  rw [norm_sub_sq_real] at h2'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, inner_smul_left] at h2'
  simp only [starRingEnd_apply, star_trivial] at h2'
  nlinarith [h1, h2']

private lemma circle_unit_rel {a k o : Plane} {r s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hk : k = s • a) (ha : ‖a - o‖ = r) (hko : ‖k - o‖ = r) (ha_ne : a ≠ 0) :
    2 * ⟪o, (‖a‖⁻¹) • a⟫ = ‖a‖ + ‖k‖ := by
  have hrel := scalar_rel hs0 hs1 hk ha hko
  have hk_norm : ‖k‖ = s * ‖a‖ := by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
  have hla : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha_ne
  calc 2 * ⟪o, (‖a‖⁻¹) • a⟫
      = 2 * ((‖a‖⁻¹) * ⟪o, a⟫) := by rw [inner_smul_right]
    _ = ‖a‖⁻¹ * (2 * ⟪a, o⟫) := by rw [real_inner_comm o a]; ring
    _ = ‖a‖⁻¹ * ((1 + s) * ‖a‖ ^ 2) := by rw [hrel]
    _ = (1 + s) * ‖a‖ := by field_simp [hla]
    _ = ‖a‖ + ‖k‖ := by rw [hk_norm]; ring

private lemma circum_unit_rel {p a : Plane} {R : ℝ} (hp : ‖p‖ = R) (hap : ‖a - p‖ = R)
    (ha_ne : a ≠ 0) :
    2 * ⟪p, (‖a‖⁻¹) • a⟫ = ‖a‖ := by
  have hla : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha_ne
  have h2 : 2 * ⟪a, p⟫ = ‖a‖ ^ 2 := by
    have h : ‖a - p‖ ^ 2 = ‖p‖ ^ 2 := by rw [hap, hp]
    rw [norm_sub_sq_real] at h
    linarith
  calc 2 * ⟪p, (‖a‖⁻¹) • a⟫
      = 2 * ((‖a‖⁻¹) * ⟪p, a⟫) := by rw [inner_smul_right]
    _ = ‖a‖⁻¹ * (2 * ⟪a, p⟫) := by rw [real_inner_comm p a]; ring
    _ = ‖a‖ := by rw [h2]; field_simp [hla]

private lemma circum_unit_rel_smul {q a k : Plane} {S s : ℝ} (hs0 : 0 < s)
    (hk : k = s • a) (hq : ‖q‖ = S) (hkq : ‖k - q‖ = S) (ha_ne : a ≠ 0) :
    2 * ⟪q, (‖a‖⁻¹) • a⟫ = ‖k‖ := by
  have hla : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha_ne
  have hkne : k ≠ 0 := by
    rw [hk]
    exact smul_ne_zero (ne_of_gt hs0) ha_ne
  have hrel := circum_unit_rel hq hkq hkne
  have hunit : (‖k‖⁻¹) • k = (‖a‖⁻¹) • a := by
    rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, smul_smul]
    congr 1
    field_simp [hla, ne_of_gt hs0]
  rwa [hunit] at hrel

public theorem imo_1985_p5 : statement := by
  intro A B C O K N M hnc hK hN hO hM
  obtain ⟨tK, htK0, htK1, hKeq⟩ := hK
  obtain ⟨tN, htN0, htN1, hNeq⟩ := hN
  let a : Plane := A - B
  let c : Plane := C - B
  let k : Plane := K - B
  let n : Plane := N - B
  let o : Plane := O - B
  let m : Plane := M - B
  have hk_eq : k = (1 - tK) • a := by
    dsimp [k, a]
    exact seg_sub_left A B K tK hKeq
  have hn_eq : n = tN • c := by
    dsimp [n, c]
    exact seg_sub_right B C N tN hNeq
  have hac : cross a c ≠ 0 := by
    have h := hnc
    dsimp [noncollinear] at h
    have hid : cross a c = -cross (B - A) (C - A) := by
      simp only [a, c, cross, PiLp.sub_apply]
      ring
    rw [hid]
    exact neg_ne_zero.mpr h
  have ha_ne : a ≠ 0 := by
    intro h
    apply hac
    rw [h]
    simp [cross]
  have hc_ne : c ≠ 0 := by
    intro h
    apply hac
    rw [h]
    simp [cross]
  have hs0 : 0 < 1 - tK := by linarith
  have hs1 : 1 - tK < 1 := by linarith
  obtain ⟨r, hrpos, hOA, hOC, hOK, hON⟩ := hO
  have hOA' : ‖a - o‖ = r := by
    have h := hOA
    rw [dist_rel (X := O) (Y := A) (B := B)] at h
    simpa [a, o] using h
  have hOC' : ‖c - o‖ = r := by
    have h := hOC
    rw [dist_rel (X := O) (Y := C) (B := B)] at h
    simpa [c, o] using h
  have hOK' : ‖k - o‖ = r := by
    have h := hOK
    rw [dist_rel (X := O) (Y := K) (B := B)] at h
    simpa [k, o] using h
  have hON' : ‖n - o‖ = r := by
    have h := hON
    rw [dist_rel (X := O) (Y := N) (B := B)] at h
    simpa [n, o] using h
  have hrel_a : 2 * ⟪o, (‖a‖⁻¹) • a⟫ = ‖a‖ + ‖k‖ :=
    circle_unit_rel hs0 hs1 hk_eq hOA' hOK' ha_ne
  have hrel_c : 2 * ⟪o, (‖c‖⁻¹) • c⟫ = ‖c‖ + ‖n‖ :=
    circle_unit_rel htN0 htN1 hn_eq hOC' hON' hc_ne
  obtain ⟨P, Q, R, S, hPc, hQc, hMB, hPM, hQM, hcommon⟩ := hM
  obtain ⟨hRpos, hPA0, hPB0, hPC0⟩ := hPc
  obtain ⟨hSpos, hQK0, hQB0, hQN0⟩ := hQc
  let p : Plane := P - B
  let q : Plane := Q - B
  have hp_norm : ‖p‖ = R := by
    have h := hPB0
    rw [dist_eq_norm] at h
    simpa [p] using h
  have hpA : ‖a - p‖ = R := by
    have h := hPA0
    rw [dist_rel (X := P) (Y := A) (B := B)] at h
    simpa [a, p] using h
  have hpC : ‖c - p‖ = R := by
    have h := hPC0
    rw [dist_rel (X := P) (Y := C) (B := B)] at h
    simpa [c, p] using h
  have hq_norm : ‖q‖ = S := by
    have h := hQB0
    rw [dist_eq_norm] at h
    simpa [q] using h
  have hqK : ‖k - q‖ = S := by
    have h := hQK0
    rw [dist_rel (X := Q) (Y := K) (B := B)] at h
    simpa [k, q] using h
  have hqN : ‖n - q‖ = S := by
    have h := hQN0
    rw [dist_rel (X := Q) (Y := N) (B := B)] at h
    simpa [n, q] using h
  have hp_u1 : 2 * ⟪p, (‖a‖⁻¹) • a⟫ = ‖a‖ := circum_unit_rel hp_norm hpA ha_ne
  have hp_u2 : 2 * ⟪p, (‖c‖⁻¹) • c⟫ = ‖c‖ := circum_unit_rel hp_norm hpC hc_ne
  have hq_u1 : 2 * ⟪q, (‖a‖⁻¹) • a⟫ = ‖k‖ :=
    circum_unit_rel_smul hs0 hk_eq hq_norm hqK ha_ne
  have hq_u2 : 2 * ⟪q, (‖c‖⁻¹) • c⟫ = ‖n‖ :=
    circum_unit_rel_smul htN0 hn_eq hq_norm hqN hc_ne
  have hw1 : ⟪p + q - o, (‖a‖⁻¹) • a⟫ = 0 := by
    have hlin : ⟪p + q - o, (‖a‖⁻¹) • a⟫
        = ⟪p, (‖a‖⁻¹) • a⟫ + ⟪q, (‖a‖⁻¹) • a⟫ - ⟪o, (‖a‖⁻¹) • a⟫ := by
      rw [inner_sub_left, inner_add_left]
    rw [hlin]
    linarith [hp_u1, hq_u1, hrel_a]
  have hw2 : ⟪p + q - o, (‖c‖⁻¹) • c⟫ = 0 := by
    have hlin : ⟪p + q - o, (‖c‖⁻¹) • c⟫
        = ⟪p, (‖c‖⁻¹) • c⟫ + ⟪q, (‖c‖⁻¹) • c⟫ - ⟪o, (‖c‖⁻¹) • c⟫ := by
      rw [inner_sub_left, inner_add_left]
    rw [hlin]
    linarith [hp_u2, hq_u2, hrel_c]
  have hwa : ⟪p + q - o, a⟫ = 0 := by
    have ha_eq : a = ‖a‖ • ((‖a‖⁻¹) • a) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha_ne), one_smul]
    rw [ha_eq, inner_smul_right, hw1, mul_zero]
  have hwc : ⟪p + q - o, c⟫ = 0 := by
    have hc_eq : c = ‖c‖ • ((‖c‖⁻¹) • c) := by
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc_ne), one_smul]
    rw [hc_eq, inner_smul_right, hw2, mul_zero]
  have hpq : p + q = o := by
    have hzero : p + q - o = 0 := eq_zero_of_inner_eq_zero hac hwa hwc
    exact sub_eq_zero.mp hzero
  have hmP : ‖m - p‖ = R := by
    have h := hPM
    rw [dist_rel (X := P) (Y := M) (B := B)] at h
    simpa [m, p] using h
  have hmQ : ‖m - q‖ = S := by
    have h := hQM
    rw [dist_rel (X := Q) (Y := M) (B := B)] at h
    simpa [m, q] using h
  have hm_p : 2 * ⟪m, p⟫ = ‖m‖ ^ 2 := by
    have h : ‖m - p‖ ^ 2 = ‖p‖ ^ 2 := by rw [hmP, hp_norm]
    rw [norm_sub_sq_real] at h
    linarith
  have hm_q : 2 * ⟪m, q⟫ = ‖m‖ ^ 2 := by
    have h : ‖m - q‖ ^ 2 = ‖q‖ ^ 2 := by rw [hmQ, hq_norm]
    rw [norm_sub_sq_real] at h
    linarith
  have hm_o : ⟪m, o⟫ = ⟪m, m⟫ := by
    have h : 2 * ⟪m, o⟫ = 2 * ‖m‖ ^ 2 := by
      rw [← hpq, inner_add_right, mul_add, hm_p, hm_q]
      ring
    rw [real_inner_self_eq_norm_sq]
    linarith [h]
  have hinner : ⟪o - m, -m⟫ = 0 := by
    rw [inner_neg_right, inner_sub_left, ← real_inner_comm o m, hm_o, sub_self, neg_zero]
  have hOM : O - M = o - m := by
    dsimp [o, m]
    abel
  have hBM : B - M = -m := by
    dsimp [m]
    abel
  rw [angleAt, hOM, hBM]
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (o - m) (-m)).mp hinner

end Imo1985P5
