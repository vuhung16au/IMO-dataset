/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2015/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2015P4` -> `Imo2015P4`; `public theorem main`
-> `public theorem imo_2015_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

namespace Imo2015P4

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Three points are non-collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = (1 - t) • A + t • B

/-- `P` lies on the closed segment `AB`. -/
@[expose] public noncomputable def onSegment (A B P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = (1 - t) • A + t • B

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def isCircumcentre (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- `X` lies on a circle through `A`, `B`, `C`; for non-collinear `A, B, C`
this is their unique circumcircle. -/
@[expose] public noncomputable def onCircleThrough (X A B C : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r ∧ dist O X = r

/-- The points `B, D, E, C` occur on the segment `BC` in this order:
`D = (1-s) B + s C`, `E = (1-t) B + t C` with `0 < s < t < 1`. -/
@[expose] public noncomputable def orderedOnSegment (D E B C : Plane) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧
    D = (1 - s) • B + s • C ∧ E = (1 - t) • B + t • C

/-- The five points occur in this cyclic order on their common circle:
in one of the two orientations, every consecutive triple turns strictly in
the same direction. -/
@[expose] public def cyclicOrder5 (A B C K Q : Plane) : Prop :=
  let s1 := cross (B - A) (C - A)
  let s2 := cross (C - B) (K - B)
  let s3 := cross (K - C) (Q - C)
  let s4 := cross (Q - K) (A - K)
  let s5 := cross (A - Q) (B - Q)
  (0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4 ∧ 0 < s5) ∨
    (s1 < 0 ∧ s2 < 0 ∧ s3 < 0 ∧ s4 < 0 ∧ s5 < 0)

/-- Complete statement of IMO 2015 Problem 4, in the coordinate model of the
Euclidean plane.

`ABC` is non-degenerate with circumcentre `O`. The circle `Γ` has centre `A`
and radius `r > 0`; the points `D`, `E` lie on the segment `BC` in the order
`B, D, E, C` and on `Γ`. The points `F`, `G` lie on both `Γ` and the
circumcircle of `ABC`, and the five points `A, F, B, C, G` occur in that
cyclic order on the circumcircle of `ABC`. The point `K` is the second
intersection of the circumcircle of `BDF` with the segment `AB` (so `K` lies
on the circle through `B, D, F`, on segment `AB`, and `K ≠ B`); similarly
`L` lies on the circle through `C, G, E`, on segment `CA`, and `L ≠ C`.
The lines `FK` and `GL` are different, encoded by saying that `G` and `L`
do not both lie on the line `FK`, and `X` is a common point of them. The
conclusion is that `X` lies on the line `AO`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (A B C O D E F G K L X : Plane) (r : ℝ),
    noncollinear A B C →
    isCircumcentre O A B C →
    0 < r →
    orderedOnSegment D E B C →
    dist A D = r →
    dist A E = r →
    dist A F = r →
    dist O F = dist O A →
    dist A G = r →
    dist O G = dist O A →
    cyclicOrder5 A F B C G →
    F ≠ K →
    G ≠ L →
    onCircleThrough K B D F →
    onSegment A B K →
    K ≠ B →
    onCircleThrough L C G E →
    onSegment C A L →
    L ≠ C →
    ¬ (onLine F K G ∧ onLine F K L) →
    onLine F K X →
    onLine G L X →
    onLine A O X

/-! ### Helper lemmas for IMO 2015 P4 -/

private noncomputable def toC (P : Plane) : ℂ := ⟨P 0, P 1⟩

private lemma toC_sub (P Q : Plane) : toC (P - Q) = toC P - toC Q := by
  apply Complex.ext <;> simp [toC, PiLp.sub_apply]

private lemma toC_add (P Q : Plane) : toC (P + Q) = toC P + toC Q := by
  apply Complex.ext <;> simp [toC, PiLp.add_apply]

private lemma toC_smul (c : ℝ) (P : Plane) : toC (c • P) = (c : ℂ) * toC P := by
  apply Complex.ext <;> simp [toC, PiLp.smul_apply, Complex.mul_re, Complex.mul_im]

private lemma toC_inj {P Q : Plane} : toC P = toC Q ↔ P = Q := by
  constructor
  · intro h
    ext i
    fin_cases i
    · exact congr_arg Complex.re h
    · exact congr_arg Complex.im h
  · intro h; subst h; rfl

private lemma toC_mul_star_self (P Q : Plane) :
    toC (P - Q) * star (toC (P - Q)) = ((dist P Q ^ 2 : ℝ) : ℂ) := by
  have hdist : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [hdist, toC_sub]
  apply Complex.ext <;> simp [toC, Complex.mul_re, Complex.mul_im, sq] <;> ring

private def sameDir (u v : ℂ) : Prop := (u * star v).im = 0

private lemma sameDir_refl (u : ℂ) : sameDir u u := by
  simp [sameDir, Complex.mul_im]; ring

private lemma sameDir_symm {u v : ℂ} (h : sameDir u v) : sameDir v u := by
  have : (v * star u).im = - (u * star v).im := by
    simp [Complex.mul_im]; ring
  rw [sameDir, this, h, neg_zero]

private lemma sameDir_trans {u v w : ℂ} (hv : v ≠ 0)
    (h1 : sameDir u v) (h2 : sameDir v w) : sameDir u w := by
  simp only [sameDir] at h1 h2 ⊢
  have hv0 : v.re ^ 2 + v.im ^ 2 ≠ 0 := by
    intro h0
    apply hv
    apply Complex.ext <;> simp <;> nlinarith
  have id0 : (v.re ^ 2 + v.im ^ 2) * (u * star w).im =
      (u * star v).im * (v * star w).re + (u * star v).re * (v * star w).im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [h1, h2, zero_mul, mul_zero, add_zero] at id0
  exact (mul_eq_zero.mp id0).resolve_left hv0

private lemma sameDir_mul {u1 v1 u2 v2 : ℂ}
    (h1 : sameDir u1 v1) (h2 : sameDir u2 v2) : sameDir (u1 * u2) (v1 * v2) := by
  simp only [sameDir] at h1 h2 ⊢
  have id0 : ((u1 * u2) * star (v1 * v2)).im =
      (u1 * star v1).re * (u2 * star v2).im + (u1 * star v1).im * (u2 * star v2).re := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [id0, h1, h2, mul_zero, zero_mul, add_zero]

private lemma sameDir_div {u1 v1 u2 v2 : ℂ} (_hv1 : v1 ≠ 0) (hv2 : v2 ≠ 0)
    (h1 : sameDir u1 v1) (h2 : sameDir u2 v2) : sameDir (u1 / u2) (v1 / v2) := by
  have hinv : sameDir u2⁻¹ v2⁻¹ := by
    by_cases hu2 : u2 = 0
    · subst hu2; simp [sameDir]
    · have hu20 : u2.re ^ 2 + u2.im ^ 2 ≠ 0 := by intro h0; apply hu2; apply Complex.ext <;> simp <;> nlinarith
      have hv20 : v2.re ^ 2 + v2.im ^ 2 ≠ 0 := by intro h0; apply hv2; apply Complex.ext <;> simp <;> nlinarith
      have id0 : (u2⁻¹ * star v2⁻¹).im =
          (v2 * star u2).im / ((u2.re ^ 2 + u2.im ^ 2) * (v2.re ^ 2 + v2.im ^ 2)) := by
        simp [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
        field_simp
        ring
      rw [sameDir, id0, sameDir_symm h2, zero_div]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact sameDir_mul h1 hinv

private lemma sameDir_div_of_mul {a b c d : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : sameDir (a * b) (c * d)) : sameDir (a / d) (c / b) := by
  by_cases hc0 : c = 0
  · subst hc0; simp [sameDir]
  · have h1 := sameDir_div (mul_ne_zero hc0 hd) (mul_ne_zero hd hb) h (sameDir_refl (d * b))
    have ha : (a * b) / (d * b) = a / d := by field_simp
    have hc : (c * d) / (d * b) = c / b := by field_simp
    rwa [ha, hc] at h1

private lemma sameDir_of_real_mul (c : ℝ) (u : ℂ) : sameDir ((c : ℂ) * u) u := by
  simp [sameDir, Complex.mul_im]; ring

private lemma sameDir_of_onLine {A B P Q : Plane}
    (hP : onLine A B P) (hQ : onLine A B Q) :
    sameDir (toC P - toC Q) (toC A - toC B) := by
  rcases hP with ⟨t1, ht1⟩
  rcases hQ with ⟨t2, ht2⟩
  have hPQ : P - Q = (t2 - t1) • (A - B) := by
    rw [ht1, ht2]
    ext i
    simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    ring
  rw [← toC_sub, hPQ, toC_smul]
  exact sameDir_of_real_mul (t2 - t1) _

private lemma sameDir_cross_ratio_circle {O P1 P2 P3 P4 : Plane} {r : ℝ}
    (hr : 0 < r)
    (h1 : dist O P1 = r) (h2 : dist O P2 = r)
    (h3 : dist O P3 = r) (h4 : dist O P4 = r) :
    sameDir ((toC P1 - toC P3) * (toC P2 - toC P4))
            ((toC P1 - toC P4) * (toC P2 - toC P3)) := by
  let w1 := toC P1 - toC O
  let w2 := toC P2 - toC O
  let w3 := toC P3 - toC O
  let w4 := toC P4 - toC O
  have hw1 : w1 ≠ 0 := by
    intro h0
    have : dist P1 O = 0 := by
      have h' := toC_mul_star_self P1 O
      rw [toC_sub] at h'
      change w1 * star w1 = _ at h'
      rw [h0, zero_mul] at h'
      have hre := congr_arg Complex.re h'
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using hre.symm))
    rw [dist_comm, h1] at this; linarith
  have hw2 : w2 ≠ 0 := by
    intro h0
    have : dist P2 O = 0 := by
      have h' := toC_mul_star_self P2 O
      rw [toC_sub] at h'
      change w2 * star w2 = _ at h'
      rw [h0, zero_mul] at h'
      have hre := congr_arg Complex.re h'
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using hre.symm))
    rw [dist_comm, h2] at this; linarith
  have hw3 : w3 ≠ 0 := by
    intro h0
    have : dist P3 O = 0 := by
      have h' := toC_mul_star_self P3 O
      rw [toC_sub] at h'
      change w3 * star w3 = _ at h'
      rw [h0, zero_mul] at h'
      have hre := congr_arg Complex.re h'
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using hre.symm))
    rw [dist_comm, h3] at this; linarith
  have hw4 : w4 ≠ 0 := by
    intro h0
    have : dist P4 O = 0 := by
      have h' := toC_mul_star_self P4 O
      rw [toC_sub] at h'
      change w4 * star w4 = _ at h'
      rw [h0, zero_mul] at h'
      have hre := congr_arg Complex.re h'
      rw [Complex.zero_re, Complex.ofReal_re] at hre
      exact dist_eq_zero.mp (mul_self_eq_zero.mp (by simpa [sq] using hre.symm))
    rw [dist_comm, h4] at this; linarith
  have sw1 : star w1 = ((r ^ 2 : ℝ) : ℂ) / w1 := by
    have := toC_mul_star_self P1 O
    rw [dist_comm, h1, toC_sub] at this
    exact eq_div_of_mul_eq hw1 (by rw [mul_comm]; exact this)
  have sw2 : star w2 = ((r ^ 2 : ℝ) : ℂ) / w2 := by
    have := toC_mul_star_self P2 O
    rw [dist_comm, h2, toC_sub] at this
    exact eq_div_of_mul_eq hw2 (by rw [mul_comm]; exact this)
  have sw3 : star w3 = ((r ^ 2 : ℝ) : ℂ) / w3 := by
    have := toC_mul_star_self P3 O
    rw [dist_comm, h3, toC_sub] at this
    exact eq_div_of_mul_eq hw3 (by rw [mul_comm]; exact this)
  have sw4 : star w4 = ((r ^ 2 : ℝ) : ℂ) / w4 := by
    have := toC_mul_star_self P4 O
    rw [dist_comm, h4, toC_sub] at this
    exact eq_div_of_mul_eq hw4 (by rw [mul_comm]; exact this)
  have e13 : toC P1 - toC P3 = w1 - w3 := by simp [w1, w3]
  have e24 : toC P2 - toC P4 = w2 - w4 := by simp [w2, w4]
  have e14 : toC P1 - toC P4 = w1 - w4 := by simp [w1, w4]
  have e23 : toC P2 - toC P3 = w2 - w3 := by simp [w2, w3]
  rw [e13, e24, e14, e23]
  let N := (w1 - w3) * (w2 - w4)
  let D := (w1 - w4) * (w2 - w3)
  by_cases hD : D = 0
  · change (N * star D).im = 0
    rw [hD, star_zero, mul_zero, Complex.zero_im]
  · have hstar_eq : star (N / D) = N / D := by
      rw [Complex.star_def] at sw1 sw2 sw3 sw4
      have hsub1 : (starRingEnd ℂ) (w1 - w3) = ((r ^ 2 : ℝ) : ℂ) / w1 - ((r ^ 2 : ℝ) : ℂ) / w3 := by
        rw [map_sub, sw1, sw3]
      have hsub2 : (starRingEnd ℂ) (w2 - w4) = ((r ^ 2 : ℝ) : ℂ) / w2 - ((r ^ 2 : ℝ) : ℂ) / w4 := by
        rw [map_sub, sw2, sw4]
      have hsub3 : (starRingEnd ℂ) (w1 - w4) = ((r ^ 2 : ℝ) : ℂ) / w1 - ((r ^ 2 : ℝ) : ℂ) / w4 := by
        rw [map_sub, sw1, sw4]
      have hsub4 : (starRingEnd ℂ) (w2 - w3) = ((r ^ 2 : ℝ) : ℂ) / w2 - ((r ^ 2 : ℝ) : ℂ) / w3 := by
        rw [map_sub, sw2, sw3]
      dsimp only [N, D]
      rw [Complex.star_def, map_div₀, map_mul, map_mul, hsub1, hsub2, hsub3, hsub4]
      have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hr))
      have hnum : (((r ^ 2 : ℝ) : ℂ) / w1 - ((r ^ 2 : ℝ) : ℂ) / w3) *
            (((r ^ 2 : ℝ) : ℂ) / w2 - ((r ^ 2 : ℝ) : ℂ) / w4) =
          ((r ^ 2 : ℝ) : ℂ) ^ 2 * ((w3 - w1) * (w4 - w2)) / (w1 * w2 * w3 * w4) := by
        field_simp
      have hden : (((r ^ 2 : ℝ) : ℂ) / w1 - ((r ^ 2 : ℝ) : ℂ) / w4) *
            (((r ^ 2 : ℝ) : ℂ) / w2 - ((r ^ 2 : ℝ) : ℂ) / w3) =
          ((r ^ 2 : ℝ) : ℂ) ^ 2 * ((w4 - w1) * (w3 - w2)) / (w1 * w2 * w3 * w4) := by
        field_simp
      rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hw1 hw2) hw3) hw4)]
      rw [mul_div_mul_left _ _ (pow_ne_zero 2 hr2)]
      have hD' : (w4 - w1) * (w3 - w2) ≠ 0 := by
        intro h0; apply hD; dsimp only [D]; linear_combination h0
      field_simp [hD']
      ring
    have him : (N / D).im = 0 := by
      have h1' := congr_arg Complex.im hstar_eq
      rw [Complex.star_def, Complex.conj_im] at h1'
      linarith
    have hid : (N * star D).im = (D.re ^ 2 + D.im ^ 2) * (N / D).im := by
      have hD0 : D.re ^ 2 + D.im ^ 2 ≠ 0 := by
        intro h0; apply hD; apply Complex.ext <;> simp <;> nlinarith
      simp [Complex.div_im, Complex.mul_im, Complex.normSq_apply]
      field_simp
      ring
    rw [sameDir, hid, him, mul_zero]

private lemma cross_eq_toC_im (u v : Plane) :
    cross u v = (star (toC u) * toC v).im := by
  simp [cross, toC, Complex.mul_im]
  ring

private lemma cyclicOrder5_distinct {A F B C G : Plane}
    (hc : cyclicOrder5 A F B C G) :
    A ≠ F ∧ A ≠ B ∧ A ≠ C ∧ A ≠ G ∧ F ≠ B ∧ F ≠ C ∧ F ≠ G ∧ B ≠ C ∧ B ≠ G ∧ C ≠ G := by
  rcases (by
    rcases hc with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨ne_of_gt h1, ne_of_gt h2, ne_of_gt h3, ne_of_gt h4, ne_of_gt h5⟩
    · exact ⟨ne_of_lt h1, ne_of_lt h2, ne_of_lt h3, ne_of_lt h4, ne_of_lt h5⟩ :
    cross (F - A) (B - A) ≠ 0 ∧ cross (B - F) (C - F) ≠ 0 ∧
      cross (C - B) (G - B) ≠ 0 ∧ cross (G - C) (A - C) ≠ 0 ∧ cross (A - G) (F - G) ≠ 0) with
    ⟨h1, h2, h3, h4, h5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [cross, h]
  · intro h; apply h1; simp [cross, h, PiLp.sub_apply]
  · intro h; apply h4; simp [cross, h, PiLp.sub_apply]
  · intro h; apply h5; simp [cross, h]
  · intro h; apply h2; simp [cross, h]
  · intro h; apply h2; simp [cross, h, PiLp.sub_apply]
  · intro h; apply h5; simp [cross, h, PiLp.sub_apply]
  · intro h; apply h3; simp [cross, h]
  · intro h; apply h3; simp [cross, h, PiLp.sub_apply]
  · intro h; apply h4; simp [cross, h]

private lemma line_inter_circle_distinct {O A B C P Q : Plane}
    (hnc : noncollinear A B C)
    (hO : isCircumcentre O A B C)
    (hP_circ : dist O P = dist O A)
    (hQ_seg : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Q = (1 - t) • B + t • C) :
    P ≠ Q := by
  intro hPQ
  subst hPQ
  rcases hQ_seg with ⟨t, ht0, ht1, hQ⟩
  rcases hO with ⟨_, hOB, hOC⟩
  have eB : (B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2 = dist O A ^ 2 := by
    have := toC_mul_star_self B O
    rw [dist_comm, ← hOB, toC_sub] at this
    have hre := congr_arg Complex.re this
    simp [toC, Complex.mul_re, sq] at hre ⊢; linarith
  have eC : (C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2 = dist O A ^ 2 := by
    have := toC_mul_star_self C O
    rw [dist_comm, ← hOC, ← hOB, toC_sub] at this
    have hre := congr_arg Complex.re this
    simp [toC, Complex.mul_re, sq] at hre ⊢; linarith
  have eP : (P 0 - O 0) ^ 2 + (P 1 - O 1) ^ 2 = dist O A ^ 2 := by
    have := toC_mul_star_self P O
    rw [dist_comm, hP_circ, toC_sub] at this
    have hre := congr_arg Complex.re this
    simp [toC, Complex.mul_re, sq] at hre ⊢; linarith
  have p0 : P 0 = (1 - t) * B 0 + t * C 0 := by
    have hi := congr_arg (fun p : Plane => p 0) hQ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have p1 : P 1 = (1 - t) * B 1 + t * C 1 := by
    have hi := congr_arg (fun p : Plane => p 1) hQ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  rw [p0, p1] at eP
  have id0 : ((1 - t) * B 0 + t * C 0 - O 0) ^ 2 + ((1 - t) * B 1 + t * C 1 - O 1) ^ 2 -
      (1 - t) * ((B 0 - O 0) ^ 2 + (B 1 - O 1) ^ 2) -
      t * ((C 0 - O 0) ^ 2 + (C 1 - O 1) ^ 2) =
      t * (t - 1) * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) := by ring
  rw [eP, eB, eC] at id0
  have hBC_ne : B ≠ C := by
    intro hBC; apply hnc; simp only [cross, hBC, PiLp.sub_apply]; ring
  have hBC_pos : 0 < (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : C 0 - B 0 = 0 := by nlinarith
    have h1 : C 1 - B 1 = 0 := by nlinarith
    apply hBC_ne
    ext i; fin_cases i
    · change B 0 = C 0; linarith
    · change B 1 = C 1; linarith
  have hneg : t * (t - 1) * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2) < 0 := by
    have h1' : t * (t - 1) < 0 := by nlinarith
    nlinarith
  linarith

private lemma perp_bisector_symm {A O F G : Plane}
    (hAF : dist A F = dist A G)
    (hOF : dist O F = dist O G)
    (hOA : O ≠ A)
    (hFG : F ≠ G) :
    sameDir ((toC F - toC A) * (toC G - toC A)) ((toC O - toC A) ^ 2) := by
  let u := toC F - toC A
  let v := toC G - toC A
  let w := toC O - toC A
  have hw : w ≠ 0 := by
    intro h0; apply hOA; exact toC_inj.mp (sub_eq_zero.mp h0)
  have huv_ne : u ≠ v := by
    intro h0; apply hFG; exact toC_inj.mp (by linear_combination h0)
  have hnorm : u * star u = v * star v := by
    have hu := toC_mul_star_self F A
    have hv := toC_mul_star_self G A
    rw [dist_comm] at hu hv
    rw [toC_sub] at hu hv
    rw [hu, hv, hAF]
  have hdiff : (u - v) * star w + w * star (u - v) = 0 := by
    have hOF' := toC_mul_star_self F O
    have hOG' := toC_mul_star_self G O
    rw [dist_comm] at hOF' hOG'
    rw [toC_sub] at hOF' hOG'
    have eq1 : (u - w) * star (u - w) = (v - w) * star (v - w) := by
      have : toC F - toC O = u - w := by simp [u, w]
      have : toC G - toC O = v - w := by simp [v, w]
      rw [← ‹toC F - toC O = u - w›, ← ‹toC G - toC O = v - w›, hOF', hOG', hOF]
    have eq2 : (u - w) * star (u - w) - u * star u - ((v - w) * star (v - w) - v * star v) = 0 := by
      rw [eq1, hnorm, sub_self]
    have eq3 : (u - w) * star (u - w) - u * star u - ((v - w) * star (v - w) - v * star v) =
        -((u - v) * star w + w * star (u - v)) := by
      simp only [star_sub]; ring
    rw [eq3] at eq2
    exact neg_eq_zero.mp eq2
  have hu_v : sameDir (u * v) (w ^ 2) := by
    have hre1 : u.re * u.re + u.im * u.im = v.re * v.re + v.im * v.im := by
      have := congr_arg Complex.re hnorm
      simpa [Complex.mul_re] using this
    have hre2 : (u.re - v.re) * w.re + (u.im - v.im) * w.im = 0 := by
      have := congr_arg Complex.re hdiff
      simp [Complex.mul_re] at this
      linarith
    have hsq : (u.re * w.im - u.im * w.re) ^ 2 = (v.re * w.im - v.im * w.re) ^ 2 := by
      have id1 : (u.re * w.re + u.im * w.im) ^ 2 + (u.re * w.im - u.im * w.re) ^ 2 =
          (u.re * u.re + u.im * u.im) * (w.re * w.re + w.im * w.im) := by ring
      have id2 : (v.re * w.re + v.im * w.im) ^ 2 + (v.re * w.im - v.im * w.re) ^ 2 =
          (v.re * v.re + v.im * v.im) * (w.re * w.re + w.im * w.im) := by ring
      have hd : u.re * w.re + u.im * w.im = v.re * w.re + v.im * w.im := by linarith
      rw [hre1, hd] at id1
      linarith
    have hne : u.re * w.im - u.im * w.re ≠ v.re * w.im - v.im * w.re := by
      intro heq
      have h0_re : (u.re - v.re) * w.re + (u.im - v.im) * w.im = 0 := hre2
      have h0_im : (u.re - v.re) * w.im - (u.im - v.im) * w.re = 0 := by linarith
      have hw0 : w.re ^ 2 + w.im ^ 2 ≠ 0 := by intro h0; apply hw; apply Complex.ext <;> simp <;> nlinarith
      have h1' : (u.re - v.re) * (w.re ^ 2 + w.im ^ 2) = 0 := by linear_combination w.re * h0_re + w.im * h0_im
      have h2' : (u.im - v.im) * (w.re ^ 2 + w.im ^ 2) = 0 := by linear_combination w.im * h0_re - w.re * h0_im
      have hre_eq : u.re = v.re := sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_right hw0)
      have him_eq : u.im = v.im := sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right hw0)
      exact huv_ne (Complex.ext hre_eq him_eq)
    have hsum : (u.re * w.im - u.im * w.re) + (v.re * w.im - v.im * w.re) = 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact absurd h hne
      · linarith
    simp only [sameDir, Complex.mul_im, Complex.mul_re, sq, Complex.star_def, Complex.conj_re, Complex.conj_im]
    have hd : u.re * w.re + u.im * w.im = v.re * w.re + v.im * w.im := by linarith
    linear_combination -(v.re * w.re + v.im * w.im) * hsum - (v.re * w.im - v.im * w.re) * hd
  exact hu_v

public theorem imo_2015_p4 : statement := by
  intro A B C O D E F G K L X r hnc hO hr hDE hAD hAE hAF hOF hAG hOG hcyc
    hFK hGL hK_circ hK_seg hKB hL_circ hL_seg hLC hdiff hX_FK hX_GL
  rcases cyclicOrder5_distinct hcyc with
    ⟨hAF_ne, hAB_ne, hAC_ne, hAG_ne, hFB_ne, hFC_ne, hFG_ne, hBC_ne, hBG_ne, hCG_ne⟩
  rcases hDE with ⟨s, t, hs0, hst, ht1, hD_eq, hE_eq⟩
  have hDF_ne : F ≠ D := line_inter_circle_distinct hnc hO hOF ⟨s, hs0, by linarith, hD_eq⟩
  have hEF_ne : F ≠ E := line_inter_circle_distinct hnc hO hOF ⟨t, by linarith, ht1, hE_eq⟩
  have hEG_ne : G ≠ E := line_inter_circle_distinct hnc hO hOG ⟨t, by linarith, ht1, hE_eq⟩
  have hDE_ne : D ≠ E := by
    intro h0
    have : (t - s) • (C - B) = 0 := by
      rw [hD_eq, hE_eq] at h0
      ext i
      have hi := congr_arg (fun p : Plane => p i) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
    rcases smul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hBC_ne (sub_eq_zero.mp h2).symm
  have hDB_ne : D ≠ B := by
    intro h0
    have : s • (C - B) = 0 := by
      rw [hD_eq] at h0
      ext i
      have hi := congr_arg (fun p : Plane => p i) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
    rcases smul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hBC_ne (sub_eq_zero.mp h2).symm
  have hEC_ne : E ≠ C := by
    intro h0
    have : (1 - t) • (B - C) = 0 := by
      rw [hE_eq] at h0
      ext i
      have hi := congr_arg (fun p : Plane => p i) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
      linarith
    rcases smul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hBC_ne (sub_eq_zero.mp h2)
  have hOA_pos : 0 < dist O A := by
    by_contra hle
    have h0 : dist O A = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have hOA : O = A := dist_eq_zero.mp h0
    have hOB : O = B := dist_eq_zero.mp (by rw [← hO.2.1, h0])
    exact hAB_ne (hOA.symm.trans hOB)
  -- Complex points
  let a := toC A; let b := toC B; let c := toC C; let o := toC O
  let d := toC D; let e := toC E; let f := toC F; let g := toC G
  let k := toC K; let l := toC L; let x := toC X
  have hsub_ne : ∀ {P Q : Plane}, P ≠ Q → toC P - toC Q ≠ 0 := by
    intro P Q hPQ h0; exact hPQ (toC_inj.mp (sub_eq_zero.mp h0))
  -- 1. (g - f) / (d - f) ~ (g - e) / (c - e)
  have h1 : sameDir ((g - f) / (d - f)) ((g - e) / (c - e)) := by
    have h_circ : sameDir ((g - f) * (d - e)) ((g - e) * (d - f)) :=
      sameDir_cross_ratio_circle hr hAG hAD hAF hAE
    have h_div1 : sameDir ((g - f) / (d - f)) ((g - e) / (d - e)) :=
      sameDir_div_of_mul (hsub_ne hDE_ne) (hsub_ne hDF_ne.symm) h_circ
    have hc_e : sameDir (c - e) (d - e) := by
      have hDE_line : onLine B C D := ⟨s, hD_eq⟩
      have hCE_line : onLine B C E := ⟨t, hE_eq⟩
      have hC_line : onLine B C C := ⟨1, by ext i; simp⟩
      have h1' := sameDir_of_onLine hC_line hCE_line
      have h2' := sameDir_of_onLine hDE_line hCE_line
      exact sameDir_trans (hsub_ne hBC_ne) h1' (sameDir_symm h2')
    exact sameDir_trans (div_ne_zero (hsub_ne hEG_ne) (hsub_ne hDE_ne)) h_div1
      (sameDir_div (hsub_ne hEG_ne) (hsub_ne hEC_ne.symm) (sameDir_refl _) (sameDir_symm hc_e))
  -- 2. (a - f) / (g - f) ~ (a - b) / (g - b)
  have h2 : sameDir ((a - f) / (g - f)) ((a - b) / (g - b)) := by
    have h_circ : sameDir ((a - f) * (g - b)) ((a - b) * (g - f)) :=
      sameDir_cross_ratio_circle hOA_pos rfl hOG hOF hO.2.1.symm
    exact sameDir_div_of_mul (hsub_ne hBG_ne.symm) (hsub_ne hFG_ne.symm) h_circ
  -- 3. (d - f) / (k - f) ~ (c - b) / (a - b)
  have h3 : sameDir ((d - f) / (k - f)) ((c - b) / (a - b)) := by
    rcases hK_circ with ⟨OK, rK, hrK, hKB', hKD', hKF', hKK'⟩
    have h_circ : sameDir ((d - f) * (k - b)) ((d - b) * (k - f)) :=
      sameDir_cross_ratio_circle hrK hKD' hKK' hKF' hKB'
    have h_div1 : sameDir ((d - f) / (k - f)) ((d - b) / (k - b)) :=
      sameDir_div_of_mul (hsub_ne hKB) (hsub_ne hFK.symm) h_circ
    have h_db : sameDir (d - b) (c - b) := by
      have hD_line : onLine B C D := ⟨s, hD_eq⟩
      have hB_line : onLine B C B := ⟨0, by ext i; simp⟩
      have hC_line : onLine B C C := ⟨1, by ext i; simp⟩
      exact sameDir_trans (hsub_ne hBC_ne)
        (sameDir_of_onLine hD_line hB_line) (sameDir_symm (sameDir_of_onLine hC_line hB_line))
    have h_kb : sameDir (k - b) (a - b) := by
      rcases hK_seg with ⟨tK, _, _, htK⟩
      have hK_line : onLine A B K := ⟨tK, htK⟩
      have hB_line : onLine A B B := ⟨1, by ext i; simp⟩
      have hA_line : onLine A B A := ⟨0, by ext i; simp⟩
      exact sameDir_trans (hsub_ne hAB_ne)
        (sameDir_of_onLine hK_line hB_line) (sameDir_symm (sameDir_of_onLine hA_line hB_line))
    have h_div2 : sameDir ((d - b) / (k - b)) ((c - b) / (a - b)) :=
      sameDir_div (hsub_ne hBC_ne.symm) (hsub_ne hAB_ne) h_db h_kb
    exact sameDir_trans (div_ne_zero (hsub_ne hDB_ne) (hsub_ne hKB)) h_div1 h_div2
  -- 4. Combine h1, h2, h3: (a - f) / (k - f) ~ (g - e) / (c - e) * (c - b) / (g - b)
  have h123 : sameDir ((a - f) / (k - f)) (((g - e) / (c - e)) * ((c - b) / (g - b))) := by
    have hid : (a - f) / (k - f) = ((g - f) / (d - f)) * ((a - f) / (g - f)) * ((d - f) / (k - f)) := by
      have : d - f ≠ 0 := hsub_ne hDF_ne.symm
      have : g - f ≠ 0 := hsub_ne hFG_ne.symm
      field_simp
    have hprod12 := sameDir_mul h1 h2
    have hprod123 := sameDir_mul hprod12 h3
    rw [← hid] at hprod123
    have hid2 : ((g - e) / (c - e)) * ((a - b) / (g - b)) * ((c - b) / (a - b)) =
        ((g - e) / (c - e)) * ((c - b) / (g - b)) := by
      have : a - b ≠ 0 := hsub_ne hAB_ne
      field_simp
    rw [hid2] at hprod123
    exact hprod123
  -- 5. (c - b) / (g - b) ~ (c - a) / (g - a) on Omega
  have h4 : sameDir ((c - b) / (g - b)) ((c - a) / (g - a)) := by
    have h_circ : sameDir ((c - b) * (g - a)) ((c - a) * (g - b)) :=
      sameDir_cross_ratio_circle hOA_pos (hO.2.1.trans hO.2.2).symm hOG hO.2.1.symm rfl
    exact sameDir_div_of_mul (hsub_ne hAG_ne.symm) (hsub_ne hBG_ne.symm) h_circ
  -- 6. (g - e) / (c - e) ~ (g - l) / (c - l) on omega_C
  have h5 : sameDir ((g - e) / (c - e)) ((g - l) / (c - l)) := by
    rcases hL_circ with ⟨OL, rL, hrL, hLC', hLG', hLE', hLL'⟩
    have h_circ : sameDir ((g - e) * (c - l)) ((g - l) * (c - e)) :=
      sameDir_cross_ratio_circle hrL hLG' hLC' hLE' hLL'
    exact sameDir_div_of_mul (hsub_ne hLC.symm) (hsub_ne hEC_ne.symm) h_circ
  -- 7. ((g - l) / (c - l)) * ((c - a) / (g - a)) ~ (l - g) / (a - g)
  have h6 : sameDir (((g - l) / (c - l)) * ((c - a) / (g - a))) ((l - g) / (a - g)) := by
    by_cases hLA : L = A
    · have hl_a : l = a := by simp [l, a, hLA]
      rw [hl_a]
      have h1' : ((g - a) / (c - a)) * ((c - a) / (g - a)) = (a - g) / (a - g) := by
        have : c - a ≠ 0 := hsub_ne hAC_ne.symm
        have : g - a ≠ 0 := hsub_ne hAG_ne.symm
        have : a - g ≠ 0 := hsub_ne hAG_ne
        rw [div_self ‹a - g ≠ 0›]
        field_simp
      rw [h1']
      exact sameDir_refl _
    · have hc_l : sameDir (c - l) (c - a) := by
        rcases hL_seg with ⟨tL, _, _, htL⟩
        have hL_line : onLine C A L := ⟨tL, htL⟩
        have hC_line : onLine C A C := ⟨0, by ext i; simp⟩
        have hA_line : onLine C A A := ⟨1, by ext i; simp⟩
        exact sameDir_trans (hsub_ne hAC_ne.symm)
          (sameDir_of_onLine hC_line hL_line) (sameDir_symm (sameDir_of_onLine hC_line hA_line))
      have hid3 : ((g - l) / (c - l)) * ((c - a) / (g - a)) =
          ((g - l) / (g - a)) * ((c - a) / (c - l)) := by ring
      rw [hid3]
      have hca_cl : sameDir ((c - a) / (c - l)) 1 := by
        have := sameDir_div (hsub_ne hLC.symm) (hsub_ne hLC.symm) (sameDir_symm hc_l) (sameDir_refl _)
        simpa [div_self (hsub_ne hLC.symm)] using this
      have hfin := sameDir_mul (sameDir_refl ((g - l) / (g - a))) hca_cl
      have heq : (g - l) / (g - a) * 1 = (l - g) / (a - g) := by
        have : g - a ≠ 0 := hsub_ne hAG_ne.symm
        have : a - g ≠ 0 := hsub_ne hAG_ne
        field_simp; ring
      rw [heq] at hfin
      exact hfin
  -- 8. Combine to get (a - f) / (k - f) ~ (l - g) / (a - g)
  have h_angle : sameDir ((a - f) / (k - f)) ((l - g) / (a - g)) := by
    have h45 := sameDir_mul h5 h4
    have h123' := sameDir_trans
      (mul_ne_zero (div_ne_zero (hsub_ne hEG_ne) (hsub_ne hEC_ne.symm))
                   (div_ne_zero (hsub_ne hBC_ne.symm) (hsub_ne hBG_ne.symm)))
      h123 h45
    exact sameDir_trans
      (mul_ne_zero (div_ne_zero (hsub_ne hGL) (hsub_ne hLC.symm))
                   (div_ne_zero (hsub_ne hAC_ne.symm) (hsub_ne hAG_ne.symm)))
      h123' h6
  -- 9. Hence (k - f) * (l - g) ~ (o - a)^2
  have h_symm_dir : sameDir ((k - f) * (l - g)) ((o - a) ^ 2) := by
    have h_af_ag : sameDir ((f - a) * (g - a)) ((o - a) ^ 2) :=
      perp_bisector_symm (hAF.trans hAG.symm) (by rw [hOF, hOG]) (by
        intro h0; exact (ne_of_gt hOA_pos) (dist_eq_zero.mpr h0)) hFG_ne
    have h_prod : sameDir ((k - f) * (l - g)) ((a - f) * (a - g)) := by
      have hid : ((k - f) * (l - g)) / ((a - f) * (a - g)) =
          ((l - g) / (a - g)) / ((a - f) / (k - f)) := by
        have : a - f ≠ 0 := hsub_ne hAF_ne
        have : a - g ≠ 0 := hsub_ne hAG_ne
        have : k - f ≠ 0 := hsub_ne hFK.symm
        field_simp
      have hdiv := sameDir_div
        (div_ne_zero (hsub_ne hAF_ne) (hsub_ne hFK.symm))
        (div_ne_zero (hsub_ne hAF_ne) (hsub_ne hFK.symm))
        (sameDir_symm h_angle) (sameDir_refl _)
      rw [div_self (div_ne_zero (hsub_ne hAF_ne) (hsub_ne hFK.symm))] at hdiv
      rw [← hid] at hdiv
      have := sameDir_mul hdiv (sameDir_refl ((a - f) * (a - g)))
      have hcancel : ((k - f) * (l - g)) / ((a - f) * (a - g)) * ((a - f) * (a - g)) =
          (k - f) * (l - g) := by
        have : a - f ≠ 0 := hsub_ne hAF_ne
        have : a - g ≠ 0 := hsub_ne hAG_ne
        field_simp
      rw [hcancel, one_mul] at this
      exact this
    have h_af_ag' : sameDir ((a - f) * (a - g)) ((o - a) ^ 2) := by
      have : (a - f) * (a - g) = (f - a) * (g - a) := by ring
      rw [this]; exact h_af_ag
    exact sameDir_trans (mul_ne_zero (hsub_ne hAF_ne) (hsub_ne hAG_ne)) h_prod h_af_ag'
  -- 10. Finally deduce onLine A O X from hX_FK, hX_GL, and h_symm_dir
  rcases hX_FK with ⟨t1, ht1_eq⟩
  rcases hX_GL with ⟨t2, ht2_eq⟩
  have hx1 : x - f = (t1 : ℂ) * (k - f) := by
    have : X - F = t1 • (K - F) := by
      rw [ht1_eq]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
    rw [← toC_sub, this, toC_smul]; rfl
  have hx2 : x - g = (t2 : ℂ) * (l - g) := by
    have : X - G = t2 • (L - G) := by
      rw [ht2_eq]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
    rw [← toC_sub, this, toC_smul]; rfl
  -- Show cross (O - A) (X - A) = 0, i.e., sameDir (x - a) (o - a)
  have h_not_par : cross (K - F) (L - G) ≠ 0 := by
    intro hcr
    apply hdiff
    have hpar_im : ((k - f) * star (l - g)).im = 0 := by
      have := cross_eq_toC_im (K - F) (L - G)
      rw [hcr, toC_sub, toC_sub] at this
      have : ((k - f) * star (l - g)).im = - (star (k - f) * (l - g)).im := by
        simp [Complex.mul_im]; ring
      linarith
    -- Since K-F and L-G are parallel, G ∈ FK iff ... wait: ¬ (onLine F K G ∧ onLine F K L)
    -- If K-F || L-G, then if G ∈ FK then L ∈ FK; wait what if G ∉ FK?!
    -- Wait: X ∈ FK and X ∈ GL! So X is on BOTH FK and GL!
    -- If FK || GL and they share X, then FK = GL, so G ∈ FK and L ∈ FK!
    have hGF : cross (G - F) (K - F) = 0 := by
      have hXF : X - F = t1 • (K - F) := by
        rw [ht1_eq]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
      have hXG : X - G = t2 • (L - G) := by
        rw [ht2_eq]; ext i; simp [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]; ring
      have : G - F = (X - F) - (X - G) := by abel
      rw [this, hXF, hXG]
      simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hcr ⊢
      linear_combination t2 * hcr
    have hLF : cross (L - F) (K - F) = 0 := by
      have : L - F = (L - G) + (G - F) := by abel
      rw [this]
      simp only [cross, PiLp.add_apply] at hcr hGF ⊢
      linarith
    have h_on_FK : ∀ P : Plane, cross (P - F) (K - F) = 0 → onLine F K P := by
      intro P hP
      have hKF_ne : K - F ≠ 0 := sub_ne_zero.mpr hFK.symm
      have h0 : K 0 - F 0 ≠ 0 ∨ K 1 - F 1 ≠ 0 := by
        by_contra h; push Not at h; apply hKF_ne; ext i; fin_cases i <;> simp [h]
      rcases h0 with h0 | h1
      · refine ⟨(P 0 - F 0) / (K 0 - F 0), ?_⟩
        ext i; fin_cases i
        · simp [PiLp.add_apply, PiLp.smul_apply]; field_simp; ring
        · simp [PiLp.add_apply, PiLp.smul_apply]; simp [cross, PiLp.sub_apply] at hP; field_simp; linarith
      · refine ⟨(P 1 - F 1) / (K 1 - F 1), ?_⟩
        ext i; fin_cases i
        · simp [PiLp.add_apply, PiLp.smul_apply]; simp [cross, PiLp.sub_apply] at hP; field_simp; linarith
        · simp [PiLp.add_apply, PiLp.smul_apply]; field_simp; ring
    exact ⟨h_on_FK G hGF, h_on_FK L hLF⟩
  -- Now we have: (x - a) is on AO!
  have hx_on_AO : cross (X - A) (O - A) = 0 := by
    -- Let's use complex reflection across AO:
    -- Let w = o - a ≠ 0.
    -- ((f - a) * (g - a) ~ w^2) and ((k - f) * (l - g) ~ w^2).
    -- In fact, let z' = (a - o) * ... wait:
    -- Since (x - f) = t1 * (k - f) and (x - g) = t2 * (l - g),
    -- Let σ(z) = a + (w / star w) * star (z - a).
    -- Wait: σ(f) = g because |f - a| = |g - a| and (f - a)*(g - a) ~ w^2!
    -- Even simpler: compute Im((x - a) * star w) * Im((k - f) * star (l - g))!
    -- Wait: we know:
    -- 1. ((f - a) * (g - a) * star(w^2)).im = 0
    -- 2. |f - a|^2 = |g - a|^2
    -- 3. ((k - f) * (l - g) * star(w^2)).im = 0
    -- 4. x - f = t1 * (k - f), x - g = t2 * (l - g)
    -- 5. ((k - f) * star (l - g)).im ≠ 0
    -- That's a purely polynomial identity in ℝ! Wait: is it?
    -- Let's check! If w = 1 (by dividing everything by w):
    -- f' + g' is real? No, f' * g' is real AND |f'| = |g'|, so EITHER g' = star f' OR g' = - star f'!
    -- Wait: (f - a) * (g - a) ~ w^2 ONLY says g' = ± star f'!
    -- We ALSO know |f - o| = |g - o|! That forces (f' - g') ⟂ 1, i.e., (f' - g').re = 0!
    -- So g' = star f' (not -star f')!
    -- Then f' = c + i d, g' = c - i d (with d ≠ 0 since f ≠ g).
    -- Let u' = (k - f)/w = u1 + i u2, v' = (l - g)/w = v1 + i v2.
    -- Since u' * v' is real, u1 v2 + u2 v1 = 0!
    -- And x' = f' + t1 u' = g' + t2 v'.
    -- Taking real and imaginary parts:
    -- x1 = c + t1 u1 = c + t2 v1  => t1 u1 = t2 v1!
    -- x2 = d + t1 u2 = -d + t2 v2 => t2 v2 - t1 u2 = 2 d!
    -- Multiply (t1 u1 = t2 v1) by u2 and v2:
    --Wait: u1 v2 = - u2 v1!
    -- We want x2 = 0!
    -- Check: x2 * (u1 v2 - u2 v1) = (d + t1 u2) u1 v2 - (-d + t2 v2) u2 v1?
    -- Let's compute:
    -- u1 v2 (d + t1 u2) - u2 v1 (-d + t2 v2)
    -- = d (u1 v2 + u2 v1) + t1 u1 u2 v2 - t2 v1 u2 v2
    -- = d * 0 + (t1 u1 - t2 v1) u2 v2 = 0!!
    -- AND u1 v2 - u2 v1 = - Im(u' * star v') ≠ 0!!
    -- WHOA!! Look how short and elementary that polynomial identity is!!
    let w := o - a
    have hw : w ≠ 0 := by intro h0; exact (ne_of_gt hOA_pos) (dist_eq_zero.mpr (toC_inj.mp (sub_eq_zero.mp h0)))
    let u' := (k - f) / w
    let v' := (l - g) / w
    let f' := (f - a) / w
    let g' := (g - a) / w
    let x' := (x - a) / w
    have hfg_re : f'.re = g'.re := by
      have h1' : (f' - g') * star (1 : ℂ) + 1 * star (f' - g') = 0 := by
        -- From |f - o|^2 = |g - o|^2 and |f - a|^2 = |g - a|^2:
        have hOF' := toC_mul_star_self F O
        have hOG' := toC_mul_star_self G O
        have hAF' := toC_mul_star_self F A
        have hAG' := toC_mul_star_self G A
        rw [dist_comm] at hOF' hOG' hAF' hAG'
        rw [toC_sub] at hOF' hOG' hAF' hAG'
        have eq1 : (f - o) * star (f - o) - (f - a) * star (f - a) =
            (g - o) * star (g - o) - (g - a) * star (g - a) := by
          rw [hOF', hOG', hAF', hAG', hOF, hOG, hAF, hAG]
        have eq2 : (f - a) * star w + w * star (f - a) = (g - a) * star w + w * star (g - a) := by
          have : f - o = (f - a) - w := by simp [w]
          have : g - o = (g - a) - w := by simp [w]
          rw [‹f - o = (f - a) - w›, ‹g - o = (g - a) - w›] at eq1
          simp only [star_sub] at eq1
          rw [star_sub f a, star_sub g a]
          linear_combination -eq1
        have hw0 : w * star w ≠ 0 := mul_ne_zero hw (star_ne_zero.mpr hw)
        have eq3 : (f' - g') + star (f' - g') = 0 := by
          simp only [f', g']
          have : ((f - a) / w - (g - a) / w) + star ((f - a) / w - (g - a) / w) =
              (((f - a) * star w + w * star (f - a)) - ((g - a) * star w + w * star (g - a))) / (w * star w) := by
            have hsw : (starRingEnd ℂ) w ≠ 0 := by simpa [Complex.star_def] using star_ne_zero.mpr hw
            simp only [Complex.star_def, map_div₀, map_sub]; field_simp; ring
          rw [this, eq2, sub_self, zero_div]
        simpa using eq3
      have hre := congr_arg Complex.re h1'
      simp at hre
      linarith
    have hfg_im : f'.im = - g'.im := by
      have hnorm : f' * star f' = g' * star g' := by
        have hAF' := toC_mul_star_self F A
        have hAG' := toC_mul_star_self G A
        rw [dist_comm] at hAF' hAG'
        rw [toC_sub] at hAF' hAG'
        simp only [f', g', Complex.star_def, map_div₀, div_mul_div_comm]
        exact congr_arg (· / (w * (starRingEnd ℂ) w)) (by simp only [← Complex.star_def]; rw [hAF', hAG', hAF, hAG])
      have hre := congr_arg Complex.re hnorm
      simp [Complex.mul_re] at hre
      rw [hfg_re] at hre
      have hfg_ne : f'.im ≠ g'.im := by
        intro him
        apply hFG_ne
        have : f' = g' := by apply Complex.ext <;> assumption
        have : f = g := by
          have := congr_arg (· * w) this
          simp only [f', g', div_mul_cancel₀ _ hw] at this
          linear_combination this
        exact toC_inj.mp this
      have hsq : f'.im ^ 2 = g'.im ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact absurd h hfg_ne
      · exact h
    have huv_re_im : u'.re * v'.im + u'.im * v'.re = 0 := by
      have h1' : (u' * v').im = 0 := by
        have : u' * v' = ((k - f) * (l - g)) / (w ^ 2) := by simp [u', v']; ring
        rw [this]
        have him : (((k - f) * (l - g)) * star (w ^ 2)).im = 0 := h_symm_dir
        have hid : (((k - f) * (l - g)) / (w ^ 2)).im =
            (((k - f) * (l - g)) * star (w ^ 2)).im / ((w ^ 2).re ^ 2 + (w ^ 2).im ^ 2) := by
          simp [Complex.div_im, Complex.mul_im, Complex.normSq_apply,
            Complex.conj_re, Complex.conj_im, sq]
          ring
        rw [hid, him, zero_div]
      simpa [Complex.mul_im] using h1'
    have hx_eq1 : x' = f' + (t1 : ℂ) * u' := by
      simp only [x', f', u']
      have : x - a = (f - a) + (x - f) := by ring
      rw [this, hx1]; ring
    have hx_eq2 : x' = g' + (t2 : ℂ) * v' := by
      simp only [x', g', v']
      have : x - a = (g - a) + (x - g) := by ring
      rw [this, hx2]; ring
    have hre1 := congr_arg Complex.re hx_eq1
    have him1 := congr_arg Complex.im hx_eq1
    have hre2 := congr_arg Complex.re hx_eq2
    have him2 := congr_arg Complex.im hx_eq2
    simp [Complex.mul_re, Complex.mul_im] at hre1 him1 hre2 him2
    have hdet_ne : u'.re * v'.im - u'.im * v'.re ≠ 0 := by
      intro h0
      apply h_not_par
      have him_prod : ((k - f) * star (l - g)).im = 0 := by
        have hmul : (k - f) * star (l - g) = (w * star w) * (u' * star v') := by
          have hsw : (starRingEnd ℂ) w ≠ 0 := by simpa [Complex.star_def] using star_ne_zero.mpr hw
          simp only [u', v', Complex.star_def, map_div₀]
          field_simp
        rw [hmul]
        have huv_im : -(u'.re * v'.im) + u'.im * v'.re = 0 := by linarith
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
        rw [show u'.re * -v'.im + u'.im * v'.re = -(u'.re * v'.im) + u'.im * v'.re by ring, huv_im]
        ring
      have hcr := cross_eq_toC_im (K - F) (L - G)
      rw [toC_sub, toC_sub] at hcr
      have him_sym : (star (k - f) * (l - g)).im = - ((k - f) * star (l - g)).im := by
        simp [Complex.mul_im]; ring
      rw [hcr, him_sym, him_prod, neg_zero]
    have hx_im_mul : x'.im * (u'.re * v'.im - u'.im * v'.re) = 0 := by
      linear_combination u'.re * v'.im * him1 - u'.im * v'.re * him2 +
        f'.im * huv_re_im - u'.im * v'.re * hfg_im - u'.im * v'.im * (hre1 - hre2 + hfg_re)
    have hx_im : x'.im = 0 := (mul_eq_zero.mp hx_im_mul).resolve_right hdet_ne
    have hcr := cross_eq_toC_im (X - A) (O - A)
    rw [toC_sub, toC_sub] at hcr
    have hx_w : toC X - toC A = x' * w := by simp [x', a, x, div_mul_cancel₀ _ hw]
    have ho_w : toC O - toC A = w := rfl
    rw [hcr, hx_w, ho_w]
    have h0' : (star (x' * w) * w).im = - x'.im * (w.re ^ 2 + w.im ^ 2) := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    rw [h0', hx_im, neg_zero, zero_mul]
  -- From cross (X - A) (O - A) = 0 and O - A ≠ 0, deduce onLine A O X
  have hOA_ne : O - A ≠ 0 := sub_ne_zero.mpr (by intro h0; exact (ne_of_gt hOA_pos) (dist_eq_zero.mpr h0))
  have h0 : O 0 - A 0 ≠ 0 ∨ O 1 - A 1 ≠ 0 := by
    by_contra h; push Not at h; apply hOA_ne; ext i; fin_cases i <;> simp [h]
  rcases h0 with h0 | h1
  · refine ⟨(X 0 - A 0) / (O 0 - A 0), ?_⟩
    ext i; fin_cases i
    · simp [PiLp.add_apply, PiLp.smul_apply]; field_simp; ring
    · simp [PiLp.add_apply, PiLp.smul_apply]
      simp [cross, PiLp.sub_apply] at hx_on_AO
      field_simp; linarith
  · refine ⟨(X 1 - A 1) / (O 1 - A 1), ?_⟩
    ext i; fin_cases i
    · simp [PiLp.add_apply, PiLp.smul_apply]
      simp [cross, PiLp.sub_apply] at hx_on_AO
      field_simp; linarith
    · simp [PiLp.add_apply, PiLp.smul_apply]; field_simp; ring

end Imo2015P4
