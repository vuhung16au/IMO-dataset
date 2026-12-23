/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2000/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2000P1` -> `Imo2000P1`; `public theorem main`
-> `public theorem imo_2000_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

namespace Imo2000P1

/-- Points of the Euclidean plane, represented by complex numbers. -/
public abbrev Plane := ℂ

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u.re * v.re + u.im * v.im

/-- Euclidean distance in the complex plane. -/
@[expose] public noncomputable def dist (A B : Plane) : ℝ :=
  ‖B - A‖

/-- `Y` lies strictly between `X` and `Z` on their common line. -/
@[expose] public def between (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    Y = ((1 - t : ℝ) : ℂ) * X + (t : ℂ) * Z

/-- `P` lies on the closed segment `XY`. -/
@[expose] public def onSegment (X Y P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    P = ((1 - t : ℝ) : ℂ) * X + (t : ℂ) * Y

/-- `Z` lies on the ray starting at `X` and passing through `Y`. -/
@[expose] public def onRay (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ Z = X + (t : ℂ) * (Y - X)

/-- Complete statement of IMO 2000 Problem 1.

The points are complex numbers. The line `AB` is tangent to the circle through
`C, A, M, N` at `A` (encoded by a centre `O1`, a positive radius `r1`, the
four equal-distance conditions, and the perpendicularity of the radius to
`AB`), and tangent to the circle through `N, M, B, D` at `B` similarly.
`M` lies strictly between `C` and `D`, and `CD` is parallel to `AB`.
The chord conditions say `P` is on both segments `NA` and `CM`, and `Q` is on
both segments `NB` and `MD`; the ray conditions say `E` lies on the rays
`CA` and `DB`. The conclusion is `PE = QE`.

The distinctness hypotheses record that the four-point circles and the
named chords, tangents, and rays are genuine; they are implicit in the
official statement. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (A B C D M N P Q E O1 O2 : Plane) (r1 r2 : ℝ),
    A ≠ B →
    C ≠ A → C ≠ M → C ≠ N → A ≠ M → A ≠ N → M ≠ N →
    N ≠ B → N ≠ D → M ≠ B → M ≠ D → B ≠ D →
    between C M D →
    cross (D - C) (B - A) = 0 →
    0 < r1 →
    0 < r2 →
    dist O1 C = r1 ∧ dist O1 A = r1 ∧ dist O1 M = r1 ∧ dist O1 N = r1 ∧
    dot (A - O1) (B - A) = 0 ∧
    dist O2 N = r2 ∧ dist O2 M = r2 ∧ dist O2 B = r2 ∧ dist O2 D = r2 ∧
    dot (B - O2) (A - B) = 0 ∧
    onSegment N A P ∧ onSegment C M P ∧
    onSegment N B Q ∧ onSegment M D Q ∧
    onRay C A E ∧ onRay D B E →
    dist P E = dist Q E

private noncomputable def sim (A B z : Plane) : Plane := (z - A) / (B - A)

private lemma sim_self_left (A B : Plane) : sim A B A = 0 := by
  simp [sim]

private lemma sim_self_right {A B : Plane} (hAB : A ≠ B) : sim A B B = 1 := by
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  simp [sim, div_eq_iff hBA]

private lemma sim_sub (A B X Y : Plane) :
    sim A B X - sim A B Y = (X - Y) / (B - A) := by
  simp only [sim]
  rw [← sub_div]
  congr 1
  ring

private lemma sim_injective {A B : Plane} (hAB : A ≠ B) :
    Function.Injective (sim A B) := by
  intro X Y h
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  simp only [sim] at h
  field_simp [hBA] at h
  exact sub_left_inj.mp h

private lemma sim_affine {A B : Plane} (hAB : A ≠ B) (t : ℝ) (X Y : Plane) :
    sim A B (((1 - t : ℝ) : ℂ) * X + (t : ℂ) * Y) =
      ((1 - t : ℝ) : ℂ) * sim A B X + (t : ℂ) * sim A B Y := by
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  simp only [sim]
  field_simp [hBA]
  push_cast
  ring_nf

private lemma sim_ray {A B : Plane} (hAB : A ≠ B) (t : ℝ) (X Y : Plane) :
    sim A B (X + (t : ℂ) * (Y - X)) = sim A B X + (t : ℂ) * (sim A B Y - sim A B X) := by
  have hBA : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  simp only [sim]
  field_simp [hBA]
  ring_nf

private lemma dist_sim (A B X Y : Plane) :
    dist (sim A B X) (sim A B Y) = dist X Y / ‖B - A‖ := by
  simp only [dist, sim_sub, norm_div]


private lemma cross_scale (α u v : Plane) :
    cross (α * u) (α * v) = Complex.normSq α * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma dot_scale (α u v : Plane) :
    dot (α * u) (α * v) = Complex.normSq α * dot u v := by
  simp only [dot, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma cross_sim {A B X Y Z W : Plane} (h : cross (X - Y) (Z - W) = 0) :
    cross (sim A B X - sim A B Y) (sim A B Z - sim A B W) = 0 := by
  have hα : sim A B X - sim A B Y = ((B - A)⁻¹) * (X - Y) := by
    rw [sim_sub, div_eq_mul_inv, mul_comm]
  have hβ : sim A B Z - sim A B W = ((B - A)⁻¹) * (Z - W) := by
    rw [sim_sub, div_eq_mul_inv, mul_comm]
  rw [hα, hβ, cross_scale, h, mul_zero]

private lemma dot_sim {A B X Y Z W : Plane} (h : dot (X - Y) (Z - W) = 0) :
    dot (sim A B X - sim A B Y) (sim A B Z - sim A B W) = 0 := by
  have hα : sim A B X - sim A B Y = ((B - A)⁻¹) * (X - Y) := by
    rw [sim_sub, div_eq_mul_inv, mul_comm]
  have hβ : sim A B Z - sim A B W = ((B - A)⁻¹) * (Z - W) := by
    rw [sim_sub, div_eq_mul_inv, mul_comm]
  rw [hα, hβ, dot_scale, h, mul_zero]

private lemma between_sim {A B C M D : Plane} (hAB : A ≠ B) (h : between C M D) :
    between (sim A B C) (sim A B M) (sim A B D) := by
  obtain ⟨t, ht0, ht1, hM⟩ := h
  refine ⟨t, ht0, ht1, ?_⟩
  rw [hM]
  simpa [Complex.ofReal_sub, Complex.ofReal_one] using
    (sim_affine (A := A) (B := B) hAB t C D)

private lemma onSegment_sim {A B X Y P : Plane} (hAB : A ≠ B) (h : onSegment X Y P) :
    onSegment (sim A B X) (sim A B Y) (sim A B P) := by
  obtain ⟨t, ht0, ht1, hP⟩ := h
  refine ⟨t, ht0, ht1, ?_⟩
  rw [hP]
  simpa [Complex.ofReal_sub, Complex.ofReal_one] using
    (sim_affine (A := A) (B := B) hAB t X Y)

private lemma onRay_sim {A B X Y Z : Plane} (hAB : A ≠ B) (h : onRay X Y Z) :
    onRay (sim A B X) (sim A B Y) (sim A B Z) := by
  obtain ⟨t, ht0, hZ⟩ := h
  refine ⟨t, ht0, ?_⟩
  rw [hZ]
  exact sim_ray hAB t X Y


private lemma normalized_main
    (C D M N P Q E O1 O2 : Plane) (r1 r2 : ℝ)
    (hC0 : C ≠ 0) (hCM : C ≠ M) (hMD : M ≠ D)
    (_hCN : C ≠ N) (_h0M : (0 : Plane) ≠ M) (_h0N : (0 : Plane) ≠ N)
    (_hMN : M ≠ N) (_hN1 : N ≠ 1) (_hND : N ≠ D)
    (_hM1 : M ≠ 1) (_h1D : (1 : Plane) ≠ D)
    (hbetween : between C M D)
    (hparallel : cross (D - C) 1 = 0)
    (_hr1 : 0 < r1) (_hr2 : 0 < r2)
    (hC1 : dist O1 C = r1) (hA1 : dist O1 (0 : Plane) = r1)
    (hM1d : dist O1 M = r1) (hN1 : dist O1 N = r1)
    (hO1 : dot ((0 : Plane) - O1) 1 = 0)
    (hN2 : dist O2 N = r2) (hM2 : dist O2 M = r2)
    (hB2 : dist O2 (1 : Plane) = r2) (hD2 : dist O2 D = r2)
    (hO2 : dot ((1 : Plane) - O2) ((0 : Plane) - 1) = 0)
    (hP1 : onSegment N (0 : Plane) P) (hP2 : onSegment C M P)
    (hQ1 : onSegment N (1 : Plane) Q) (hQ2 : onSegment M D Q)
    (hE1 : onRay C (0 : Plane) E) (hE2 : onRay D (1 : Plane) E) :
    dist P E = dist Q E := by
  let c : ℝ := C.re
  let h : ℝ := C.im
  let y1 : ℝ := O1.im
  let y2 : ℝ := O2.im
  have hO1re : O1.re = 0 := by
    have hd := hO1
    simp only [dot, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im] at hd
    linarith
  have hO2re : O2.re = 1 := by
    have hd := hO2
    simp only [dot, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im,
      Complex.one_re, Complex.one_im] at hd
    linarith
  have hD_im : D.im = h := by
    have hp := hparallel
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hp
    linarith
  have hM_im : M.im = h := by
    obtain ⟨t, ht0, ht1, hM⟩ := hbetween
    have hM' : M = ((1 - t : ℝ) : ℂ) * C + (t : ℂ) * D := hM
    rw [hM']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      hD_im]
    ring
  have hcirc1 : ∀ X : Plane, dist O1 X = r1 → X.re ^ 2 + X.im ^ 2 = 2 * y1 * X.im := by
    intro X hX
    have h0 : dist O1 X = dist O1 (0 : Plane) := by rw [hX, hA1]
    have hsq := congrArg (fun t : ℝ => t ^ 2) h0
    simp only [dist, Complex.sq_norm] at hsq
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, hO1re] at hsq
    nlinarith [hsq]
  have hcirc2 : ∀ X : Plane, dist O2 X = r2 → (X.re - 1) ^ 2 + X.im ^ 2 = 2 * y2 * X.im := by
    intro X hX
    have h0 : dist O2 X = dist O2 (1 : Plane) := by rw [hX, hB2]
    have hsq := congrArg (fun t : ℝ => t ^ 2) h0
    simp only [dist, Complex.sq_norm] at hsq
    rw [Complex.normSq_apply, Complex.normSq_apply] at hsq
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hO2re] at hsq
    nlinarith [hsq]
  have hCeq1 : c ^ 2 + h ^ 2 = 2 * y1 * h := by
    have hte := hcirc1 C hC1
    simpa [c, h] using hte
  have hMeq1_raw : M.re ^ 2 + M.im ^ 2 = 2 * y1 * M.im := hcirc1 M hM1d
  rw [hM_im] at hMeq1_raw
  have hMre_sq : M.re ^ 2 = c ^ 2 := by
    nlinarith [hCeq1, hMeq1_raw]
  have hMre : M.re = -c := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hMre_sq) with hmc | hmc
    · exfalso
      apply hCM
      apply Complex.ext
      · simpa [c] using hmc.symm
      · exact hM_im.symm
    · exact hmc
  have hMeq1 : c ^ 2 + h ^ 2 = 2 * y1 * h := hCeq1
  have hNeq1 : N.re ^ 2 + N.im ^ 2 = 2 * y1 * N.im := hcirc1 N hN1
  have hMeq2_raw := hcirc2 M hM2
  rw [hMre, hM_im] at hMeq2_raw
  have hMeq2 : (c + 1) ^ 2 + h ^ 2 = 2 * y2 * h := by
    nlinarith [hMeq2_raw]
  have hNeq2 : (N.re - 1) ^ 2 + N.im ^ 2 = 2 * y2 * N.im := hcirc2 N hN2
  have hMdiff : 2 * (y1 - y2) * h = -(2 * c + 1) := by
    have h1 : (c + 1) ^ 2 - c ^ 2 = 2 * y2 * h - 2 * y1 * h := by linarith [hMeq2, hMeq1]
    ring_nf at h1 ⊢
    linarith [h1]
  have hNdiff : 2 * (y1 - y2) * N.im = 2 * N.re - 1 := by
    have h1 : (N.re - 1) ^ 2 - N.re ^ 2 = 2 * y2 * N.im - 2 * y1 * N.im := by
      linarith [hNeq2, hNeq1]
    ring_nf at h1 ⊢
    linarith [h1]
  have hrel : h * (2 * N.re - 1) = -(2 * c + 1) * N.im := by
    have h1 : 2 * N.re - 1 = 2 * (y1 - y2) * N.im := by linarith [hNdiff]
    rw [h1, ← hMdiff]
    ring
  have hh : h ≠ 0 := by
    intro hh0
    have hc2 : c ^ 2 = 0 := by
      have h0 := hCeq1
      rw [hh0] at h0
      simpa using h0
    have hc0 : c = 0 := sq_eq_zero_iff.mp hc2
    have hC0' : C = 0 := by
      apply Complex.ext
      · simpa [c] using hc0
      · simpa [h] using hh0
    exact hC0 hC0'
  have hDsq : (D.re - 1) ^ 2 = (c + 1) ^ 2 := by
    have hDeq2_raw := hcirc2 D hD2
    rw [hD_im] at hDeq2_raw
    linarith [hMeq2, hDeq2_raw]
  have hDre : D.re = c + 2 := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hDsq) with hd1 | hd1
    · linarith
    · exfalso
      apply hMD
      apply Complex.ext
      · linarith [hd1, hMre]
      · linarith [hD_im, hM_im]
  obtain ⟨s, hs0, hEeq1⟩ := hE1
  obtain ⟨u', hu'0, hEeq2⟩ := hE2
  have hEeq1' : E = ((1 - s : ℝ) : ℂ) * C := by
    rw [hEeq1]
    push_cast
    ring
  have hEeq2' : E = ((1 - u' : ℝ) : ℂ) * D + (u' : ℂ) := by
    rw [hEeq2]
    push_cast
    ring
  have hEre1 : E.re = (1 - s) * c := by
    rw [hEeq1']
    simp [Complex.mul_re, c]
  have hEim1 : E.im = (1 - s) * h := by
    rw [hEeq1']
    simp [Complex.mul_im, h]
  have hEre2 : E.re = (1 - u') * D.re + u' := by
    rw [hEeq2']
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hEim2 : E.im = (1 - u') * h := by
    rw [hEeq2']
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hD_im]
  have hsu : s = u' := by
    have hmul : (1 - s) * h = (1 - u') * h := by linarith [hEim1, hEim2]
    have h1 : 1 - s = 1 - u' := mul_right_cancel₀ hh hmul
    linarith
  have hre_eq : (1 - s) * c = (1 - s) * (c + 2) + s := by
    calc
      (1 - s) * c = E.re := hEre1.symm
      _ = (1 - u') * D.re + u' := hEre2
      _ = (1 - s) * (c + 2) + s := by rw [hsu, hDre]
  have hs2 : s = 2 := by
    have h1 := hre_eq
    ring_nf at h1
    linarith [h1]
  have hEre : E.re = -c := by
    rw [hEre1, hs2]
    ring
  have hEim : E.im = -h := by
    rw [hEim1, hs2]
    ring
  have hseg_im_CM : ∀ X : Plane, onSegment C M X → X.im = h := by
    intro X hX
    obtain ⟨t, ht0, ht1, hXeq⟩ := hX
    rw [hXeq]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hM_im]
    ring
  have hseg_im_MD : ∀ X : Plane, onSegment M D X → X.im = h := by
    intro X hX
    obtain ⟨t, ht0, ht1, hXeq⟩ := hX
    rw [hXeq]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      hM_im, hD_im]
    ring
  have hP_im : P.im = h := hseg_im_CM P hP2
  have hQ_im : Q.im = h := hseg_im_MD Q hQ2
  obtain ⟨sP, hsP0, hsP1, hPeq⟩ := hP1
  have hPeq' : P = ((1 - sP : ℝ) : ℂ) * N := by
    rw [hPeq]
    push_cast
    ring
  have hP_re : P.re = (1 - sP) * N.re := by
    rw [hPeq']
    simp [Complex.mul_re]
  have hP_im2 : P.im = (1 - sP) * N.im := by
    rw [hPeq']
    simp [Complex.mul_im]
  have hPrel : P.re * N.im = h * N.re := by
    have hhs : h = (1 - sP) * N.im := by rw [← hP_im, hP_im2]
    rw [hP_re, hhs]
    ring
  obtain ⟨sQ, hsQ0, hsQ1, hQeq⟩ := hQ1
  have hQeq' : Q = ((1 - sQ : ℝ) : ℂ) * N + (sQ : ℂ) := by
    rw [hQeq]
    push_cast
    ring
  have hQ_re : Q.re = (1 - sQ) * N.re + sQ := by
    rw [hQeq']
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hQ_im2 : Q.im = (1 - sQ) * N.im := by
    rw [hQeq']
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hQrel : (Q.re - 1) * N.im = h * (N.re - 1) := by
    have hQre' : Q.re - 1 = (1 - sQ) * (N.re - 1) := by
      rw [hQ_re]
      ring
    have hhs : h = (1 - sQ) * N.im := by rw [← hQ_im, hQ_im2]
    rw [hQre', hhs]
    ring
  have hv : N.im ≠ 0 := by
    intro hv0
    have hhs : h = (1 - sP) * N.im := by rw [← hP_im, hP_im2]
    have : h = 0 := by rw [hhs, hv0, mul_zero]
    exact hh this
  have hsumv : (P.re + Q.re) * N.im = (-2 * c) * N.im := by
    calc
      (P.re + Q.re) * N.im = P.re * N.im + (Q.re - 1) * N.im + N.im := by ring
      _ = h * N.re + h * (N.re - 1) + N.im := by rw [hPrel, hQrel]
      _ = h * (2 * N.re - 1) + N.im := by ring
      _ = (-(2 * c + 1)) * N.im + N.im := by rw [hrel]
      _ = (-2 * c) * N.im := by ring
  have hpq : P.re + Q.re = -2 * c := mul_right_cancel₀ hv hsumv
  have hnormSq : Complex.normSq (E - P) = Complex.normSq (E - Q) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hEre, hEim, hP_im, hQ_im]
    have hq : Q.re = -2 * c - P.re := by linarith [hpq]
    rw [hq]
    ring
  have hnorm : ‖E - P‖ = ‖E - Q‖ := by
    have hsq : ‖E - P‖ ^ 2 = ‖E - Q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, hnormSq]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · exact h
    · have h1 := norm_nonneg (E - P)
      have h2 := norm_nonneg (E - Q)
      linarith
  simpa [dist] using hnorm


public theorem imo_2000_p1 : statement := by
  intro A B C D M N P Q E O1 O2 r1 r2
    hAB hCA hCM hCN hAM hAN hMN hNB hND hMB hMD hBD
    hbetween hparallel hr1 hr2 hbig
  rcases hbig with ⟨hC1, hA1, hM1, hN1, hO1, hN2, hM2, hB2, hD2, hO2,
    hP1seg, hP2seg, hQ1seg, hQ2seg, hE1ray, hE2ray⟩
  let f : Plane → Plane := sim A B
  let C' : Plane := f C
  let D' : Plane := f D
  let M' : Plane := f M
  let N' : Plane := f N
  let P' : Plane := f P
  let Q' : Plane := f Q
  let E' : Plane := f E
  let O1' : Plane := f O1
  let O2' : Plane := f O2
  let r1' : ℝ := r1 / ‖B - A‖
  let r2' : ℝ := r2 / ‖B - A‖
  have hBsub : B - A ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hnormpos : 0 < ‖B - A‖ := norm_pos_iff.mpr hBsub
  have hinj : Function.Injective f := sim_injective hAB
  have fA : f A = 0 := sim_self_left A B
  have fB : f B = 1 := sim_self_right hAB
  have hC0' : C' ≠ 0 := by
    intro h
    exact hCA (hinj (h.trans fA.symm))
  have hCM' : C' ≠ M' := fun h => hCM (hinj h)
  have hCN' : C' ≠ N' := fun h => hCN (hinj h)
  have hAM' : (0 : Plane) ≠ M' := by
    intro h
    exact hAM (hinj (fA.trans h))
  have hAN' : (0 : Plane) ≠ N' := by
    intro h
    exact hAN (hinj (fA.trans h))
  have hMN' : M' ≠ N' := fun h => hMN (hinj h)
  have hNB' : N' ≠ 1 := by
    intro h
    exact hNB (hinj (h.trans fB.symm))
  have hND' : N' ≠ D' := fun h => hND (hinj h)
  have hMB' : M' ≠ 1 := by
    intro h
    exact hMB (hinj (h.trans fB.symm))
  have hMD' : M' ≠ D' := fun h => hMD (hinj h)
  have hBD' : (1 : Plane) ≠ D' := by
    intro h
    exact hBD (hinj (fB.trans h))
  have hbetween' : between C' M' D' := by
    simpa [C', M', D', f] using between_sim (A := A) (B := B) hAB hbetween
  have hparallel' : cross (D' - C') 1 = 0 := by
    have h := cross_sim (A := A) (B := B) (X := D) (Y := C) (Z := B) (W := A) hparallel
    simpa [C', D', f, fA, fB] using h
  have hC1' : dist O1' C' = r1' := by
    change dist (f O1) (f C) = r1'
    rw [dist_sim, hC1]
  have hA1' : dist O1' (0 : Plane) = r1' := by
    rw [show (0 : Plane) = f A from fA.symm]
    change dist (f O1) (f A) = r1'
    rw [dist_sim, hA1]
  have hM1' : dist O1' M' = r1' := by
    change dist (f O1) (f M) = r1'
    rw [dist_sim, hM1]
  have hN1' : dist O1' N' = r1' := by
    change dist (f O1) (f N) = r1'
    rw [dist_sim, hN1]
  have hO1' : dot ((0 : Plane) - O1') 1 = 0 := by
    have h := dot_sim (A := A) (B := B) (X := A) (Y := O1) (Z := B) (W := A) hO1
    simpa [O1', f, fA, fB] using h
  have hN2' : dist O2' N' = r2' := by
    change dist (f O2) (f N) = r2'
    rw [dist_sim, hN2]
  have hM2' : dist O2' M' = r2' := by
    change dist (f O2) (f M) = r2'
    rw [dist_sim, hM2]
  have hB2' : dist O2' (1 : Plane) = r2' := by
    rw [show (1 : Plane) = f B from fB.symm]
    change dist (f O2) (f B) = r2'
    rw [dist_sim, hB2]
  have hD2' : dist O2' D' = r2' := by
    change dist (f O2) (f D) = r2'
    rw [dist_sim, hD2]
  have hO2' : dot ((1 : Plane) - O2') ((0 : Plane) - 1) = 0 := by
    have h := dot_sim (A := A) (B := B) (X := B) (Y := O2) (Z := A) (W := B) hO2
    simpa [O2', f, fA, fB] using h
  have hP1' : onSegment N' (0 : Plane) P' := by
    have h := onSegment_sim (A := A) (B := B) hAB hP1seg
    simpa [N', P', f, fA] using h
  have hP2' : onSegment C' M' P' := by
    have h := onSegment_sim (A := A) (B := B) hAB hP2seg
    simpa [C', M', P', f] using h
  have hQ1' : onSegment N' (1 : Plane) Q' := by
    have h := onSegment_sim (A := A) (B := B) hAB hQ1seg
    simpa [N', Q', f, fB] using h
  have hQ2' : onSegment M' D' Q' := by
    have h := onSegment_sim (A := A) (B := B) hAB hQ2seg
    simpa [M', D', Q', f] using h
  have hE1' : onRay C' (0 : Plane) E' := by
    have h := onRay_sim (A := A) (B := B) hAB hE1ray
    simpa [C', E', f, fA] using h
  have hE2' : onRay D' (1 : Plane) E' := by
    have h := onRay_sim (A := A) (B := B) hAB hE2ray
    simpa [D', E', f, fB] using h
  have hr1' : 0 < r1' := div_pos hr1 hnormpos
  have hr2' : 0 < r2' := div_pos hr2 hnormpos
  have hnorm := normalized_main C' D' M' N' P' Q' E' O1' O2' r1' r2'
    hC0' hCM' hMD' hCN' hAM' hAN' hMN' hNB' hND' hMB' hBD'
    hbetween' hparallel' hr1' hr2'
    hC1' hA1' hM1' hN1' hO1' hN2' hM2' hB2' hD2' hO2'
    hP1' hP2' hQ1' hQ2' hE1' hE2'
  have hPE : dist P' E' = dist P E / ‖B - A‖ := by
    simpa [P', E', f] using dist_sim (A := A) (B := B) (X := P) (Y := E)
  have hQE : dist Q' E' = dist Q E / ‖B - A‖ := by
    simpa [Q', E', f] using dist_sim (A := A) (B := B) (X := Q) (Y := E)
  rw [hPE, hQE] at hnorm
  exact (div_left_inj₀ (ne_of_gt hnormpos)).mp hnorm

end Imo2000P1
