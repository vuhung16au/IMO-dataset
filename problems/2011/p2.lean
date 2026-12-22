/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2011/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2011P2` -> `Imo2011P2`; `public theorem main`
-> `public theorem imo_2011_p2`; this provenance header added.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Imo2011P2

/-- The Euclidean plane, represented by the complex numbers. -/
public abbrev Plane := ℂ

/-- The signed area (two-dimensional cross product) of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The angle, in `(0, π]`, through which one must rotate the direction `v`
clockwise to obtain a line parallel to the direction `w`. A direction parallel
to `v` is assigned the angle `π`, because after an infinitesimal rotation the
line no longer contains the old pivot and the same line direction is reached
again only after a half-turn. -/
@[expose] public noncomputable def cwAngle (v w : Plane) : ℝ :=
  let a := Complex.arg (w / v)
  if (w / v).im = 0 then Real.pi
  else if 0 < a then Real.pi - a else -a

/-- Rotate a direction vector clockwise by the angle `θ`. -/
@[expose] public noncomputable def rotateCW (v : Plane) (θ : ℝ) : Plane :=
  v * Complex.exp (-(θ : ℂ) * Complex.I)

/-- An initial windmill state: the line through `p` in direction `v` contains
no point of `S` other than `p`. -/
@[expose] public def initial (S : Finset Plane) (p v : Plane) : Prop :=
  p ∈ S ∧ v ≠ 0 ∧ ∀ q ∈ S, q ≠ p → cross v (q - p) ≠ 0

/-- One windmill step. Starting from pivot `p` with oriented line direction
`v`, the line rotates clockwise about `p` to the first point `q` of `S`
(`q ≠ p`) that it meets; `q` becomes the new pivot and the new direction is the
old direction rotated clockwise by that smallest positive angle. The minimum
condition selects the first point met. -/
@[expose] public noncomputable def nextState
    (S : Finset Plane) (p v q w : Plane) : Prop :=
  q ∈ S ∧ q ≠ p ∧
    w = rotateCW v (cwAngle v (q - p)) ∧
    ∀ r ∈ S, r ≠ p → cwAngle v (q - p) ≤ cwAngle v (r - p)

/-- Every point of `S` occurs as pivot infinitely often in the pivot
sequence. -/
@[expose] public def visitsInfinitely (S : Finset Plane) (p : ℕ → Plane) : Prop :=
  ∀ q ∈ S, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p n = q

/-- Complete statement of IMO 2011 Problem 2.

Points are represented in the complex plane. The set `S` is a finite set of at
least two points with no three collinear. An initial state is a pivot `p0` and
a nonzero direction `v0` whose line contains no other point of `S`. The
sequence `pseq` of pivots and the sequence `vseq` of oriented line directions
satisfy the windmill step rule `nextState` at every step. Since no three points
of `S` are collinear, the next pivot is unique, so this is the windmill process
of the statement. The conclusion is that some initial state has a run in which
every point of `S` is used as a pivot infinitely many times. -/
@[expose] public def statement : Prop :=
  ∀ S : Finset Plane,
    2 ≤ S.card →
    (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      cross (q - p) (r - p) ≠ 0) →
    ∃ p0 v0 : Plane,
      initial S p0 v0 ∧
      ∃ (pseq vseq : ℕ → Plane),
        pseq 0 = p0 ∧ vseq 0 = v0 ∧
        (∀ n : ℕ, pseq n ∈ S) ∧
        (∀ n : ℕ, vseq n ≠ 0) ∧
        (∀ n : ℕ,
          nextState S (pseq n) (vseq n) (pseq (n + 1)) (vseq (n + 1))) ∧
        visitsInfinitely S pseq

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross, mul_comm]

private lemma cross_antisymm (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_add_left (u₁ u₂ v : Plane) :
    cross (u₁ + u₂) v = cross u₁ v + cross u₂ v := by
  simp [cross]; ring

private lemma cross_add_right (u v₁ v₂ : Plane) :
    cross u (v₁ + v₂) = cross u v₁ + cross u v₂ := by
  simp [cross]; ring

private lemma cross_sub_left (u₁ u₂ v : Plane) :
    cross (u₁ - u₂) v = cross u₁ v - cross u₂ v := by
  simp [cross]; ring

private lemma cross_sub_right (u v₁ v₂ : Plane) :
    cross u (v₁ - v₂) = cross u v₁ - cross u v₂ := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) :
    cross (c • u) v = c * cross u v := by
  simp [cross, Complex.real_smul]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) :
    cross u (c • v) = c * cross u v := by
  simp [cross, Complex.real_smul]; ring

private lemma cross_eq_zero_iff (u v : Plane) (hu : u ≠ 0) :
    cross u v = 0 ↔ ∃ c : ℝ, v = c • u := by
  constructor
  · intro h
    by_cases hre : u.re = 0
    · have him : u.im ≠ 0 := by
        intro him
        apply hu
        exact Complex.ext hre him
      refine ⟨v.im / u.im, Complex.ext ?_ ?_⟩
      · simp [Complex.real_smul, hre]
        have : u.re * v.im - u.im * v.re = 0 := h
        rw [hre, zero_mul, zero_sub, neg_eq_zero] at this
        exact (mul_eq_zero.mp this).resolve_left him
      · simp [Complex.real_smul]
        exact (div_mul_cancel₀ v.im him).symm
    · refine ⟨v.re / u.re, Complex.ext ?_ ?_⟩
      · simp [Complex.real_smul]
        exact (div_mul_cancel₀ v.re hre).symm
      · simp [Complex.real_smul]
        have : u.re * v.im - u.im * v.re = 0 := h
        field_simp
        linarith
  · rintro ⟨c, rfl⟩
    rw [cross_smul_right, cross_self, mul_zero]

private lemma div_im_eq_cross (v w : Plane) :
    (w / v).im = cross v w / Complex.normSq v := by
  simp [cross, Complex.div_im, Complex.normSq_apply]
  ring

private lemma rotateCW_ne_zero (v : Plane) (θ : ℝ) (hv : v ≠ 0) :
    rotateCW v θ ≠ 0 := by
  simp [rotateCW, hv, Complex.exp_ne_zero]

private lemma rotateCW_zero (v : Plane) : rotateCW v 0 = v := by
  simp [rotateCW]

private lemma rotateCW_add (v : Plane) (θ₁ θ₂ : ℝ) :
    rotateCW (rotateCW v θ₁) θ₂ = rotateCW v (θ₁ + θ₂) := by
  simp only [rotateCW, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma rotateCW_pi (v : Plane) : rotateCW v Real.pi = -v := by
  simp [rotateCW, Complex.exp_neg, Complex.exp_pi_mul_I]

private lemma rotateCW_two_pi (v : Plane) : rotateCW v (2 * Real.pi) = v := by
  have : (-(2 * Real.pi : ℂ) * Complex.I) = -(2 * Real.pi * Complex.I) := by ring
  simp [rotateCW, Complex.exp_neg, Complex.exp_two_pi_mul_I]

private lemma cross_rotateCW (v w : Plane) (θ : ℝ) :
    cross (rotateCW v θ) w =
      Real.cos θ * cross v w + Real.sin θ * (v.re * w.re + v.im * w.im) := by
  have hexp : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  simp only [rotateCW, hexp, cross, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma cwAngle_pos (v w : Plane) : 0 < cwAngle v w := by
  unfold cwAngle
  dsimp only
  split_ifs with him hpos
  · exact Real.pi_pos
  · have hle : Complex.arg (w / v) ≤ Real.pi := Complex.arg_le_pi _
    have hne : Complex.arg (w / v) ≠ Real.pi := by
      intro h
      rw [Complex.arg_eq_pi_iff] at h
      exact him h.2
    have hlt : Complex.arg (w / v) < Real.pi := lt_of_le_of_ne hle hne
    linarith
  · have hge : -Real.pi < Complex.arg (w / v) := Complex.neg_pi_lt_arg _
    have hle : Complex.arg (w / v) ≤ 0 := not_lt.mp hpos
    have hne : Complex.arg (w / v) ≠ 0 := by
      intro h
      have := Complex.arg_eq_zero_iff.mp h
      exact him this.2
    have hlt : Complex.arg (w / v) < 0 := lt_of_le_of_ne hle hne
    linarith

private lemma cwAngle_le_pi (v w : Plane) : cwAngle v w ≤ Real.pi := by
  unfold cwAngle
  dsimp only
  split_ifs with him hpos
  · exact le_rfl
  · linarith
  · have hgt : -Real.pi < Complex.arg (w / v) := Complex.neg_pi_lt_arg _
    linarith

private lemma cwAngle_eq_pi_of_cross_eq_zero (v w : Plane) (hc : cross v w = 0) :
    cwAngle v w = Real.pi := by
  unfold cwAngle
  have him : (w / v).im = 0 := by
    rw [div_im_eq_cross, hc, zero_div]
  simp [him]

private lemma cwAngle_lt_pi_of_cross_ne_zero (v w : Plane) (hv : v ≠ 0)
    (hc : cross v w ≠ 0) : cwAngle v w < Real.pi := by
  unfold cwAngle
  have him : (w / v).im ≠ 0 := by
    rw [div_im_eq_cross]
    exact div_ne_zero hc (Complex.normSq_pos.mpr hv).ne'
  simp only [him, ↓reduceIte]
  split_ifs with hpos
  · linarith
  · have hgt : -Real.pi < Complex.arg (w / v) := Complex.neg_pi_lt_arg _
    linarith

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z := by
  by_contra hle
  push Not at hle
  have hgt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hsin_le : Real.sin (Complex.arg z) ≤ 0 := by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -Complex.arg z) (by linarith) (by linarith)
    rw [Real.sin_neg] at this
    linarith
  have hsin_pos : 0 < Real.sin (Complex.arg z) := by
    rw [Complex.sin_arg]
    exact div_pos hz (norm_pos_iff.mpr (fun h => by simp [h] at hz))
  linarith

private lemma div_rotateCW (v w : Plane) (θ : ℝ) :
    w / rotateCW v θ =
      (‖w / v‖ : ℂ) * Complex.exp (((Complex.arg (w / v) + θ : ℝ) : ℂ) * Complex.I) := by
  have h1 : w / rotateCW v θ = (w / v) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [rotateCW]
    rw [div_mul_eq_div_div, div_eq_mul_inv,
      show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring,
      Complex.exp_neg, inv_inv]
  rw [h1]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (w / v)]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma rotateCW_cwAngle (v w : Plane) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ rotateCW v (cwAngle v w) = c • w ∧
      (0 < cross v w → c < 0) ∧ (cross v w < 0 → 0 < c) := by
  have hdiv_ne : w / v ≠ 0 := div_ne_zero hw hv
  have hnorm_pos : 0 < ‖w / v‖ := norm_pos_iff.mpr hdiv_ne
  by_cases hc : cross v w = 0
  · rw [cwAngle_eq_pi_of_cross_eq_zero v w hc, rotateCW_pi]
    obtain ⟨c, hc_eq⟩ := (cross_eq_zero_iff w v hw).mp (by rw [cross_antisymm, hc, neg_zero])
    have hc_ne : c ≠ 0 := by
      rintro rfl
      simp at hc_eq
      exact hv hc_eq
    refine ⟨-c, neg_ne_zero.mpr hc_ne, ?_, fun h => absurd hc h.ne', fun h => absurd hc h.ne⟩
    rw [hc_eq, neg_smul]
  · have him : (w / v).im ≠ 0 := by
      rw [div_im_eq_cross]
      exact div_ne_zero hc (Complex.normSq_pos.mpr hv).ne'
    have hdiv := div_rotateCW v w (cwAngle v w)
    have hrot_ne : rotateCW v (cwAngle v w) ≠ 0 := rotateCW_ne_zero v _ hv
    by_cases hc_pos : 0 < cross v w
    · have him_pos : 0 < (w / v).im := by
        rw [div_im_eq_cross]
        exact div_pos hc_pos (Complex.normSq_pos.mpr hv)
      have harg_pos : 0 < Complex.arg (w / v) := arg_pos_of_im_pos him_pos
      have hcw : cwAngle v w = Real.pi - Complex.arg (w / v) := by
        simp [cwAngle, him, harg_pos]
      rw [hcw] at hdiv hrot_ne
      have hsum : Complex.arg (w / v) + (Real.pi - Complex.arg (w / v)) = Real.pi := by ring
      rw [hsum, Complex.exp_pi_mul_I] at hdiv
      have hdiv' : w / rotateCW v (Real.pi - Complex.arg (w / v)) = (-‖w / v‖ : ℝ) := by
        simpa using hdiv
      refine ⟨-(1 / ‖w / v‖), neg_ne_zero.mpr (one_div_ne_zero hnorm_pos.ne'), ?_,
        fun _ => neg_lt_zero.mpr (one_div_pos.mpr hnorm_pos), fun h => absurd h (not_lt.mpr hc_pos.le)⟩
      rw [hcw]
      have hmul : rotateCW v (Real.pi - Complex.arg (w / v)) * (-‖w / v‖ : ℂ) = w := by
        have := congr_arg (rotateCW v (Real.pi - Complex.arg (w / v)) * ·) hdiv'
        rw [mul_div_cancel₀ _ hrot_ne] at this
        simpa using this.symm
      rw [Complex.real_smul]
      conv_rhs => arg 2; rw [← hmul]
      push_cast
      have : (‖w / v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      field_simp
    · have hc_neg : cross v w < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc
      have him_neg : (w / v).im < 0 := by
        rw [div_im_eq_cross]
        exact div_neg_of_neg_of_pos hc_neg (Complex.normSq_pos.mpr hv)
      have harg_neg : Complex.arg (w / v) < 0 := Complex.arg_neg_iff.mpr him_neg
      have hcw : cwAngle v w = -Complex.arg (w / v) := by
        simp [cwAngle, him, not_lt.mpr harg_neg.le]
      rw [hcw] at hdiv hrot_ne
      have hsum : Complex.arg (w / v) + -Complex.arg (w / v) = 0 := by ring
      rw [hsum, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hdiv
      refine ⟨1 / ‖w / v‖, one_div_ne_zero hnorm_pos.ne', ?_,
        fun h => absurd h hc_pos, fun _ => one_div_pos.mpr hnorm_pos⟩
      rw [hcw]
      have hmul : rotateCW v (-Complex.arg (w / v)) * (‖w / v‖ : ℂ) = w := by
        have := congr_arg (rotateCW v (-Complex.arg (w / v)) * ·) hdiv
        rw [mul_div_cancel₀ _ hrot_ne] at this
        exact this.symm
      rw [Complex.real_smul]
      conv_rhs => arg 2; rw [← hmul]
      push_cast
      have : (‖w / v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      field_simp

private lemma cross_rotateCW_lt_cwAngle (v w : Plane) (hv : v ≠ 0) (hw : w ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < cwAngle v w) :
    (0 < cross v w → 0 < cross (rotateCW v θ) w) ∧
    (cross v w < 0 → cross (rotateCW v θ) w < 0) := by
  have hdiv_ne : w / v ≠ 0 := div_ne_zero hw hv
  have hnorm_pos : 0 < ‖w / v‖ := norm_pos_iff.mpr hdiv_ne
  have hrot_ne : rotateCW v θ ≠ 0 := rotateCW_ne_zero v θ hv
  have him_rot : (w / rotateCW v θ).im = ‖w / v‖ * Real.sin (Complex.arg (w / v) + θ) := by
    rw [div_rotateCW, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_add, zero_mul, mul_one]
  rw [div_im_eq_cross] at him_rot
  have hnsq : 0 < Complex.normSq (rotateCW v θ) := Complex.normSq_pos.mpr hrot_ne
  constructor
  · intro hc_pos
    have him_pos : 0 < (w / v).im := by
      rw [div_im_eq_cross]
      exact div_pos hc_pos (Complex.normSq_pos.mpr hv)
    have harg_pos : 0 < Complex.arg (w / v) := arg_pos_of_im_pos him_pos
    have hcw : cwAngle v w = Real.pi - Complex.arg (w / v) := by
      simp [cwAngle, him_pos.ne', harg_pos]
    rw [hcw] at hθ
    have hsin : 0 < Real.sin (Complex.arg (w / v) + θ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hdiv_pos : 0 < cross (rotateCW v θ) w / Complex.normSq (rotateCW v θ) := by
      rw [him_rot]
      exact mul_pos hnorm_pos hsin
    exact (div_pos_iff_of_pos_right hnsq).mp hdiv_pos
  · intro hc_neg
    have him_neg : (w / v).im < 0 := by
      rw [div_im_eq_cross]
      exact div_neg_of_neg_of_pos hc_neg (Complex.normSq_pos.mpr hv)
    have harg_neg : Complex.arg (w / v) < 0 := Complex.arg_neg_iff.mpr him_neg
    have harg_gt : -Real.pi < Complex.arg (w / v) := Complex.neg_pi_lt_arg _
    have hcw : cwAngle v w = -Complex.arg (w / v) := by
      simp [cwAngle, him_neg.ne, not_lt.mpr harg_neg.le]
    rw [hcw] at hθ
    have hsin : Real.sin (Complex.arg (w / v) + θ) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := -(Complex.arg (w / v) + θ))
        (by linarith) (by linarith)
      rw [Real.sin_neg] at this
      linarith
    have hdiv_neg : cross (rotateCW v θ) w / Complex.normSq (rotateCW v θ) < 0 := by
      rw [him_rot]
      exact mul_neg_of_pos_of_neg hnorm_pos hsin
    exact (div_neg_iff.mp hdiv_neg).elim (fun h => absurd h.2 (not_lt.mpr hnsq.le)) And.left

private lemma cross_rotateCW_smul (v w : Plane) (c θ : ℝ) (hc : w = c • v) :
    cross (rotateCW v θ) w = c * Complex.normSq v * Real.sin θ := by
  rw [cross_rotateCW, hc, cross_smul_right, cross_self, mul_zero, mul_zero, zero_add]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero, Complex.normSq_apply]
  ring

private lemma cross_rotateCW_gt_cwAngle (v w : Plane) (hv : v ≠ 0) (hw : w ≠ 0)
    (θ : ℝ) (hθ : cwAngle v w < θ) (hθpi : θ ≤ Real.pi) :
    (0 < cross v w → cross (rotateCW v θ) w < 0) ∧
    (cross v w < 0 → 0 < cross (rotateCW v θ) w) := by
  obtain ⟨c, hc_ne, hrot, hc_pos, hc_neg⟩ := rotateCW_cwAngle v w hv hw
  have hθ0 : 0 < cwAngle v w := cwAngle_pos v w
  have hdiff_pos : 0 < θ - cwAngle v w := by linarith
  have hdiff_lt : θ - cwAngle v w < Real.pi := by linarith
  have hsin : 0 < Real.sin (θ - cwAngle v w) := Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt
  have hnsq : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw
  have heq : cross (rotateCW v θ) w = c * Complex.normSq w * Real.sin (θ - cwAngle v w) := by
    have h1 : rotateCW v θ = rotateCW (rotateCW v (cwAngle v w)) (θ - cwAngle v w) := by
      rw [rotateCW_add]; congr 1; ring
    rw [h1, hrot]
    have h2 : rotateCW (c • w) (θ - cwAngle v w) = c • rotateCW w (θ - cwAngle v w) := by
      simp [rotateCW, Complex.real_smul]; ring
    rw [h2, cross_smul_left, cross_rotateCW_smul w w 1 (θ - cwAngle v w) (one_smul ℝ w).symm]
    ring
  constructor
  · intro hpos
    rw [heq]
    have hc' : c < 0 := hc_pos hpos
    nlinarith [mul_pos hnsq hsin]
  · intro hneg
    rw [heq]
    have hc' : 0 < c := hc_neg hneg
    nlinarith [mul_pos hnsq hsin]

private lemma cross_eq_zero_of_cwAngle_eq (v w₁ w₂ : Plane) (hv : v ≠ 0)
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (heq : cwAngle v w₁ = cwAngle v w₂) :
    cross w₁ w₂ = 0 := by
  obtain ⟨c₁, hc₁, hrot₁, _⟩ := rotateCW_cwAngle v w₁ hv hw₁
  obtain ⟨c₂, hc₂, hrot₂, _⟩ := rotateCW_cwAngle v w₂ hv hw₂
  rw [heq] at hrot₁
  have h12 : c₁ • w₁ = c₂ • w₂ := hrot₁.symm.trans hrot₂
  have hc : c₁ * cross w₁ w₂ = 0 := by
    rw [← cross_smul_left, h12, cross_smul_left, cross_self, mul_zero]
  exact (mul_eq_zero.mp hc).resolve_left hc₁

private noncomputable def leftCount (S : Finset Plane) (p v : Plane) : ℕ :=
  (S.filter (fun r => 0 < cross v (r - p))).card

private noncomputable def rightCount (S : Finset Plane) (p v : Plane) : ℕ :=
  (S.filter (fun r => cross v (r - p) < 0)).card

private lemma exists_good_dir (S : Finset Plane) (p : Plane) :
    ∃ u : Plane, u ≠ 0 ∧ ∀ r ∈ S, r ≠ p → cross u (r - p) ≠ 0 := by
  let bad := (S.erase p).image (fun r => (r - p).im / (r - p).re)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨1 + (t : ℂ) * Complex.I, ?_, ?_⟩
  · intro h
    have := congr_arg Complex.re h
    simp at this
  · intro r hr hrp hcross
    have hre : cross (1 + (t : ℂ) * Complex.I) (r - p) = (r - p).im - t * (r - p).re := by
      simp [cross]
    rw [hre] at hcross
    by_cases h0 : (r - p).re = 0
    · rw [h0, mul_zero, sub_zero] at hcross
      apply hrp
      exact sub_eq_zero.mp (Complex.ext h0 hcross)
    · apply ht
      rw [Finset.mem_image]
      refine ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, ?_⟩
      field_simp
      linarith

private lemma leftCount_neg (S : Finset Plane) (p u : Plane)
    (hp : p ∈ S) (hgood : ∀ r ∈ S, r ≠ p → cross u (r - p) ≠ 0) :
    leftCount S p (-u) = (S.card - 1) - leftCount S p u := by
  unfold leftCount
  have h1 : S.filter (fun r => 0 < cross (-u) (r - p)) =
      (S.erase p).filter (fun r => ¬ (0 < cross u (r - p))) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hneg⟩
      have hc : cross (-u) (r - p) = -cross u (r - p) := by simp [cross]; ring
      rw [hc] at hneg
      have hrp : r ≠ p := by rintro rfl; simp [cross] at hneg
      exact ⟨⟨hrp, hr⟩, by linarith⟩
    · rintro ⟨⟨hrp, hr⟩, hnot⟩
      have hc : cross (-u) (r - p) = -cross u (r - p) := by simp [cross]; ring
      have hne := hgood r hr hrp
      rw [hc]
      refine ⟨hr, ?_⟩
      linarith [lt_of_le_of_ne (not_lt.mp hnot) hne]
  have h2 : S.filter (fun r => 0 < cross u (r - p)) =
      (S.erase p).filter (fun r => 0 < cross u (r - p)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hpos⟩
      have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
      exact ⟨⟨hrp, hr⟩, hpos⟩
    · rintro ⟨⟨_, hr⟩, hpos⟩
      exact ⟨hr, hpos⟩
  rw [h1, h2]
  have hsum := Finset.card_filter_add_card_filter_not (s := S.erase p)
    (p := fun r => 0 < cross u (r - p))
  rw [Finset.card_erase_of_mem hp] at hsum
  omega

private lemma cross_rotateCW_same_sign (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hc : cross u w ≠ 0) (a b : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hbpi : b ≤ Real.pi)
    (ha : a ≠ cwAngle u w) (hb : b ≠ cwAngle u w)
    (hnot : ¬ (a < cwAngle u w ∧ cwAngle u w < b)) :
    0 < cross (rotateCW u a) w ↔ 0 < cross (rotateCW u b) w := by
  have hcw_ne : ∀ t, t ≠ cwAngle u w → (t < cwAngle u w ∨ cwAngle u w < t) :=
    fun t ht => lt_or_gt_of_ne ht
  rcases hcw_ne a ha with ha_lt | ha_gt
  · have hb_lt : b < cwAngle u w := by
      rcases hcw_ne b hb with h | h
      · exact h
      · exact absurd ⟨ha_lt, h⟩ hnot
    have ha_sign := cross_rotateCW_lt_cwAngle u w hu hw a ha0 ha_lt
    have hb_sign := cross_rotateCW_lt_cwAngle u w hu hw b (by linarith) hb_lt
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · constructor <;> intro h
      · exact absurd (ha_sign.2 hc_neg) (not_lt.mpr h.le)
      · exact absurd (hb_sign.2 hc_neg) (not_lt.mpr h.le)
    · exact ⟨fun _ => hb_sign.1 hc_pos, fun _ => ha_sign.1 hc_pos⟩
  · have hb_gt : cwAngle u w < b := by linarith
    have ha_sign := cross_rotateCW_gt_cwAngle u w hu hw a ha_gt (by linarith)
    have hb_sign := cross_rotateCW_gt_cwAngle u w hu hw b hb_gt hbpi
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
    · exact ⟨fun _ => hb_sign.2 hc_neg, fun _ => ha_sign.2 hc_neg⟩
    · constructor <;> intro h
      · exact absurd (ha_sign.1 hc_pos) (not_lt.mpr h.le)
      · exact absurd (hb_sign.1 hc_pos) (not_lt.mpr h.le)

private lemma exists_balanced_dir (S : Finset Plane)
    (hnocoll : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      cross (q - p) (r - p) ≠ 0)
    (p : Plane) (hp : p ∈ S) :
    ∃ v : Plane, initial S p v ∧ leftCount S p v = (S.card - 1) / 2 := by
  obtain ⟨u, hu, hgood⟩ := exists_good_dir S p
  let B : Finset ℝ := (S.erase p).image (fun r => cwAngle u (r - p))
  let f : ℝ → ℕ := fun t => leftCount S p (rotateCW u t)
  let k : ℕ := (S.card - 1) / 2
  have hB_mem : ∀ t, 0 ≤ t → t ≤ Real.pi → t ∉ B →
      ∀ r ∈ S, r ≠ p → cross (rotateCW u t) (r - p) ≠ 0 := by
    intro t ht0 htpi htB r hr hrp
    have hcw_ne : t ≠ cwAngle u (r - p) := by
      intro h
      apply htB
      rw [Finset.mem_image]
      exact ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, h.symm⟩
    have hr_ne : r - p ≠ 0 := sub_ne_zero.mpr hrp
    rcases lt_or_gt_of_ne hcw_ne with hlt | hgt
    · have hs := cross_rotateCW_lt_cwAngle u (r - p) hu hr_ne t ht0 hlt
      rcases lt_or_gt_of_ne (hgood r hr hrp) with hc_neg | hc_pos
      · exact (hs.2 hc_neg).ne
      · exact (hs.1 hc_pos).ne'
    · have hs := cross_rotateCW_gt_cwAngle u (r - p) hu hr_ne t hgt htpi
      rcases lt_or_gt_of_ne (hgood r hr hrp) with hc_neg | hc_pos
      · exact (hs.2 hc_neg).ne'
      · exact (hs.1 hc_pos).ne
  have h0B : (0 : ℝ) ∉ B := by
    intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨r, _, hr⟩
    linarith [cwAngle_pos u (r - p)]
  have hpiB : Real.pi ∉ B := by
    intro h
    rw [Finset.mem_image] at h
    rcases h with ⟨r, hr, hr_eq⟩
    rw [Finset.mem_erase] at hr
    have hlt := cwAngle_lt_pi_of_cross_ne_zero u (r - p) hu (hgood r hr.2 hr.1)
    linarith
  have hclaim : ∀ n : ℕ, ∀ a b : ℝ,
      0 ≤ a → a < b → b ≤ Real.pi → a ∉ B → b ∉ B →
      (B.filter (fun θ => a < θ ∧ θ < b)).card = n →
      min (f a) (f b) ≤ k → k ≤ max (f a) (f b) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ Real.pi ∧ t ∉ B ∧ f t = k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b ha0 hab hbpi haB hbB hcard hkmin hkmax
      by_cases h0 : n = 0
      · subst h0
        have hfa_fb : f a = f b := by
          unfold f leftCount
          congr 1
          ext r
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨hr, hpos⟩ <;> refine ⟨hr, ?_⟩
          · have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
            have ha' : a ≠ cwAngle u (r - p) := fun h => haB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, h.symm⟩)
            have hb' : b ≠ cwAngle u (r - p) := fun h => hbB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, h.symm⟩)
            have hnot : ¬ (a < cwAngle u (r - p) ∧ cwAngle u (r - p) < b) := by
              intro hbt
              have hmem : cwAngle u (r - p) ∈ B.filter (fun θ => a < θ ∧ θ < b) := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, rfl⟩, hbt⟩
              have := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            exact (cross_rotateCW_same_sign u (r - p) hu (sub_ne_zero.mpr hrp)
              (hgood r hr hrp) a b ha0 hab hbpi ha' hb' hnot).mp hpos
          · have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
            have ha' : a ≠ cwAngle u (r - p) := fun h => haB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, h.symm⟩)
            have hb' : b ≠ cwAngle u (r - p) := fun h => hbB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, h.symm⟩)
            have hnot : ¬ (a < cwAngle u (r - p) ∧ cwAngle u (r - p) < b) := by
              intro hbt
              have hmem : cwAngle u (r - p) ∈ B.filter (fun θ => a < θ ∧ θ < b) := by
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hr⟩, rfl⟩, hbt⟩
              have := Finset.card_pos.mpr ⟨_, hmem⟩
              omega
            exact (cross_rotateCW_same_sign u (r - p) hu (sub_ne_zero.mpr hrp)
              (hgood r hr hrp) a b ha0 hab hbpi ha' hb' hnot).mpr hpos
        have hfak : f a = k := by omega
        exact ⟨a, ha0, by linarith, haB, hfak⟩
      · by_cases h1 : n = 1
        · subst h1
          obtain ⟨θ₀, hθ₀_eq⟩ := Finset.card_eq_one.mp hcard
          have hθ₀_mem : θ₀ ∈ B := by
            have : θ₀ ∈ B.filter (fun θ => a < θ ∧ θ < b) := by rw [hθ₀_eq]; simp
            exact (Finset.mem_filter.mp this).1
          rw [Finset.mem_image] at hθ₀_mem
          rcases hθ₀_mem with ⟨r₀, hr₀_erase, hr₀_ang⟩
          obtain ⟨hr₀p, hr₀⟩ := Finset.mem_erase.mp hr₀_erase
          have hsame : ∀ r ∈ S.erase r₀,
              0 < cross (rotateCW u a) (r - p) ↔ 0 < cross (rotateCW u b) (r - p) := by
            intro r hr
            obtain ⟨hrr₀, hrS⟩ := Finset.mem_erase.mp hr
            by_cases hrp : r = p
            · subst hrp; simp [cross]
            · have ha' : a ≠ cwAngle u (r - p) := fun h => haB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hrS⟩, h.symm⟩)
              have hb' : b ≠ cwAngle u (r - p) := fun h => hbB (Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hrS⟩, h.symm⟩)
              have hnot : ¬ (a < cwAngle u (r - p) ∧ cwAngle u (r - p) < b) := by
                intro hbt
                have hmem : cwAngle u (r - p) ∈ B.filter (fun θ => a < θ ∧ θ < b) := by
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_erase.mpr ⟨hrp, hrS⟩, rfl⟩, hbt⟩
                rw [hθ₀_eq, Finset.mem_singleton] at hmem
                have hcross0 := cross_eq_zero_of_cwAngle_eq u (r - p) (r₀ - p) hu
                  (sub_ne_zero.mpr hrp) (sub_ne_zero.mpr hr₀p) (hmem.trans hr₀_ang.symm)
                exact hnocoll p hp r hrS r₀ hr₀ (Ne.symm hrp) (Ne.symm hr₀p) hrr₀ hcross0
              exact cross_rotateCW_same_sign u (r - p) hu (sub_ne_zero.mpr hrp)
                (hgood r hrS hrp) a b ha0 hab hbpi ha' hb' hnot
          have hdiff : f a ≤ f b + 1 ∧ f b ≤ f a + 1 := by
            let Fa := S.filter (fun r => 0 < cross (rotateCW u a) (r - p))
            let Fb := S.filter (fun r => 0 < cross (rotateCW u b) (r - p))
            have heq_erase : Fa.erase r₀ = Fb.erase r₀ := by
              ext r
              simp only [Fa, Fb, Finset.mem_erase, Finset.mem_filter]
              constructor <;> rintro ⟨hrr₀, hrS, hpos⟩ <;> refine ⟨hrr₀, hrS, ?_⟩
              · exact (hsame r (Finset.mem_erase.mpr ⟨hrr₀, hrS⟩)).mp hpos
              · exact (hsame r (Finset.mem_erase.mpr ⟨hrr₀, hrS⟩)).mpr hpos
            have hcard_a1 : (Fa.erase r₀).card ≤ Fa.card := Finset.card_erase_le
            have hcard_a2 : Fa.card ≤ (Fa.erase r₀).card + 1 := by
              by_cases h : r₀ ∈ Fa
              · rw [Finset.card_erase_of_mem h]; omega
              · rw [Finset.erase_eq_of_notMem h]; omega
            have hcard_b1 : (Fb.erase r₀).card ≤ Fb.card := Finset.card_erase_le
            have hcard_b2 : Fb.card ≤ (Fb.erase r₀).card + 1 := by
              by_cases h : r₀ ∈ Fb
              · rw [Finset.card_erase_of_mem h]; omega
              · rw [Finset.erase_eq_of_notMem h]; omega
            have h1 : Fa.card ≤ Fb.card + 1 ∧ Fb.card ≤ Fa.card + 1 := by
              rw [heq_erase] at hcard_a1 hcard_a2
              omega
            exact h1
          rcases hdiff with ⟨hdiff1, hdiff2⟩
          have hor : f a = k ∨ f b = k := by omega
          rcases hor with hfak | hfbk
          · exact ⟨a, ha0, by linarith, haB, hfak⟩
          · exact ⟨b, by linarith, hbpi, hbB, hfbk⟩
        · have hge2 : 2 ≤ n := by omega
          let Bab := B.filter (fun θ => a < θ ∧ θ < b)
          have hBab_ne : Bab.Nonempty := Finset.card_pos.mp (by
            change (B.filter (fun θ => a < θ ∧ θ < b)).card > 0
            rw [hcard]; omega)
          let θ₀ := Bab.min' hBab_ne
          have hθ₀_mem : θ₀ ∈ Bab := Finset.min'_mem Bab hBab_ne
          have hθ₀_bounds : a < θ₀ ∧ θ₀ < b := (Finset.mem_filter.mp hθ₀_mem).2
          let Bab' := Bab.erase θ₀
          have hBab'_card : Bab'.card = n - 1 := by
            rw [Finset.card_erase_of_mem hθ₀_mem, hcard]
          have hBab'_ne : Bab'.Nonempty := Finset.card_pos.mp (by omega)
          let θ₁ := Bab'.min' hBab'_ne
          have hθ₁_mem' : θ₁ ∈ Bab' := Finset.min'_mem Bab' hBab'_ne
          have hθ₁_ne : θ₁ ≠ θ₀ := (Finset.mem_erase.mp hθ₁_mem').1
          have hθ₁_mem : θ₁ ∈ Bab := (Finset.mem_erase.mp hθ₁_mem').2
          have hθ₁_bounds : a < θ₁ ∧ θ₁ < b := (Finset.mem_filter.mp hθ₁_mem).2
          have hθ₀_lt_θ₁ : θ₀ < θ₁ := lt_of_le_of_ne (Finset.min'_le Bab θ₁ hθ₁_mem) hθ₁_ne.symm
          let m := (θ₀ + θ₁) / 2
          have hm_def : m = (θ₀ + θ₁) / 2 := rfl
          have ham : a < m := by rw [hm_def]; linarith
          have hmb : m < b := by rw [hm_def]; linarith
          have hm0 : 0 ≤ m := by rw [hm_def]; linarith
          have hmpi : m ≤ Real.pi := by rw [hm_def]; linarith
          have hmB : m ∉ B := by
            intro hmB
            have hm_Bab : m ∈ Bab := Finset.mem_filter.mpr ⟨hmB, ham, hmb⟩
            have hm_ne : m ≠ θ₀ := by rw [hm_def]; linarith
            have hm_Bab' : m ∈ Bab' := Finset.mem_erase.mpr ⟨hm_ne, hm_Bab⟩
            have hle : θ₁ ≤ m := Finset.min'_le Bab' m hm_Bab'
            rw [hm_def] at hle
            linarith
          have hsub1 : (B.filter (fun θ => a < θ ∧ θ < m)).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨θ₁, hθ₁_mem, ?_⟩
              simp only [Finset.mem_filter]
              intro h
              rw [hm_def] at h
              linarith
            · intro x hx
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2.1, by linarith⟩
          have hsub2 : (B.filter (fun θ => m < θ ∧ θ < b)).card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨θ₀, hθ₀_mem, ?_⟩
              simp only [Finset.mem_filter]
              intro h
              rw [hm_def] at h
              linarith
            · intro x hx
              simp only [Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, by linarith, hx.2.2⟩
          by_cases hleft : min (f a) (f m) ≤ k ∧ k ≤ max (f a) (f m)
          · exact ih _ hsub1 a m ha0 ham (by linarith) haB hmB rfl hleft.1 hleft.2
          · have hright : min (f m) (f b) ≤ k ∧ k ≤ max (f m) (f b) := by omega
            exact ih _ hsub2 m b hm0 hmb hbpi hmB hbB rfl hright.1 hright.2
  have hf0 : f 0 = leftCount S p u := by simp [f, rotateCW_zero]
  have hfpi : f Real.pi = (S.card - 1) - leftCount S p u := by
    simp only [f, rotateCW_pi]
    exact leftCount_neg S p u hp hgood
  have hk_between : min (f 0) (f Real.pi) ≤ k ∧ k ≤ max (f 0) (f Real.pi) := by
    rw [hf0, hfpi]
    change min (leftCount S p u) (S.card - 1 - leftCount S p u) ≤ (S.card - 1) / 2 ∧
      (S.card - 1) / 2 ≤ max (leftCount S p u) (S.card - 1 - leftCount S p u)
    omega
  obtain ⟨t, ht0, htpi, htB, hft⟩ :=
    hclaim _ 0 Real.pi le_rfl Real.pi_pos le_rfl h0B hpiB rfl hk_between.1 hk_between.2
  refine ⟨rotateCW u t, ⟨hp, rotateCW_ne_zero u t hu, hB_mem t ht0 htpi htB⟩, hft⟩

private noncomputable def step (S : Finset Plane) (pv : Plane × Plane) : Plane × Plane :=
  let (p, v) := pv
  if h : (S.erase p).Nonempty then
    let q := Classical.choose (Finset.exists_min_image (S.erase p) (fun r => cwAngle v (r - p)) h)
    (q, rotateCW v (cwAngle v (q - p)))
  else pv

private lemma step_spec (S : Finset Plane) (hcard : 2 ≤ S.card) (p v : Plane) (hp : p ∈ S) :
    nextState S p v (step S (p, v)).1 (step S (p, v)).2 := by
  have hne : (S.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  simp only [step, hne, ↓reduceDIte]
  have hspec := Classical.choose_spec
    (Finset.exists_min_image (S.erase p) (fun r => cwAngle v (r - p)) hne)
  obtain ⟨hq_mem, hq_min⟩ := hspec
  obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq_mem
  refine ⟨hqS, hqp, rfl, ?_⟩
  intro r hr hrp
  exact hq_min r (Finset.mem_erase.mpr ⟨hrp, hr⟩)

private def validStepState (S : Finset Plane) (k : ℕ) (p v : Plane) : Prop :=
  p ∈ S ∧ v ≠ 0 ∧
    ((∀ r ∈ S, r ≠ p → cross v (r - p) ≠ 0) ∧ leftCount S p v = k ∨
     ∃ p_prev ∈ S, p_prev ≠ p ∧
       (∀ r ∈ S, r ≠ p → r ≠ p_prev → cross v (r - p) ≠ 0) ∧
       ∃ c : ℝ, c ≠ 0 ∧ p_prev - p = c • v ∧
         (0 < c → leftCount S p v = k - 1) ∧ (c < 0 → leftCount S p v = k))

private lemma validStepState_next (S : Finset Plane) (hcard : 2 ≤ S.card)
    (hnocoll : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      cross (q - p) (r - p) ≠ 0)
    (p v q w : Plane)
    (hinv : validStepState S ((S.card - 1) / 2) p v)
    (hnext : nextState S p v q w) :
    validStepState S ((S.card - 1) / 2) q w := by
  obtain ⟨hp, hv, hcases⟩ := hinv
  obtain ⟨hq, hqp, hw_eq, hmin⟩ := hnext
  have hw_ne : w ≠ 0 := by rw [hw_eq]; exact rotateCW_ne_zero v _ hv
  refine ⟨hq, hw_ne, Or.inr ?_⟩
  have hθ_pos : 0 < cwAngle v (q - p) := cwAngle_pos v (q - p)
  have hθ_le : cwAngle v (q - p) ≤ Real.pi := cwAngle_le_pi v (q - p)
  obtain ⟨c_rot, hc_rot_ne, hrot_eq, hc_rot_pos, hc_rot_neg⟩ :=
    rotateCW_cwAngle v (q - p) hv (sub_ne_zero.mpr hqp)
  rw [← hw_eq] at hrot_eq
  have hp_sub_q : p - q = (-1 / c_rot) • w := by
    have : q - p = (1 / c_rot) • w := by
      rw [hrot_eq, smul_smul, one_div_mul_cancel hc_rot_ne, one_smul]
    rw [← neg_sub q p, this, ← neg_smul]
    congr 1; ring
  have hcross_w_pq : cross w (p - q) = 0 := by
    rw [hp_sub_q, cross_smul_right, cross_self, mul_zero]
  have hcross_w_sub : ∀ r, cross w (r - q) = cross w (r - p) := by
    intro r
    rw [show r - q = (r - p) + (p - q) by ring, cross_add_right, hcross_w_pq, add_zero]
  have hgood_q : ∀ r ∈ S, r ≠ q → r ≠ p → cross w (r - q) ≠ 0 := by
    intro r hr hrq hrp hcross0
    rw [hcross_w_sub, hw_eq] at hcross0
    -- w is parallel to q - p, so cross (q - p) (r - p) = 0
    have h1 : cross (c_rot • (q - p)) (r - p) = 0 := by
      rw [← hrot_eq, hw_eq]; exact hcross0
    rw [cross_smul_left] at h1
    have h2 : cross (q - p) (r - p) = 0 := (mul_eq_zero.mp h1).resolve_left hc_rot_ne
    exact hnocoll p hp q hq r hr hqp.symm hrp.symm hrq.symm h2
  refine ⟨p, hp, Ne.symm hqp, hgood_q, -1 / c_rot, by simp [hc_rot_ne], hp_sub_q, ?_⟩
  by_cases hcard2 : S.card = 2
  · have hS2 : S.filter (fun r => 0 < cross w (r - q)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr hpos
      have herase : ((S.erase q).erase p).card = 0 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hqp, hp⟩),
          Finset.card_erase_of_mem hq, hcard2]
      rw [Finset.card_eq_zero] at herase
      have hr_not : r ∉ (S.erase q).erase p := by rw [herase]; simp
      simp only [Finset.mem_erase, not_and] at hr_not
      by_cases hrq : r = q
      · subst hrq; simp [cross] at hpos
      · by_cases hrp : r = p
        · subst hrp; linarith [hcross_w_pq]
        · exact hr_not hrp hrq hr
    have hlc : leftCount S q w = 0 := by unfold leftCount; rw [hS2, Finset.card_empty]
    have hk0 : (S.card - 1) / 2 = 0 := by rw [hcard2]
    rw [hlc, hk0]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have hcard3 : 3 ≤ S.card := by omega
    have hk1 : 1 ≤ (S.card - 1) / 2 := by omega
    have hq_cross_ne : cross v (q - p) ≠ 0 := by
      rcases hcases with ⟨hgood_p, _⟩ | ⟨p_prev, hp_prev, hp_prev_ne, hgood_p, _⟩
      · exact hgood_p q hq hqp
      · have hne3 : ((S.erase p).erase p_prev).Nonempty := by
          rw [← Finset.card_pos,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp_prev_ne, hp_prev⟩),
            Finset.card_erase_of_mem hp]
          omega
        obtain ⟨r₀, hr₀_mem⟩ := hne3
        obtain ⟨hr₀_prev, hr₀_mem'⟩ := Finset.mem_erase.mp hr₀_mem
        obtain ⟨hr₀_p, hr₀_S⟩ := Finset.mem_erase.mp hr₀_mem'
        have hlt_pi := cwAngle_lt_pi_of_cross_ne_zero v (r₀ - p) hv (hgood_p r₀ hr₀_S hr₀_p hr₀_prev)
        have hle_r₀ := hmin r₀ hr₀_S hr₀_p
        intro h0
        rw [cwAngle_eq_pi_of_cross_eq_zero v (q - p) h0] at hle_r₀
        linarith
    have hθ_lt : cwAngle v (q - p) < Real.pi :=
      cwAngle_lt_pi_of_cross_ne_zero v (q - p) hv hq_cross_ne
    have hlt_cw : ∀ r ∈ S, r ≠ p → r ≠ q → cwAngle v (q - p) < cwAngle v (r - p) := by
      intro r hr hrp hrq
      refine lt_of_le_of_ne (hmin r hr hrp) ?_
      intro heq
      have h0 := cross_eq_zero_of_cwAngle_eq v (q - p) (r - p) hv
        (sub_ne_zero.mpr hqp) (sub_ne_zero.mpr hrp) heq
      exact hnocoll p hp q hq r hr (Ne.symm hqp) (Ne.symm hrp) (Ne.symm hrq) h0
    have hsin_pos : 0 < Real.sin (cwAngle v (q - p)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hq_sign_lt : ∀ r ∈ S, r ≠ p → r ≠ q → cross v (r - p) ≠ 0 →
        (0 < cross w (r - q) ↔ 0 < cross v (r - p)) := by
      intro r hr hrp hrq hcr
      rw [hcross_w_sub, hw_eq]
      have hrot_sign := cross_rotateCW_lt_cwAngle v (r - p) hv (sub_ne_zero.mpr hrp)
        (cwAngle v (q - p)) hθ_pos.le (hlt_cw r hr hrp hrq)
      rcases lt_or_gt_of_ne hcr with hneg | hpos
      · constructor <;> intro h
        · exact absurd (hrot_sign.2 hneg) (not_lt.mpr h.le)
        · linarith
      · exact ⟨fun _ => hpos, fun _ => hrot_sign.1 hpos⟩
    have hq_pos_iff : 0 < -1 / c_rot → 0 < cross v (q - p) := by
      intro hpos
      have hc_neg : c_rot < 0 := by
        by_contra h
        push Not at h
        have : -1 / c_rot ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) h
        linarith
      rcases lt_or_gt_of_ne hq_cross_ne with h | h
      · exact absurd (hc_rot_neg h) (not_lt.mpr hc_neg.le)
      · exact h
    have hq_neg_iff : -1 / c_rot < 0 → cross v (q - p) < 0 := by
      intro hneg
      have hc_pos : 0 < c_rot := by
        by_contra h
        push Not at h
        have : 0 ≤ -1 / c_rot := div_nonneg_of_nonpos (by norm_num) h
        linarith
      rcases lt_or_gt_of_ne hq_cross_ne with h | h
      · exact h
      · exact absurd (hc_rot_pos h) (not_lt.mpr hc_pos.le)
    let Fq := S.filter (fun r => 0 < cross w (r - q))
    let Fp := S.filter (fun r => 0 < cross v (r - p))
    change (0 < -1 / c_rot → Fq.card = (S.card - 1) / 2 - 1) ∧
           (-1 / c_rot < 0 → Fq.card = (S.card - 1) / 2)
    rcases hcases with ⟨hgood_p, hleft_p⟩ | ⟨p_prev, hp_prev, hp_prev_ne, hgood_p, c, hc_ne, hpc, hleft_pos, hleft_neg⟩
    · have hFq : Fq = Fp.erase q := by
        ext r
        simp only [Fq, Fp, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hr, hpos⟩
          have hrq : r ≠ q := by rintro rfl; simp [cross] at hpos
          have hrp : r ≠ p := by rintro rfl; linarith [hcross_w_pq]
          exact ⟨hrq, hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp)).mp hpos⟩
        · rintro ⟨hrq, hr, hpos⟩
          have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
          exact ⟨hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp)).mpr hpos⟩
      rw [hFq]
      constructor
      · intro hpos
        have hqFp : q ∈ Fp := Finset.mem_filter.mpr ⟨hq, hq_pos_iff hpos⟩
        rw [Finset.card_erase_of_mem hqFp]
        exact congr_arg (· - 1) hleft_p
      · intro hneg
        have hqFp : q ∉ Fp := fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr (hq_neg_iff hneg).le)
        rw [Finset.erase_eq_of_notMem hqFp]
        exact hleft_p
    · have hq_ne_prev : q ≠ p_prev := by
        rintro rfl
        have : cross v (q - p) = 0 := by rw [hpc, cross_smul_right, cross_self, mul_zero]
        exact hq_cross_ne this
      have hprev_cross_w : cross w (p_prev - q) = c * Complex.normSq v * Real.sin (cwAngle v (q - p)) := by
        rw [hcross_w_sub, hw_eq]
        exact cross_rotateCW_smul v (p_prev - p) c (cwAngle v (q - p)) hpc
      have hprev_not_Fp : p_prev ∉ Fp := by
        intro h
        have hpos := (Finset.mem_filter.mp h).2
        rw [hpc, cross_smul_right, cross_self, mul_zero] at hpos
        linarith
      have hnsq_pos : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
      rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
      · have hprev_neg_w : cross w (p_prev - q) < 0 := by
          rw [hprev_cross_w]
          nlinarith [mul_pos hnsq_pos hsin_pos]
        have hFq : Fq = Fp.erase q := by
          ext r
          simp only [Fq, Fp, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hr, hpos⟩
            have hrq : r ≠ q := by rintro rfl; simp [cross] at hpos
            have hrp : r ≠ p := by rintro rfl; linarith [hcross_w_pq]
            have hr_prev : r ≠ p_prev := by rintro rfl; linarith
            exact ⟨hrq, hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp hr_prev)).mp hpos⟩
          · rintro ⟨hrq, hr, hpos⟩
            have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
            have hr_prev : r ≠ p_prev := by
              rintro rfl
              rw [hpc, cross_smul_right, cross_self, mul_zero] at hpos
              linarith
            exact ⟨hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp hr_prev)).mpr hpos⟩
        rw [hFq]
        constructor
        · intro hpos
          have hqFp : q ∈ Fp := Finset.mem_filter.mpr ⟨hq, hq_pos_iff hpos⟩
          rw [Finset.card_erase_of_mem hqFp]
          exact congr_arg (· - 1) (hleft_neg hc_neg)
        · intro hneg
          have hqFp : q ∉ Fp := fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr (hq_neg_iff hneg).le)
          rw [Finset.erase_eq_of_notMem hqFp]
          exact hleft_neg hc_neg
      · have hprev_pos_w : 0 < cross w (p_prev - q) := by
          rw [hprev_cross_w]
          nlinarith [mul_pos hnsq_pos hsin_pos]
        have hFq : Fq = insert p_prev (Fp.erase q) := by
          ext r
          simp only [Fq, Fp, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hr, hpos⟩
            by_cases hr_prev : r = p_prev
            · exact Or.inl hr_prev
            · have hrq : r ≠ q := by rintro rfl; simp [cross] at hpos
              have hrp : r ≠ p := by rintro rfl; linarith [hcross_w_pq]
              exact Or.inr ⟨hrq, hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp hr_prev)).mp hpos⟩
          · rintro (rfl | ⟨hrq, hr, hpos⟩)
            · exact ⟨hp_prev, hprev_pos_w⟩
            · have hrp : r ≠ p := by rintro rfl; simp [cross] at hpos
              have hr_prev : r ≠ p_prev := by
                rintro rfl
                exact hprev_not_Fp (Finset.mem_filter.mpr ⟨hp_prev, hpos⟩)
              exact ⟨hr, (hq_sign_lt r hr hrp hrq (hgood_p r hr hrp hr_prev)).mpr hpos⟩
        have hprev_not_erase : p_prev ∉ Fp.erase q := fun h => hprev_not_Fp (Finset.mem_of_mem_erase h)
        rw [hFq, Finset.card_insert_of_notMem hprev_not_erase]
        constructor
        · intro hpos
          have hqFp : q ∈ Fp := Finset.mem_filter.mpr ⟨hq, hq_pos_iff hpos⟩
          have hFp_pos : 0 < Fp.card := Finset.card_pos.mpr ⟨q, hqFp⟩
          rw [Finset.card_erase_of_mem hqFp]
          have hFp_card : Fp.card = (S.card - 1) / 2 - 1 := hleft_pos hc_pos
          omega
        · intro hneg
          have hqFp : q ∉ Fp := fun h => absurd (Finset.mem_filter.mp h).2 (not_lt.mpr (hq_neg_iff hneg).le)
          rw [Finset.erase_eq_of_notMem hqFp]
          have hFp_card : Fp.card = (S.card - 1) / 2 - 1 := hleft_pos hc_pos
          omega

private lemma cwAngle_smul_left (a : ℝ) (ha : a ≠ 0) (v w : Plane) :
    cwAngle (a • v) w = cwAngle v w := by
  by_cases hv : v = 0
  · subst hv; simp
  by_cases hw : w = 0
  · subst hw; simp [cwAngle]
  have hav : a • v ≠ 0 := smul_ne_zero ha hv
  have h1 : cwAngle (a • v) w ≤ cwAngle v w := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c', _, hrot', _⟩ := rotateCW_cwAngle v w hv hw
    have hrot_a : rotateCW (a • v) (cwAngle v w) = (a * c') • w := by
      have : rotateCW (a • v) (cwAngle v w) = a • rotateCW v (cwAngle v w) := by
        simp [rotateCW, Complex.real_smul]; ring
      rw [this, hrot', smul_smul]
    have hcross0 : cross (rotateCW (a • v) (cwAngle v w)) w = 0 := by
      rw [hrot_a, cross_smul_left, cross_self, mul_zero]
    by_cases hca : cross (a • v) w = 0
    · rw [cross_smul_left] at hca
      have hcv : cross v w = 0 := (mul_eq_zero.mp hca).resolve_left ha
      rw [cwAngle_eq_pi_of_cross_eq_zero _ _ hcv, cwAngle_eq_pi_of_cross_eq_zero _ _ (by rw [cross_smul_left, hcv, mul_zero])] at hlt
      exact lt_irrefl _ hlt
    · have hsign := cross_rotateCW_lt_cwAngle (a • v) w hav hw (cwAngle v w)
        (cwAngle_pos v w).le hlt
      rcases lt_or_gt_of_ne hca with hneg | hpos
      · exact absurd hcross0 (hsign.2 hneg).ne
      · exact absurd hcross0 (hsign.1 hpos).ne'
  have h2 : cwAngle v w ≤ cwAngle (a • v) w := by
    by_contra hlt
    push Not at hlt
    obtain ⟨c, _, hrot, _⟩ := rotateCW_cwAngle (a • v) w hav hw
    have hrot_v : rotateCW v (cwAngle (a • v) w) = (a⁻¹ * c) • w := by
      have : rotateCW (a • v) (cwAngle (a • v) w) = a • rotateCW v (cwAngle (a • v) w) := by
        simp [rotateCW, Complex.real_smul]; ring
      rw [hrot] at this
      have := congr_arg (a⁻¹ • ·) this
      rw [smul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      exact this.symm
    have hcross0 : cross (rotateCW v (cwAngle (a • v) w)) w = 0 := by
      rw [hrot_v, cross_smul_left, cross_self, mul_zero]
    by_cases hcv : cross v w = 0
    · have hca : cross (a • v) w = 0 := by rw [cross_smul_left, hcv, mul_zero]
      rw [cwAngle_eq_pi_of_cross_eq_zero _ _ hcv, cwAngle_eq_pi_of_cross_eq_zero _ _ hca] at hlt
      exact lt_irrefl _ hlt
    · have hsign := cross_rotateCW_lt_cwAngle v w hv hw (cwAngle (a • v) w)
        (cwAngle_pos (a • v) w).le hlt
      rcases lt_or_gt_of_ne hcv with hneg | hpos
      · exact absurd hcross0 (hsign.2 hneg).ne
      · exact absurd hcross0 (hsign.1 hpos).ne'
  exact le_antisymm h1 h2

private lemma rotateCW_add_nat_two_pi (v : Plane) (x : ℝ) (m : ℕ) :
    rotateCW v (x + 2 * Real.pi * m) = rotateCW v x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show x + 2 * Real.pi * ↑(m + 1) = (x + 2 * Real.pi * m) + 2 * Real.pi by push_cast; ring,
      ← rotateCW_add, rotateCW_two_pi, ih]

private lemma exists_pos_smul_rotateCW (v0 u : Plane) (hv0 : v0 ≠ 0) (hu : u ≠ 0) :
    ∃ α : ℝ, ∃ c : ℝ, 0 < c ∧ rotateCW v0 α = c • u := by
  let α := 2 * Real.pi - Complex.arg (u / v0)
  have hdiv := div_rotateCW v0 u α
  have hsum : Complex.arg (u / v0) + α = 2 * Real.pi := by dsimp [α]; ring
  rw [hsum] at hdiv
  have hexp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  rw [hexp, mul_one] at hdiv
  have hrot_ne : rotateCW v0 α ≠ 0 := rotateCW_ne_zero v0 α hv0
  have hnorm_pos : 0 < ‖u / v0‖ := norm_pos_iff.mpr (div_ne_zero hu hv0)
  refine ⟨α, 1 / ‖u / v0‖, one_div_pos.mpr hnorm_pos, ?_⟩
  have hmul : rotateCW v0 α * (‖u / v0‖ : ℂ) = u := by
    have := congr_arg (rotateCW v0 α * ·) hdiv
    rw [mul_div_cancel₀ _ hrot_ne] at this
    exact this.symm
  rw [Complex.real_smul]
  conv_rhs => arg 2; rw [← hmul]
  push_cast
  have : (‖u / v0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  field_simp

private lemma balance_uniqueness_lt (S : Finset Plane)
    (T uT : Plane) (hT : T ∈ S) (hinit : initial S T uT)
    (hbal : leftCount S T uT = (S.card - 1) / 2)
    (p v' : Plane) (hp : p ∈ S) (hpT : p ≠ T) (cT : ℝ) (hcT : 0 < cT) (hv' : v' = cT • uT)
    (hk1 : 1 ≤ (S.card - 1) / 2) :
    leftCount S p v' ≠ (S.card - 1) / 2 := by
  have hd : cross uT (p - T) ≠ 0 := hinit.2.2 p hp hpT
  have hcross_eq : ∀ r, cross v' (r - p) = cT * (cross uT (r - T) - cross uT (p - T)) := by
    intro r
    rw [hv', cross_smul_left, show r - p = (r - T) - (p - T) by ring, cross_sub_right]
  let FT := S.filter (fun r => 0 < cross uT (r - T))
  let Fp := S.filter (fun r => 0 < cross v' (r - p))
  change Fp.card ≠ (S.card - 1) / 2
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hsub : insert T FT ⊆ Fp := by
      intro r hr
      simp only [Finset.mem_insert, FT, Fp, Finset.mem_filter] at hr ⊢
      rcases hr with rfl | ⟨hrS, hpos⟩
      · refine ⟨hT, ?_⟩
        rw [hcross_eq, sub_self, show cross uT 0 = 0 by simp [cross], zero_sub]
        exact mul_pos hcT (neg_pos.mpr hd_neg)
      · refine ⟨hrS, ?_⟩
        rw [hcross_eq]
        exact mul_pos hcT (sub_pos.mpr (lt_trans hd_neg hpos))
    have hT_not : T ∉ FT := by
      intro h
      have hpos := (Finset.mem_filter.mp h).2
      rw [sub_self, show cross uT 0 = 0 by simp [cross]] at hpos
      linarith
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hT_not] at hcard_le
    change FT.card = (S.card - 1) / 2 at hbal
    omega
  · have hsub : Fp ⊆ FT.erase p := by
      intro r hr
      simp only [Fp, FT, Finset.mem_filter, Finset.mem_erase] at hr ⊢
      rcases hr with ⟨hrS, hpos⟩
      rw [hcross_eq] at hpos
      have hgt : cross uT (p - T) < cross uT (r - T) :=
        sub_pos.mp ((mul_pos_iff_of_pos_left hcT).mp hpos)
      have hrp : r ≠ p := by rintro rfl; linarith
      exact ⟨hrp, hrS, lt_trans hd_pos hgt⟩
    have hp_FT : p ∈ FT := Finset.mem_filter.mpr ⟨hp, hd_pos⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp_FT] at hcard_le
    change FT.card = (S.card - 1) / 2 at hbal
    omega

private lemma balance_uniqueness_eq (S : Finset Plane)
    (T uT : Plane) (hT : T ∈ S) (hinit : initial S T uT)
    (hbal : leftCount S T uT = (S.card - 1) / 2)
    (p r0 v' : Plane) (hp : p ∈ S) (hr0 : r0 ∈ S) (hpT : p ≠ T) (hr0p : r0 ≠ p)
    (cT : ℝ) (hcT : 0 < cT) (hv' : v' = cT • uT)
    (hcol : cross v' (r0 - p) = 0)
    (hk1 : 1 ≤ (S.card - 1) / 2)
    (hleft_lo : (S.card - 1) / 2 - 1 ≤ leftCount S p v')
    (hleft_hi : leftCount S p v' ≤ (S.card - 1) / 2) : False := by
  have hd : cross uT (p - T) ≠ 0 := hinit.2.2 p hp hpT
  have hcross_eq : ∀ r, cross v' (r - p) = cT * (cross uT (r - T) - cross uT (p - T)) := by
    intro r
    rw [hv', cross_smul_left, show r - p = (r - T) - (p - T) by ring, cross_sub_right]
  let FT := S.filter (fun r => 0 < cross uT (r - T))
  let Fp := S.filter (fun r => 0 < cross v' (r - p))
  change (S.card - 1) / 2 - 1 ≤ Fp.card at hleft_lo
  change Fp.card ≤ (S.card - 1) / 2 at hleft_hi
  change FT.card = (S.card - 1) / 2 at hbal
  rcases lt_or_gt_of_ne hd with hd_neg | hd_pos
  · have hsub : insert T FT ⊆ Fp := by
      intro r hr
      simp only [Finset.mem_insert, FT, Fp, Finset.mem_filter] at hr ⊢
      rcases hr with rfl | ⟨hrS, hpos⟩
      · refine ⟨hT, ?_⟩
        rw [hcross_eq, sub_self, show cross uT 0 = 0 by simp [cross], zero_sub]
        exact mul_pos hcT (neg_pos.mpr hd_neg)
      · refine ⟨hrS, ?_⟩
        rw [hcross_eq]
        exact mul_pos hcT (sub_pos.mpr (lt_trans hd_neg hpos))
    have hT_not : T ∉ FT := by
      intro h
      have hpos := (Finset.mem_filter.mp h).2
      rw [sub_self, show cross uT 0 = 0 by simp [cross]] at hpos
      linarith
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hT_not] at hcard_le
    omega
  · have hr0_uT : cross uT (r0 - T) = cross uT (p - T) := by
      rw [hcross_eq] at hcol
      have := (mul_eq_zero.mp hcol).resolve_left hcT.ne'
      linarith
    have hsub : Fp ⊆ (FT.erase p).erase r0 := by
      intro r hr
      simp only [Fp, FT, Finset.mem_filter, Finset.mem_erase] at hr ⊢
      rcases hr with ⟨hrS, hpos⟩
      rw [hcross_eq] at hpos
      have hgt : cross uT (p - T) < cross uT (r - T) :=
        sub_pos.mp ((mul_pos_iff_of_pos_left hcT).mp hpos)
      have hrp : r ≠ p := by rintro rfl; linarith
      have hrr0 : r ≠ r0 := by rintro rfl; linarith
      exact ⟨hrr0, hrp, hrS, lt_trans hd_pos hgt⟩
    have hp_FT : p ∈ FT := Finset.mem_filter.mpr ⟨hp, hd_pos⟩
    have hr0_FT : r0 ∈ FT.erase p := Finset.mem_erase.mpr ⟨hr0p, Finset.mem_filter.mpr ⟨hr0, by linarith⟩⟩
    have hFT_pos : 0 < (FT.erase p).card := Finset.card_pos.mpr ⟨r0, hr0_FT⟩
    have hFT_pos2 : 0 < FT.card := Finset.card_pos.mpr ⟨p, hp_FT⟩
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hr0_FT, Finset.card_erase_of_mem hp_FT] at hcard_le
    rw [Finset.card_erase_of_mem hp_FT] at hFT_pos
    omega

public theorem imo_2011_p2 : statement := by
  intro S hcard hnocoll
  have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p0, hp0⟩ := hneS
  obtain ⟨v0, hinit0, hbal0⟩ := exists_balanced_dir S hnocoll p0 hp0
  let seq : ℕ → Plane × Plane := fun n => (step S)^[n] (p0, v0)
  let pseq : ℕ → Plane := fun n => (seq n).1
  let vseq : ℕ → Plane := fun n => (seq n).2
  have hinv_all : ∀ n : ℕ, validStepState S ((S.card - 1) / 2) (pseq n) (vseq n) := by
    intro n
    induction n with
    | zero =>
      exact ⟨hp0, hinit0.2.1, Or.inl ⟨hinit0.2.2, hbal0⟩⟩
    | succ n ih =>
      have hnext := step_spec S hcard (pseq n) (vseq n) ih.1
      have hp1 : pseq (n + 1) = (step S (pseq n, vseq n)).1 := by
        simp [pseq, vseq, seq, Function.iterate_succ_apply', Prod.mk.eta]
      have hv1 : vseq (n + 1) = (step S (pseq n, vseq n)).2 := by
        simp [pseq, vseq, seq, Function.iterate_succ_apply', Prod.mk.eta]
      rw [← hp1, ← hv1] at hnext
      exact validStepState_next S hcard hnocoll (pseq n) (vseq n) (pseq (n + 1)) (vseq (n + 1)) ih hnext
  have hp_mem : ∀ n : ℕ, pseq n ∈ S := fun n => (hinv_all n).1
  have hv_ne : ∀ n : ℕ, vseq n ≠ 0 := fun n => (hinv_all n).2.1
  have hnext_all : ∀ n : ℕ, nextState S (pseq n) (vseq n) (pseq (n + 1)) (vseq (n + 1)) := by
    intro n
    have hp1 : pseq (n + 1) = (step S (pseq n, vseq n)).1 := by
      simp [pseq, vseq, seq, Function.iterate_succ_apply', Prod.mk.eta]
    have hv1 : vseq (n + 1) = (step S (pseq n, vseq n)).2 := by
      simp [pseq, vseq, seq, Function.iterate_succ_apply', Prod.mk.eta]
    rw [hp1, hv1]
    exact step_spec S hcard (pseq n) (vseq n) (hp_mem n)
  refine ⟨p0, v0, hinit0, pseq, vseq, rfl, rfl, hp_mem, hv_ne, hnext_all, ?_⟩
  intro T hT N
  by_cases hcard2 : S.card = 2
  · by_cases hN : pseq N = T
    · exact ⟨N, le_rfl, hN⟩
    · refine ⟨N + 1, by omega, ?_⟩
      have hnext := hnext_all N
      have h1 : pseq (N + 1) ∈ S.erase (pseq N) := Finset.mem_erase.mpr ⟨hnext.2.1, hnext.1⟩
      have h2 : T ∈ S.erase (pseq N) := Finset.mem_erase.mpr ⟨Ne.symm hN, hT⟩
      have hcard_e : (S.erase (pseq N)).card = 1 := by
        rw [Finset.card_erase_of_mem (hp_mem N), hcard2]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard_e
      rw [hx, Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
  · have hcard3 : 3 ≤ S.card := by omega
    have hk1 : 1 ≤ (S.card - 1) / 2 := by omega
    let Φ : ℕ → ℝ := Nat.rec 0 (fun n acc => acc + cwAngle (vseq n) (pseq (n + 1) - pseq n))
    have hΦ0 : Φ 0 = 0 := rfl
    have hΦ_succ : ∀ n, Φ (n + 1) = Φ n + cwAngle (vseq n) (pseq (n + 1) - pseq n) := fun _ => rfl
    have hv_rot : ∀ n, vseq n = rotateCW v0 (Φ n) := by
      intro n
      induction n with
      | zero => simp [Φ, rotateCW_zero, vseq, seq]
      | succ n ih =>
        rw [hΦ_succ, ← rotateCW_add, ← ih]
        exact (hnext_all n).2.2.1
    let AllAngles : Finset ℝ :=
      ((S ×ˢ S) ×ˢ (S ×ˢ S)).image (fun x => cwAngle (x.1.1 - x.1.2) (x.2.1 - x.2.2))
    have hAA_ne : AllAngles.Nonempty := by
      refine ⟨cwAngle (p0 - p0) (p0 - p0), Finset.mem_image.mpr ?_⟩
      exact ⟨((p0, p0), (p0, p0)), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp0, hp0⟩,
        Finset.mem_product.mpr ⟨hp0, hp0⟩⟩, rfl⟩
    let θ_min := AllAngles.min' hAA_ne
    have hθ_min_pos : 0 < θ_min := by
      have hmem := Finset.min'_mem AllAngles hAA_ne
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨x, _, hx⟩
      dsimp [θ_min]
      rw [← hx]
      exact cwAngle_pos _ _
    have hstep_ge : ∀ n : ℕ, θ_min ≤ cwAngle (vseq (n + 1)) (pseq (n + 2) - pseq (n + 1)) := by
      intro n
      have hnext_n := hnext_all n
      obtain ⟨c_rot, hc_rot_ne, hrot_eq, _⟩ :=
        rotateCW_cwAngle (vseq n) (pseq (n + 1) - pseq n) (hv_ne n) (sub_ne_zero.mpr hnext_n.2.1)
      rw [← hnext_n.2.2.1] at hrot_eq
      rw [hrot_eq, cwAngle_smul_left _ hc_rot_ne]
      apply Finset.min'_le
      rw [Finset.mem_image]
      exact ⟨((pseq (n + 1), pseq n), (pseq (n + 2), pseq (n + 1))),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hp_mem (n + 1), hp_mem n⟩,
          Finset.mem_product.mpr ⟨hp_mem (n + 2), hp_mem (n + 1)⟩⟩, rfl⟩
    have hΦ_bound : ∀ m : ℕ, Φ 1 + (m : ℝ) * θ_min ≤ Φ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [hΦ_succ (m + 1)]
        have h1 := hstep_ge m
        push_cast
        linarith
    obtain ⟨uT, hinitT, hbalT⟩ := exists_balanced_dir S hnocoll T hT
    obtain ⟨α, cT, hcT, hrot_α⟩ := exists_pos_smul_rotateCW v0 uT (hv_ne 0) hinitT.2.1
    obtain ⟨m, hm⟩ := exists_nat_gt ((Φ N - α) / (2 * Real.pi))
    have hΦN_lt : Φ N < α + 2 * Real.pi * (m : ℝ) := by
      have h2pi : 0 < 2 * Real.pi := by positivity
      calc Φ N = α + 2 * Real.pi * ((Φ N - α) / (2 * Real.pi)) := by field_simp; ring
        _ < α + 2 * Real.pi * (m : ℝ) := by nlinarith
    let target := α + 2 * Real.pi * (m : ℝ)
    have hex_ge : ∃ j : ℕ, N ≤ j ∧ target ≤ Φ (j + 1) := by
      obtain ⟨M, hM⟩ := exists_nat_gt ((target - Φ 1) / θ_min)
      have hle : target ≤ Φ (max N M + 1) := by
        have hM_le : (M : ℝ) ≤ (max N M : ℝ) := by exact_mod_cast le_max_right N M
        have h1 : target < Φ 1 + (max N M : ℝ) * θ_min := by
          have h2 : target < Φ 1 + (M : ℝ) * θ_min := by
            calc target = Φ 1 + ((target - Φ 1) / θ_min) * θ_min := by field_simp; ring
              _ < Φ 1 + (M : ℝ) * θ_min := by nlinarith
          nlinarith
        have hΦb := hΦ_bound (max N M)
        rw [Nat.cast_max] at hΦb
        linarith
      exact ⟨max N M, le_max_left N M, hle⟩
    classical
    let n := Nat.find hex_ge
    have hn_spec := Nat.find_spec hex_ge
    have hn_N : N ≤ n := hn_spec.1
    have hn_hi : target ≤ Φ (n + 1) := hn_spec.2
    have hn_lo : Φ n < target := by
      rcases eq_or_lt_of_le hn_N with hNn | hNn
      · rw [← hNn]; exact hΦN_lt
      · have hlt : n - 1 < n := by omega
        have hnot := Nat.find_min hex_ge hlt
        push Not at hnot
        have hN_le : N ≤ n - 1 := by omega
        have h1 := hnot hN_le
        rwa [show n - 1 + 1 = n by omega] at h1
    by_cases hp_n : pseq n = T
    · exact ⟨n, hn_N, hp_n⟩
    by_cases hp_n1 : pseq (n + 1) = T
    · exact ⟨n + 1, by omega, hp_n1⟩
    exfalso
    let δ := target - Φ n
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    have hδ_le : δ ≤ cwAngle (vseq n) (pseq (n + 1) - pseq n) := by
      dsimp [δ]; linarith [hΦ_succ n]
    let v' := rotateCW (vseq n) δ
    have hv'_eq : v' = cT • uT := by
      dsimp [v', δ]
      rw [hv_rot n, rotateCW_add, show Φ n + (target - Φ n) = target by ring]
      dsimp [target]
      rw [rotateCW_add_nat_two_pi, hrot_α, Complex.real_smul]
    rcases eq_or_lt_of_le hδ_le with hδ_eq | hδ_lt
    · have hv'_vseq : v' = vseq (n + 1) := by
        dsimp [v']
        rw [hδ_eq]
        exact (hnext_all n).2.2.1.symm
      have hinv_n1 := hinv_all (n + 1)
      have hleft_bounds : (S.card - 1) / 2 - 1 ≤ leftCount S (pseq (n + 1)) v' ∧
          leftCount S (pseq (n + 1)) v' ≤ (S.card - 1) / 2 := by
        rw [hv'_vseq]
        rcases hinv_n1.2.2 with ⟨_, hbal⟩ | ⟨_, _, _, _, c, hc_ne, _, hpos, hneg⟩
        · rw [hbal]; omega
        · rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
          · rw [hneg hc_neg]; omega
          · rw [hpos hc_pos]; omega
      have hnext_n := hnext_all n
      obtain ⟨c_rot, hc_rot_ne, hrot_eq, _⟩ :=
        rotateCW_cwAngle (vseq n) (pseq (n + 1) - pseq n) (hv_ne n) (sub_ne_zero.mpr hnext_n.2.1)
      rw [← hnext_n.2.2.1, ← hv'_vseq] at hrot_eq
      have hcol : cross v' (pseq n - pseq (n + 1)) = 0 := by
        have h1 : pseq n - pseq (n + 1) = (-1 / c_rot) • v' := by
          have : pseq (n + 1) - pseq n = (1 / c_rot) • v' := by
            rw [hrot_eq, smul_smul, one_div_mul_cancel hc_rot_ne, one_smul]
          rw [← neg_sub (pseq (n + 1)) (pseq n), this, ← neg_smul]
          congr 1; ring
        rw [h1, cross_smul_right, cross_self, mul_zero]
      exact balance_uniqueness_eq S T uT hT hinitT hbalT (pseq (n + 1)) (pseq n) v'
        (hp_mem (n + 1)) (hp_mem n) hp_n1 (Ne.symm hnext_n.2.1) cT hcT hv'_eq hcol hk1
        hleft_bounds.1 hleft_bounds.2
    · have hleft_k : leftCount S (pseq n) v' = (S.card - 1) / 2 := by
        have hinv_n := hinv_all n
        rcases hinv_n.2.2 with ⟨hgood_n, hbal_n⟩ | ⟨p_prev, hp_prev, hp_prev_ne, hgood_n, c, hc_ne, hpc, hpos_n, hneg_n⟩
        · unfold leftCount
          have heq : S.filter (fun r => 0 < cross v' (r - pseq n)) =
              S.filter (fun r => 0 < cross (vseq n) (r - pseq n)) := by
            ext r
            simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hr, hpos⟩ <;> refine ⟨hr, ?_⟩
            · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
              have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
              have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
              rcases lt_or_gt_of_ne (hgood_n r hr hrp) with hc_neg | hc_pos
              · exact absurd (hs.2 hc_neg) (not_lt.mpr hpos.le)
              · exact hc_pos
            · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
              have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
              have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
              exact hs.1 hpos
          rw [heq]
          exact hbal_n
        · have hδ_lt_pi : δ < Real.pi := lt_of_lt_of_le hδ_lt (cwAngle_le_pi _ _)
          have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
          have hnsq_pos : 0 < Complex.normSq (vseq n) := Complex.normSq_pos.mpr (hv_ne n)
          have hprev_cross : cross v' (p_prev - pseq n) = c * Complex.normSq (vseq n) * Real.sin δ :=
            cross_rotateCW_smul (vseq n) (p_prev - pseq n) c δ hpc
          let F' := S.filter (fun r => 0 < cross v' (r - pseq n))
          let Fn := S.filter (fun r => 0 < cross (vseq n) (r - pseq n))
          have hprev_not_Fn : p_prev ∉ Fn := by
            intro h
            have hpos := (Finset.mem_filter.mp h).2
            rw [hpc, cross_smul_right, cross_self, mul_zero] at hpos
            linarith
          change F'.card = (S.card - 1) / 2
          rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
          · have hprev_neg : cross v' (p_prev - pseq n) < 0 := by
              rw [hprev_cross]; nlinarith [mul_pos hnsq_pos hsin_pos]
            have heq : F' = Fn := by
              ext r
              simp only [F', Fn, Finset.mem_filter]
              constructor <;> rintro ⟨hr, hpos⟩ <;> refine ⟨hr, ?_⟩
              · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
                have hr_prev : r ≠ p_prev := by rintro rfl; linarith
                have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                  lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
                have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                  (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
                rcases lt_or_gt_of_ne (hgood_n r hr hrp hr_prev) with hneg | hpos'
                · exact absurd (hs.2 hneg) (not_lt.mpr hpos.le)
                · exact hpos'
              · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
                have hr_prev : r ≠ p_prev := by
                  rintro rfl
                  exact hprev_not_Fn (Finset.mem_filter.mpr ⟨hp_prev, hpos⟩)
                have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                  lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
                have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                  (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
                exact hs.1 hpos
            rw [heq]
            exact hneg_n hc_neg
          · have hprev_pos : 0 < cross v' (p_prev - pseq n) := by
              rw [hprev_cross]; nlinarith [mul_pos hnsq_pos hsin_pos]
            have heq : F' = insert p_prev Fn := by
              ext r
              simp only [F', Fn, Finset.mem_insert, Finset.mem_filter]
              constructor
              · rintro ⟨hr, hpos⟩
                by_cases hr_prev : r = p_prev
                · exact Or.inl hr_prev
                · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
                  have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                    lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
                  have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                    (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
                  refine Or.inr ⟨hr, ?_⟩
                  rcases lt_or_gt_of_ne (hgood_n r hr hrp hr_prev) with hneg | hpos'
                  · exact absurd (hs.2 hneg) (not_lt.mpr hpos.le)
                  · exact hpos'
              · rintro (rfl | ⟨hr, hpos⟩)
                · exact ⟨hp_prev, hprev_pos⟩
                · have hrp : r ≠ pseq n := by rintro rfl; simp [cross] at hpos
                  have hlt_cw : δ < cwAngle (vseq n) (r - pseq n) :=
                    lt_of_lt_of_le hδ_lt ((hnext_all n).2.2.2 r hr hrp)
                  have hs := cross_rotateCW_lt_cwAngle (vseq n) (r - pseq n) (hv_ne n)
                    (sub_ne_zero.mpr hrp) δ hδ_pos.le hlt_cw
                  exact ⟨hr, hs.1 hpos⟩
            rw [heq, Finset.card_insert_of_notMem hprev_not_Fn]
            have hFn_card : Fn.card = (S.card - 1) / 2 - 1 := hpos_n hc_pos
            omega
      exact balance_uniqueness_lt S T uT hT hinitT hbalT (pseq n) v'
        (hp_mem n) hp_n cT hcT hv'_eq hk1 hleft_k

end Imo2011P2
