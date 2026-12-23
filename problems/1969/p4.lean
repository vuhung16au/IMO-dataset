/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1969/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1969P4` -> `Imo1969P4`; `public theorem main`
-> `public theorem imo_1969_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

namespace Imo1969P4

/-- The Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point with Cartesian coordinates `(x, y)`. -/
@[expose] public noncomputable def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- The signed area determinant of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The distance from a point `X` to the line through `P` and `Q`
(assumed distinct). -/
@[expose] public noncomputable def distToLine (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / ‖Q - P‖

/-- `X` and `Y` lie strictly on the same side of the line through `P` and `Q`. -/
@[expose] public def sameSide (P Q X Y : Plane) : Prop :=
  0 < cross (Q - P) (X - P) * cross (Q - P) (Y - P)

/-- `X` lies strictly inside the triangle with vertices `A`, `B`, `C`: it is on
the same side of each side line as the opposite vertex. -/
@[expose] public def insideTriangle (A B C X : Plane) : Prop :=
  sameSide A B X C ∧ sameSide B C X A ∧ sameSide C A X B

/-- The circle with centre `I` and radius `r` is inscribed in triangle `ABC`:
it has positive radius, its centre lies strictly inside the triangle, and its
distance to each of the three side lines equals `r`. -/
@[expose] public noncomputable def inscribedCircle
    (A B C I : Plane) (r : ℝ) : Prop :=
  0 < r ∧ insideTriangle A B C I ∧
    distToLine A B I = r ∧ distToLine B C I = r ∧ distToLine C A I = r

/-- The circle with centre `I` and radius `r` lies inside the unit circle
centred at the origin and is internally tangent to it, and it is tangent to
the line `AB`, which is the `x`-axis, from above. -/
@[expose] public noncomputable def tangentToABAndUnit
    (I : Plane) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ I 1 = r ∧ dist I 0 = 1 - r

/-- `γ₂` is the circle inside the unit semicircle, tangent to the `x`-axis,
to the unit circle, and to the vertical line `x = u` from the left. -/
@[expose] public noncomputable def leftInnerCircle
    (u : ℝ) (I : Plane) (r : ℝ) : Prop :=
  tangentToABAndUnit I r ∧ I 0 + r = u

/-- `γ₃` is the circle inside the unit semicircle, tangent to the `x`-axis,
to the unit circle, and to the vertical line `x = u` from the right. -/
@[expose] public noncomputable def rightInnerCircle
    (u : ℝ) (I : Plane) (r : ℝ) : Prop :=
  tangentToABAndUnit I r ∧ I 0 - r = u

/-- The line `a x + b y + c = 0` is tangent to the circle with centre `I` and
radius `r`. -/
@[expose] public def lineTangent
    (a b c : ℝ) (I : Plane) (r : ℝ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧
    (a * I 0 + b * I 1 + c) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2)

/-- Complete statement of IMO 1969 Problem 4.

After scaling and rotation, `AB` is the diameter of the unit semicircle
`x^2 + y^2 = 1`, `y ≥ 0`, with `A = (-1, 0)` and `B = (1, 0)`; `C = (u, v)` is
a point of the open semicircle (`u^2 + v^2 = 1`, `v > 0`) and `D = (u, 0)`.
For every choice of the three circles described in the problem — the incircle
`γ₁` of `△ABC`, and the two circles `γ₂`, `γ₃` inside the semicircle tangent to
`AB`, `CD`, and `γ`, one on each side of `CD` — there exists a line tangent to
all three circles which is not the line `AB` (`y = 0`).

The line `AB` is `y = 0`; a line `a x + b y + c = 0` with `(a,b) ≠ (0,0)` is
different from `AB` exactly when `a ≠ 0` or `c ≠ 0`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (u v : ℝ), u ^ 2 + v ^ 2 = 1 → 0 < v →
    ∀ (I₁ : Plane) (r₁ : ℝ) (I₂ : Plane) (r₂ : ℝ) (I₃ : Plane) (r₃ : ℝ),
      inscribedCircle (point (-1) 0) (point 1 0) (point u v) I₁ r₁ →
      leftInnerCircle u I₂ r₂ →
      rightInnerCircle u I₃ r₃ →
        ∃ a b c : ℝ,
          (a ≠ 0 ∨ b ≠ 0) ∧ (a ≠ 0 ∨ c ≠ 0) ∧
            lineTangent a b c I₁ r₁ ∧
            lineTangent a b c I₂ r₂ ∧
            lineTangent a b c I₃ r₃

private lemma norm_sq_coords (X : Plane) : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] private lemma point_x (x y : ℝ) : point x y 0 = x := rfl
@[simp] private lemma point_y (x y : ℝ) : point x y 1 = y := rfl

private lemma cross_coords (P Q X : Plane) :
    cross (Q - P) (X - P) =
      (Q 0 - P 0) * (X 1 - P 1) - (Q 1 - P 1) * (X 0 - P 0) := by
  simp [cross, PiLp.sub_apply]

private lemma signed_distance {P Q X Y : Plane} {r : ℝ}
    (hside : sameSide P Q X Y) (hY : 0 < cross (Q - P) (Y - P))
    (hd : distToLine P Q X = r) (hn : 0 < ‖Q - P‖) :
    cross (Q - P) (X - P) = r * ‖Q - P‖ := by
  unfold sameSide at hside
  have hX : 0 < cross (Q - P) (X - P) := by
    rcases mul_pos_iff.mp hside with h | h
    · exact h.1
    · exact (not_lt_of_gt hY h.2).elim
  unfold distToLine at hd
  rw [abs_of_pos hX] at hd
  exact (div_eq_iff hn.ne').mp hd

private lemma unit_circle_equation {I : Plane} {r : ℝ}
    (h : tangentToABAndUnit I r) : I 0 ^ 2 = 1 - 2 * r := by
  obtain ⟨_, _, hy, hd⟩ := h
  rw [dist_zero_right] at hd
  have hs := norm_sq_coords I
  rw [hd, hy] at hs
  nlinarith only [hs]

set_option maxHeartbeats 1500000 in
public theorem imo_1969_p4 : statement := by
  intro u v hc hv I₁ r₁ I₂ r₂ I₃ r₃ hI hL hR
  have hu₁ : -1 < u := by nlinarith only [hc, sq_pos_of_pos hv]
  have hu₂ : u < 1 := by nlinarith only [hc, sq_pos_of_pos hv]
  have hv₁ : v ≤ 1 := by nlinarith only [hc, sq_nonneg u]
  let p := Real.sqrt (2 * (1 - u))
  let q := Real.sqrt (2 * (1 + u))
  have hp : 0 < p := Real.sqrt_pos.2 (by linarith only [hu₂])
  have hq : 0 < q := Real.sqrt_pos.2 (by linarith only [hu₁])
  have hp2 : p ^ 2 = 2 * (1 - u) := Real.sq_sqrt (by linarith only [hu₂])
  have hq2 : q ^ 2 = 2 * (1 + u) := Real.sq_sqrt (by linarith only [hu₁])
  have hpq : p * q = 2 * v := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    calc
      (p * q) ^ 2 = p ^ 2 * q ^ 2 := by ring
      _ = (2 * v) ^ 2 := by rw [hp2, hq2]; nlinarith only [hc]
  let w := (p + q) / 2
  let t := (q - p) / 2
  have hw : 0 < w := by dsimp [w]; positivity
  have hw2 : w ^ 2 = 1 + v := by
    dsimp [w]
    nlinarith only [hp2, hq2, hpq]
  have hw₁ : 1 < w := by
    apply (sq_lt_sq₀ (by norm_num) hw.le).mp
    nlinarith only [hw2, hv]
  have ht2 : t ^ 2 = 1 - v := by
    dsimp [t]
    nlinarith only [hp2, hq2, hpq]
  have hwt : w * t = u := by
    dsimp [w, t]
    nlinarith only [hp2, hq2]
  have hpw : p = w - t := by dsimp [w, t]; ring
  have hqw : q = w + t := by dsimp [w, t]; ring
  -- Recover the coordinates of the incircle from the three signed distances.
  obtain ⟨hr₁, ⟨hAB, hBC, hCA⟩, hdAB, hdBC, hdCA⟩ := hI
  have hnAB : ‖point 1 0 - point (-1) 0‖ = 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_sq_coords]
    norm_num [PiLp.sub_apply]
  have hnBC : ‖point u v - point 1 0‖ = p := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [norm_sq_coords, hp2]
    simp only [PiLp.sub_apply, point_x, point_y, sub_zero]
    nlinarith only [hc]
  have hnCA : ‖point (-1) 0 - point u v‖ = q := by
    apply (sq_eq_sq₀ (norm_nonneg _) hq.le).mp
    rw [norm_sq_coords, hq2]
    simp only [PiLp.sub_apply, point_x, point_y]
    nlinarith only [hc]
  have hAB' := signed_distance hAB
    (show 0 < cross (point 1 0 - point (-1) 0) (point u v - point (-1) 0) by
      rw [cross_coords]; simp only [point_x, point_y]; nlinarith only [hv])
    hdAB (by rw [hnAB]; norm_num)
  have hBC' := signed_distance hBC
    (show 0 < cross (point u v - point 1 0) (point (-1) 0 - point 1 0) by
      rw [cross_coords]; simp only [point_x, point_y]; nlinarith only [hv])
    hdBC (by rw [hnBC]; exact hp)
  have hCA' := signed_distance hCA
    (show 0 < cross (point (-1) 0 - point u v) (point 1 0 - point u v) by
      rw [cross_coords]; simp only [point_x, point_y]; nlinarith only [hv])
    hdCA (by rw [hnCA]; exact hq)
  rw [cross_coords, hnAB] at hAB'
  simp only [point_x, point_y] at hAB'
  have hy₁ : I₁ 1 = r₁ := by linarith only [hAB']
  rw [cross_coords, hnBC, hy₁] at hBC'
  rw [cross_coords, hnCA, hy₁] at hCA'
  simp only [point_x, point_y] at hBC' hCA'
  have hrv : (w + 1) * r₁ = v := by
    rw [hpw] at hBC'
    rw [hqw] at hCA'
    nlinarith only [hBC', hCA']
  have hwr : (w + 1) * (w - 1) = v := by nlinarith only [hw2]
  have hr₁' : r₁ = w - 1 :=
    mul_left_cancel₀ (show w + 1 ≠ 0 by positivity) (hrv.trans hwr.symm)
  have hx₁ : I₁ 0 = t := by
    have ht : v * I₁ 0 = (t + u) * r₁ := by
      rw [hpw] at hBC'
      rw [hqw] at hCA'
      nlinarith only [hBC', hCA']
    rw [← hwt] at ht
    have htr : (t + w * t) * r₁ = v * t := by
      linear_combination t * hrv
    exact mul_left_cancel₀ hv.ne' (ht.trans htr)
  -- Recover both other centres from their unit-circle tangencies.
  obtain ⟨hL, hleft⟩ := hL
  obtain ⟨hR, hright⟩ := hR
  have hLsq := unit_circle_equation hL
  have hRsq := unit_circle_equation hR
  have hLx : I₂ 0 < 1 := by nlinarith only [hLsq, hL.1]
  have hRx : -1 < I₃ 0 := by nlinarith only [hRsq, hR.1]
  have hx₂ : I₂ 0 = 1 - p := by
    have heq : (1 - I₂ 0) ^ 2 = p ^ 2 := by
      nlinarith only [hLsq, hleft, hp2]
    have := (sq_eq_sq₀ (by linarith only [hLx]) hp.le).mp heq
    linarith
  have hx₃ : I₃ 0 = q - 1 := by
    have heq : (1 + I₃ 0) ^ 2 = q ^ 2 := by
      nlinarith only [hRsq, hright, hq2]
    have := (sq_eq_sq₀ (by linarith only [hRx]) hq.le).mp heq
    linarith
  have hr₂ : r₂ = p - 1 + u := by linarith only [hleft, hx₂]
  have hr₃ : r₃ = q - 1 - u := by linarith only [hright, hx₃]
  have hy₂ : I₂ 1 = r₂ := hL.2.2.1
  have hy₃ : I₃ 1 = r₃ := hR.2.2.1
  -- The primary solution's second tangent, with t = u / w.
  have hnormal : (2 * t) ^ 2 + v ^ 2 = (2 - v) ^ 2 := by
    nlinarith only [ht2]
  have hline₁ : 2 * t * I₁ 0 + v * I₁ 1 - 2 * (w - v) = -(2 - v) * r₁ := by
    rw [hx₁, hy₁, hr₁']
    nlinarith only [ht2]
  have hline₂ : 2 * t * I₂ 0 + v * I₂ 1 - 2 * (w - v) = -(2 - v) * r₂ := by
    rw [hx₂, hy₂, hr₂, hpw]
    nlinarith only [ht2, hwt]
  have hline₃ : 2 * t * I₃ 0 + v * I₃ 1 - 2 * (w - v) = -(2 - v) * r₃ := by
    rw [hx₃, hy₃, hr₃, hqw]
    nlinarith only [ht2, hwt]
  have hnonzero : 2 * t ≠ 0 ∨ v ≠ 0 := Or.inr hv.ne'
  refine ⟨2 * t, v, -(2 * (w - v)), hnonzero, Or.inr (by linarith only [hw₁, hv₁]),
    ⟨hnonzero, ?_⟩, ⟨hnonzero, ?_⟩, ⟨hnonzero, ?_⟩⟩
  · rw [hnormal, ← sub_eq_add_neg, hline₁]; ring
  · rw [hnormal, ← sub_eq_add_neg, hline₂]; ring
  · rw [hnormal, ← sub_eq_add_neg, hline₃]; ring

end Imo1969P4
