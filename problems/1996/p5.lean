/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1996/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1996P5` -> `Imo1996P5`; `public theorem main`
-> `public theorem imo_1996_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Imo1996P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Strict convexity in counterclockwise order: every vertex other than the
two endpoints of a directed edge is strictly to the left of that edge. -/
@[expose] public def ccwConvex (V : Fin 6 → Plane) : Prop :=
  ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 →
    0 < cross (V (i + 1) - V i) (V j - V i)

/-- The clockwise mirror of `ccwConvex`. -/
@[expose] public def cwConvex (V : Fin 6 → Plane) : Prop :=
  ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 →
    0 < cross (V j - V i) (V (i + 1) - V i)

/-- The labelled six points form a convex hexagon in that cyclic order. -/
@[expose] public def convexHexagon (V : Fin 6 → Plane) : Prop :=
  ccwConvex V ∨ cwConvex V

/-- The circumradius of the triangle with vertices `X, Y, Z`, computed from the
side lengths and twice the area: `R = |XY|·|YZ|·|ZX| / (4·Area)` with
`Area = |cross (Y - X) (Z - X)| / 2`. All triangles appearing in the statement
are non-degenerate (their vertices are not collinear), so the denominator is
nonzero. -/
@[expose] public noncomputable def circumradius (X Y Z : Plane) : ℝ :=
  dist X Y * dist Y Z * dist Z X / (2 * |cross (Y - X) (Z - X)|)

/-- The perimeter of the hexagon with vertex vector `V`. -/
@[expose] public noncomputable def perimeter (V : Fin 6 → Plane) : ℝ :=
  dist (V 0) (V 1) + dist (V 1) (V 2) + dist (V 2) (V 3) +
    dist (V 3) (V 4) + dist (V 4) (V 5) + dist (V 5) (V 0)

/-- Complete statement of IMO 1996 Problem 5.

The vertex vector `V` represents `A, B, C, D, E, F` at indices
`0, 1, 2, 3, 4, 5`. The hypotheses encode convexity, the three parallelisms
`AB ∥ DE` (`cross (B - A) (E - D) = 0`), `BC ∥ EF`
(`cross (C - B) (F - E) = 0`) and `CD ∥ FA` (`cross (D - C) (A - F) = 0`),
and the conclusion is
`R_A + R_C + R_E ≥ P/2` with `R_A = circumradius F A B` (triangle `FAB`),
`R_C = circumradius B C D` (triangle `BCD`) and
`R_E = circumradius D E F` (triangle `DEF`), where `P = perimeter V`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ V : Fin 6 → Plane,
    convexHexagon V →
    cross (V 1 - V 0) (V 4 - V 3) = 0 →
    cross (V 2 - V 1) (V 5 - V 4) = 0 →
    cross (V 3 - V 2) (V 0 - V 5) = 0 →
    circumradius (V 5) (V 0) (V 1) + circumradius (V 1) (V 2) (V 3) +
        circumradius (V 3) (V 4) (V 5) ≥ perimeter V / 2

/-! ### Proof -/

private lemma cross_neg_left (u v : Plane) : cross (-u) v = -cross u v := by
  simp [cross]; ring

private lemma cross_neg_right (u v : Plane) : cross u (-v) = -cross u v := by
  simp [cross]; ring

private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private lemma cross_anticomm (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma cross_le_norm_mul_norm (u v : Plane) : cross u v ≤ ‖u‖ * ‖v‖ := by
  have hsq : (cross u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, norm_sq_plane u, norm_sq_plane v]
    have h : (cross u v) ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [cross]; ring
    nlinarith [sq_nonneg (u 0 * v 0 + u 1 * v 1)]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg u) (norm_nonneg v))

private lemma collinear_of_cross_eq_zero {u v : Plane} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ k : ℝ, v = k • u := by
  have h01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hu
    ext i
    fin_cases i <;> simp [hne.1, hne.2]
  have hcross : u 0 * v 1 = u 1 * v 0 := by
    simp only [cross] at h
    linarith
  rcases h01 with h0 | h1
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [smul_eq_mul, div_mul_cancel₀ _ h0]
    · simp [smul_eq_mul]
      field_simp [h0]
      linarith
  · refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · simp [smul_eq_mul]
      field_simp [h1]
      linarith
    · simp [smul_eq_mul, div_mul_cancel₀ _ h1]

private noncomputable def reflect (p : Plane) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p 0 else -p 1)

private lemma reflect_sub (p q : Plane) : reflect (p - q) = reflect p - reflect q := by
  ext i
  fin_cases i <;> simp [reflect, sub_eq_add_neg, add_comm]

private lemma cross_reflect (u v : Plane) : cross (reflect u) (reflect v) = -cross u v := by
  simp [cross, reflect]
  ring

private lemma norm_reflect (u : Plane) : ‖reflect u‖ = ‖u‖ := by
  have hsq : ‖reflect u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane]
    simp [reflect]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma dist_reflect (x y : Plane) : dist (reflect x) (reflect y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← reflect_sub, norm_reflect]

private lemma circumradius_reflect (X Y Z : Plane) :
    circumradius (reflect X) (reflect Y) (reflect Z) = circumradius X Y Z := by
  simp only [circumradius, dist_reflect, ← reflect_sub, cross_reflect, abs_neg]

private lemma ccwConvex_edge_cross_pos {V : Fin 6 → Plane} (hconv : ccwConvex V) (i : Fin 6) :
    0 < cross (V (i + 1) - V i) (V (i + 2) - V (i + 1)) := by
  have hne1 : i + 2 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have hpos := hconv i (i + 2) hne1 hne2
  have hdecomp : V (i + 2) - V i = (V (i + 2) - V (i + 1)) + (V (i + 1) - V i) := by abel
  rw [hdecomp, cross_add_right, cross_self, add_zero] at hpos
  exact hpos

private lemma ccwConvex_edge_ne_zero {V : Fin 6 → Plane} (hconv : ccwConvex V) (i : Fin 6) :
    V (i + 1) - V i ≠ 0 := by
  intro h
  have hpos := ccwConvex_edge_cross_pos hconv i
  rw [h] at hpos
  simp [cross] at hpos

private lemma ccwConvex_opposite_unit {V : Fin 6 → Plane} (hconv : ccwConvex V) (i : Fin 6)
    (hpar : cross (V (i + 1) - V i) (V (i + 3 + 1) - V (i + 3)) = 0) :
    (‖V (i + 3 + 1) - V (i + 3)‖)⁻¹ • (V (i + 3 + 1) - V (i + 3)) =
      -((‖V (i + 1) - V i‖)⁻¹ • (V (i + 1) - V i)) := by
  set e := V (i + 1) - V i
  set f := V (i + 3 + 1) - V (i + 3)
  have he_ne : e ≠ 0 := ccwConvex_edge_ne_zero hconv i
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  have hf_ne : f ≠ 0 := ccwConvex_edge_ne_zero hconv (i + 3)
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne
  obtain ⟨k, hk⟩ := collinear_of_cross_eq_zero he_ne hpar
  have hne1 : i + 3 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 3 ≠ i + 1 := by fin_cases i <;> decide
  have hne3 : i ≠ i + 3 := hne1.symm
  have hne4 : i ≠ i + 3 + 1 := by fin_cases i <;> decide
  have hA : 0 < cross e (V (i + 3) - V i) := hconv i (i + 3) hne1 hne2
  have hB : 0 < cross f (V i - V (i + 3)) := hconv (i + 3) i hne3 hne4
  have hB' : cross f (V i - V (i + 3)) = -k * cross e (V (i + 3) - V i) := by
    have hv : V i - V (i + 3) = -(V (i + 3) - V i) := by abel
    rw [hk, hv, cross_smul_left, cross_neg_right]
    ring
  rw [hB'] at hB
  have hk_neg : k < 0 := by nlinarith
  rw [hk, norm_smul, Real.norm_eq_abs, abs_of_neg hk_neg, smul_smul]
  have hcoeff : (-k * ‖e‖)⁻¹ * k = -(‖e‖)⁻¹ := by
    field_simp [ne_of_lt hk_neg, ne_of_gt he_pos]
  rw [hcoeff, neg_smul]

private noncomputable def edgeLen (V : Fin 6 → Plane) (i : Fin 6) : ℝ :=
  ‖V (i + 1) - V i‖

private noncomputable def unitEdge (V : Fin 6 → Plane) (i : Fin 6) : Plane :=
  (edgeLen V i)⁻¹ • (V (i + 1) - V i)

private lemma norm_unitEdge {V : Fin 6 → Plane} (hconv : ccwConvex V) (i : Fin 6) :
    ‖unitEdge V i‖ = 1 := by
  have hpos : 0 < edgeLen V i := norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv i)
  simp only [unitEdge, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma ccw_circumradius_A_ineq {V : Fin 6 → Plane} (hconv : ccwConvex V)
    (h03 : cross (V 1 - V 0) (V 4 - V 3) = 0)
    (h14 : cross (V 2 - V 1) (V 5 - V 4) = 0)
    (h25 : cross (V 3 - V 2) (V 0 - V 5) = 0) :
    4 * circumradius (V 5) (V 0) (V 1) * cross (unitEdge V 5) (unitEdge V 0) ≥
      (edgeLen V 0 + edgeLen V 3) * cross (unitEdge V 0) (unitEdge V 1) +
        (edgeLen V 2 + edgeLen V 5) * cross (unitEdge V 1) (unitEdge V 2) := by
  have hs : ∀ i : Fin 6, 0 < edgeLen V i :=
    fun i => norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv i)
  have hu3 : unitEdge V 3 = -unitEdge V 0 := ccwConvex_opposite_unit hconv 0 h03
  have hu4 : unitEdge V 4 = -unitEdge V 1 := ccwConvex_opposite_unit hconv 1 h14
  have hu5 : unitEdge V 5 = -unitEdge V 2 := ccwConvex_opposite_unit hconv 2 h25
  have he : ∀ i : Fin 6, V (i + 1) - V i = edgeLen V i • unitEdge V i := by
    intro i
    simp only [unitEdge, smul_smul, mul_inv_cancel₀ (ne_of_gt (hs i)), one_smul]
  -- Express `4 * R_A * sinA = 2 * ‖V 5 - V 1‖`
  have hsinA_pos : 0 < cross (unitEdge V 5) (unitEdge V 0) := by
    have h50 : 0 < cross (V (5 + 1) - V 5) (V (5 + 2) - V (5 + 1)) :=
      ccwConvex_edge_cross_pos hconv 5
    have h51 : (5 + 1 : Fin 6) = 0 := by decide
    have h52 : (5 + 2 : Fin 6) = 1 := by decide
    rw [h51, h52] at h50
    have he5 : V 0 - V 5 = edgeLen V 5 • unitEdge V 5 := by simpa using he 5
    have he0 : V 1 - V 0 = edgeLen V 0 • unitEdge V 0 := by simpa using he 0
    rw [he5, he0, cross_smul_left, cross_smul_right] at h50
    have hmul : 0 < edgeLen V 5 * edgeLen V 0 := mul_pos (hs 5) (hs 0)
    nlinarith
  have harea : cross (V 0 - V 5) (V 1 - V 5) =
      edgeLen V 5 * edgeLen V 0 * cross (unitEdge V 5) (unitEdge V 0) := by
    have hv : V 1 - V 5 = (V 1 - V 0) + (V 0 - V 5) := by abel
    rw [hv, cross_add_right, cross_self, add_zero]
    have h0' : V 0 - V 5 = edgeLen V 5 • unitEdge V 5 := by simpa using he 5
    have h1' : V 1 - V 0 = edgeLen V 0 • unitEdge V 0 := by simpa using he 0
    rw [h0', h1', cross_smul_left, cross_smul_right]
    ring
  have harea_pos : 0 < cross (V 0 - V 5) (V 1 - V 5) := by
    rw [harea]
    exact mul_pos (mul_pos (hs 5) (hs 0)) hsinA_pos
  have hRA : 4 * circumradius (V 5) (V 0) (V 1) * cross (unitEdge V 5) (unitEdge V 0) =
      2 * ‖V 5 - V 1‖ := by
    simp only [circumradius]
    rw [abs_of_pos harea_pos, harea]
    have hd50 : dist (V 5) (V 0) = edgeLen V 5 := by simp [edgeLen, dist_eq_norm, norm_sub_rev]
    have hd01 : dist (V 0) (V 1) = edgeLen V 0 := by simp [edgeLen, dist_eq_norm, norm_sub_rev]
    have hd15 : dist (V 1) (V 5) = ‖V 5 - V 1‖ := by rw [dist_eq_norm, norm_sub_rev]
    rw [hd50, hd01, hd15]
    have hs5 : edgeLen V 5 ≠ 0 := ne_of_gt (hs 5)
    have hs0 : edgeLen V 0 ≠ 0 := ne_of_gt (hs 0)
    have hsin : cross (unitEdge V 5) (unitEdge V 0) ≠ 0 := ne_of_gt hsinA_pos
    field_simp [hs5, hs0, hsin]
    ring
  -- Bound `‖V 5 - V 1‖` in two ways using `unitEdge V 1`
  have hbound : cross (unitEdge V 1) (V 5 - V 1) ≤ ‖V 5 - V 1‖ := by
    have h := cross_le_norm_mul_norm (unitEdge V 1) (V 5 - V 1)
    rwa [norm_unitEdge hconv 1, one_mul] at h
  have hway1 : cross (unitEdge V 1) (V 5 - V 1) =
      edgeLen V 0 * cross (unitEdge V 0) (unitEdge V 1) +
        edgeLen V 5 * cross (unitEdge V 1) (unitEdge V 2) := by
    have hv : V 5 - V 1 = -((V 0 - V 5) + (V 1 - V 0)) := by abel
    rw [hv, cross_neg_right, cross_add_right]
    have h5' : V 0 - V 5 = edgeLen V 5 • unitEdge V 5 := by simpa using he 5
    have h0' : V 1 - V 0 = edgeLen V 0 • unitEdge V 0 := by simpa using he 0
    rw [h5', h0', cross_smul_right, cross_smul_right, hu5]
    rw [cross_neg_right, cross_anticomm (unitEdge V 1) (unitEdge V 0)]
    ring
  have hway2 : cross (unitEdge V 1) (V 5 - V 1) =
      edgeLen V 3 * cross (unitEdge V 0) (unitEdge V 1) +
        edgeLen V 2 * cross (unitEdge V 1) (unitEdge V 2) := by
    have hv : V 5 - V 1 = (V 2 - V 1) + (V 3 - V 2) + (V 4 - V 3) + (V 5 - V 4) := by abel
    rw [hv, cross_add_right, cross_add_right, cross_add_right]
    have h1' : V 2 - V 1 = edgeLen V 1 • unitEdge V 1 := by simpa using he 1
    have h2' : V 3 - V 2 = edgeLen V 2 • unitEdge V 2 := by simpa using he 2
    have h3' : V 4 - V 3 = edgeLen V 3 • unitEdge V 3 := by simpa using he 3
    have h4' : V 5 - V 4 = edgeLen V 4 • unitEdge V 4 := by simpa using he 4
    rw [h1', h2', h3', h4', cross_smul_right, cross_smul_right, cross_smul_right, cross_smul_right]
    rw [cross_self, hu4, cross_neg_right, cross_self, hu3, cross_neg_right]
    rw [cross_anticomm (unitEdge V 1) (unitEdge V 0)]
    ring
  rw [hRA]
  linarith

private def shift2 (V : Fin 6 → Plane) : Fin 6 → Plane :=
  fun i => V (i + 2)

private lemma ccwConvex_shift2 {V : Fin 6 → Plane} (hconv : ccwConvex V) :
    ccwConvex (shift2 V) := by
  intro i j hne1 hne2
  have hne1' : j + 2 ≠ i + 2 := fun h => hne1 (add_right_cancel h)
  have hne2' : j + 2 ≠ (i + 2) + 1 := fun h =>
    hne2 (add_right_cancel (by rwa [add_right_comm] at h))
  have h := hconv (i + 2) (j + 2) hne1' hne2'
  simpa [shift2, add_assoc, add_comm, add_left_comm] using h

private lemma ccw_main {V : Fin 6 → Plane} (hconv : ccwConvex V)
    (h03 : cross (V 1 - V 0) (V 4 - V 3) = 0)
    (h14 : cross (V 2 - V 1) (V 5 - V 4) = 0)
    (h25 : cross (V 3 - V 2) (V 0 - V 5) = 0) :
    circumradius (V 5) (V 0) (V 1) + circumradius (V 1) (V 2) (V 3) +
      circumradius (V 3) (V 4) (V 5) ≥ perimeter V / 2 := by
  set W := shift2 V
  set W' := shift2 W
  have hconvW : ccwConvex W := ccwConvex_shift2 hconv
  have hconvW' : ccwConvex W' := ccwConvex_shift2 hconvW
  have hW03 : cross (W 1 - W 0) (W 4 - W 3) = 0 := by simpa [W, shift2] using h25
  have hW14 : cross (W 2 - W 1) (W 5 - W 4) = 0 := by
    rw [cross_anticomm]
    simpa [W, shift2] using neg_eq_zero.mpr h03
  have hW25 : cross (W 3 - W 2) (W 0 - W 5) = 0 := by
    rw [cross_anticomm]
    simpa [W, shift2] using neg_eq_zero.mpr h14
  have hW'03 : cross (W' 1 - W' 0) (W' 4 - W' 3) = 0 := by simpa [W', shift2] using hW25
  have hW'14 : cross (W' 2 - W' 1) (W' 5 - W' 4) = 0 := by
    rw [cross_anticomm]
    simpa [W', shift2] using neg_eq_zero.mpr hW03
  have hW'25 : cross (W' 3 - W' 2) (W' 0 - W' 5) = 0 := by
    rw [cross_anticomm]
    simpa [W', shift2] using neg_eq_zero.mpr hW14
  have ineqA := ccw_circumradius_A_ineq hconv h03 h14 h25
  have ineqC := ccw_circumradius_A_ineq hconvW hW03 hW14 hW25
  have ineqE := ccw_circumradius_A_ineq hconvW' hW'03 hW'14 hW'25
  -- Relate `unitEdge` and `edgeLen` of `W`, `W'` back to `V`
  have hu3 : unitEdge V 3 = -unitEdge V 0 := ccwConvex_opposite_unit hconv 0 h03
  have hu4 : unitEdge V 4 = -unitEdge V 1 := ccwConvex_opposite_unit hconv 1 h14
  have hu5 : unitEdge V 5 = -unitEdge V 2 := ccwConvex_opposite_unit hconv 2 h25
  have hs : ∀ i : Fin 6, 0 ≤ edgeLen V i := fun i => norm_nonneg _
  have hsin_pos : ∀ i : Fin 6, 0 < cross (unitEdge V i) (unitEdge V (i + 1)) := by
    intro i
    have hpos := ccwConvex_edge_cross_pos hconv i
    have he1 : V (i + 1) - V i = edgeLen V i • unitEdge V i := by
      have hp := norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv i)
      simp only [unitEdge, edgeLen, smul_smul, mul_inv_cancel₀ (ne_of_gt hp), one_smul]
    have he2 : V (i + 2) - V (i + 1) = edgeLen V (i + 1) • unitEdge V (i + 1) := by
      have hp := norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv (i + 1))
      have h' : V ((i + 1) + 1) - V (i + 1) = edgeLen V (i + 1) • unitEdge V (i + 1) := by
        simp only [unitEdge, edgeLen, smul_smul, mul_inv_cancel₀ (ne_of_gt hp), one_smul]
      rwa [add_assoc] at h'
    rw [he1, he2, cross_smul_left, cross_smul_right] at hpos
    have hp1 : 0 < edgeLen V i := norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv i)
    have hp2 : 0 < edgeLen V (i + 1) := norm_pos_iff.mpr (ccwConvex_edge_ne_zero hconv (i + 1))
    have hmul : 0 < edgeLen V i * edgeLen V (i + 1) := mul_pos hp1 hp2
    nlinarith
  set a := cross (unitEdge V 5) (unitEdge V 0)
  set b := cross (unitEdge V 0) (unitEdge V 1)
  set c := cross (unitEdge V 1) (unitEdge V 2)
  have ha : 0 < a := by simpa [a] using hsin_pos 5
  have hb : 0 < b := by simpa [b] using hsin_pos 0
  have hc : 0 < c := by simpa [c] using hsin_pos 1
  -- Rewrite `ineqC` and `ineqE` in terms of `V`, `a`, `b`, `c`
  have hC_simp : 4 * circumradius (V 1) (V 2) (V 3) * c ≥
      (edgeLen V 2 + edgeLen V 5) * a + (edgeLen V 4 + edgeLen V 1) * b := by
    have h1 : circumradius (W 5) (W 0) (W 1) = circumradius (V 1) (V 2) (V 3) := by
      simp [W, shift2]
    have h2 : cross (unitEdge W 5) (unitEdge W 0) = c := by
      simp [W, shift2, unitEdge, edgeLen, c]
    have h3 : cross (unitEdge W 0) (unitEdge W 1) = a := by
      simp only [W, shift2, unitEdge, edgeLen]
      change cross (unitEdge V 2) (unitEdge V 3) = a
      have hu2 : unitEdge V 2 = -unitEdge V 5 := by rw [hu5, neg_neg]
      rw [hu3, hu2, cross_neg_left, cross_neg_right, neg_neg]
    have h4 : cross (unitEdge W 1) (unitEdge W 2) = b := by
      simp [W, shift2, unitEdge, edgeLen]
      change cross (unitEdge V 3) (unitEdge V 4) = b
      rw [hu3, hu4, cross_neg_left, cross_neg_right, neg_neg]
    have hl0 : edgeLen W 0 = edgeLen V 2 := by simp [W, shift2, edgeLen]
    have hl3 : edgeLen W 3 = edgeLen V 5 := by simp [W, shift2, edgeLen]
    have hl2 : edgeLen W 2 = edgeLen V 4 := by simp [W, shift2, edgeLen]
    have hl5 : edgeLen W 5 = edgeLen V 1 := by simp [W, shift2, edgeLen]
    rw [h1, h2, h3, h4, hl0, hl3, hl2, hl5] at ineqC
    exact ineqC
  have hE_simp : 4 * circumradius (V 3) (V 4) (V 5) * b ≥
      (edgeLen V 4 + edgeLen V 1) * c + (edgeLen V 0 + edgeLen V 3) * a := by
    have h1 : circumradius (W' 5) (W' 0) (W' 1) = circumradius (V 3) (V 4) (V 5) := by
      simp [W', W, shift2]
    have h2 : cross (unitEdge W' 5) (unitEdge W' 0) = b := by
      simp [W', W, shift2, unitEdge, edgeLen]
      change cross (unitEdge V 3) (unitEdge V 4) = b
      rw [hu3, hu4, cross_neg_left, cross_neg_right, neg_neg]
    have h3 : cross (unitEdge W' 0) (unitEdge W' 1) = c := by
      simp [W', W, shift2, unitEdge, edgeLen]
      change cross (unitEdge V 4) (unitEdge V 5) = c
      rw [hu4, hu5, cross_neg_left, cross_neg_right, neg_neg]
    have h4 : cross (unitEdge W' 1) (unitEdge W' 2) = a := by
      simp [W', W, shift2, unitEdge, edgeLen, a]
    have hl0 : edgeLen W' 0 = edgeLen V 4 := by simp [W', W, shift2, edgeLen]
    have hl3 : edgeLen W' 3 = edgeLen V 1 := by simp [W', W, shift2, edgeLen]
    have hl2 : edgeLen W' 2 = edgeLen V 0 := by simp [W', W, shift2, edgeLen]
    have hl5 : edgeLen W' 5 = edgeLen V 3 := by simp [W', W, shift2, edgeLen]
    rw [h1, h2, h3, h4, hl0, hl3, hl2, hl5] at ineqE
    exact ineqE
  -- Divide and combine using AM-GM: `x / y + y / x ≥ 2`
  have amgm : ∀ x y : ℝ, 0 < x → 0 < y → 2 ≤ x / y + y / x := by
    intro x y hx hy
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    have hyx : 0 < y * x := mul_pos hy hx
    rw [div_add_div _ _ (ne_of_gt hy) (ne_of_gt hx), le_div_iff₀ hyx]
    nlinarith
  have hRA : circumradius (V 5) (V 0) (V 1) ≥
      ((edgeLen V 0 + edgeLen V 3) * (b / a) + (edgeLen V 2 + edgeLen V 5) * (c / a)) / 4 := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have : ((edgeLen V 0 + edgeLen V 3) * (b / a) + (edgeLen V 2 + edgeLen V 5) * (c / a)) * a =
        (edgeLen V 0 + edgeLen V 3) * b + (edgeLen V 2 + edgeLen V 5) * c := by
      field_simp [ne_of_gt ha]
    nlinarith [ineqA]
  have hRC : circumradius (V 1) (V 2) (V 3) ≥
      ((edgeLen V 2 + edgeLen V 5) * (a / c) + (edgeLen V 4 + edgeLen V 1) * (b / c)) / 4 := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have : ((edgeLen V 2 + edgeLen V 5) * (a / c) + (edgeLen V 4 + edgeLen V 1) * (b / c)) * c =
        (edgeLen V 2 + edgeLen V 5) * a + (edgeLen V 4 + edgeLen V 1) * b := by
      field_simp [ne_of_gt hc]
    nlinarith [hC_simp]
  have hRE : circumradius (V 3) (V 4) (V 5) ≥
      ((edgeLen V 4 + edgeLen V 1) * (c / b) + (edgeLen V 0 + edgeLen V 3) * (a / b)) / 4 := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have : ((edgeLen V 4 + edgeLen V 1) * (c / b) + (edgeLen V 0 + edgeLen V 3) * (a / b)) * b =
        (edgeLen V 4 + edgeLen V 1) * c + (edgeLen V 0 + edgeLen V 3) * a := by
      field_simp [ne_of_gt hb]
    nlinarith [hE_simp]
  have h1 := mul_le_mul_of_nonneg_left (amgm b a hb ha) (add_nonneg (hs 0) (hs 3))
  have h2 := mul_le_mul_of_nonneg_left (amgm b c hb hc) (add_nonneg (hs 4) (hs 1))
  have h3 := mul_le_mul_of_nonneg_left (amgm c a hc ha) (add_nonneg (hs 2) (hs 5))
  have hp : perimeter V = edgeLen V 0 + edgeLen V 1 + edgeLen V 2 +
      edgeLen V 3 + edgeLen V 4 + edgeLen V 5 := by
    simp only [perimeter, edgeLen, dist_eq_norm, norm_sub_rev]
    have h01 : (0 + 1 : Fin 6) = 1 := by decide
    have h12 : (1 + 1 : Fin 6) = 2 := by decide
    have h23 : (2 + 1 : Fin 6) = 3 := by decide
    have h34 : (3 + 1 : Fin 6) = 4 := by decide
    have h45 : (4 + 1 : Fin 6) = 5 := by decide
    have h50 : (5 + 1 : Fin 6) = 0 := by decide
    rw [h01, h12, h23, h34, h45, h50, norm_sub_rev (V 0) (V 5)]
  linarith

public theorem imo_1996_p5 : statement := by
  intro V hconv h03 h14 h25
  rcases hconv with hccw | hcw
  · exact ccw_main hccw h03 h14 h25
  · set W : Fin 6 → Plane := fun i => reflect (V i)
    have hWccw : ccwConvex W := by
      intro i j hne1 hne2
      simp only [W, ← reflect_sub, cross_reflect, ← cross_anticomm]
      exact hcw i j hne1 hne2
    have hW03 : cross (W 1 - W 0) (W 4 - W 3) = 0 := by
      simp [W, ← reflect_sub, cross_reflect, h03]
    have hW14 : cross (W 2 - W 1) (W 5 - W 4) = 0 := by
      simp [W, ← reflect_sub, cross_reflect, h14]
    have hW25 : cross (W 3 - W 2) (W 0 - W 5) = 0 := by
      simp [W, ← reflect_sub, cross_reflect, h25]
    have hWmain := ccw_main hWccw hW03 hW14 hW25
    have hR1 : circumradius (W 5) (W 0) (W 1) = circumradius (V 5) (V 0) (V 1) :=
      circumradius_reflect _ _ _
    have hR2 : circumradius (W 1) (W 2) (W 3) = circumradius (V 1) (V 2) (V 3) :=
      circumradius_reflect _ _ _
    have hR3 : circumradius (W 3) (W 4) (W 5) = circumradius (V 3) (V 4) (V 5) :=
      circumradius_reflect _ _ _
    have hP : perimeter W = perimeter V := by
      simp only [W, perimeter, dist_reflect]
    linarith

end Imo1996P5
