/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1976/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1976P1` -> `Imo1976P1`; `public theorem main`
-> `public theorem imo_1976_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

namespace Imo1976P1

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Twice the signed area of the triangle with vertices `A`, `B`, `C`. -/
@[expose] public def turn (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- The four vertices `A,B,C,D` are in strictly convex cyclic order: all four
consecutive turns have the same nonzero sign. -/
@[expose] public def convexQuad (A B C D : Plane) : Prop :=
  (0 < turn A B C ∧ 0 < turn B C D ∧ 0 < turn C D A ∧ 0 < turn D A B) ∨
    (turn A B C < 0 ∧ turn B C D < 0 ∧ turn C D A < 0 ∧ turn D A B < 0)

/-- Twice the signed area of the quadrilateral `A,B,C,D`, computed from the
two triangles `ABC` and `ACD` along the diagonal `AC`. -/
@[expose] public noncomputable def signedDoubleArea (A B C D : Plane) : ℝ :=
  turn A B C + turn A C D

/-- The area of the quadrilateral `A,B,C,D`. For a convex cyclic quadrilateral
the two triangles have the same orientation, so this is the usual polygon
area. -/
@[expose] public noncomputable def quadArea (A B C D : Plane) : ℝ :=
  |signedDoubleArea A B C D| / 2

/-- The length of the segment `XY`. -/
@[expose] public noncomputable def len (X Y : Plane) : ℝ :=
  dist X Y

/-- Complete statement of IMO 1976 Problem 1.

`A,B,C,D` are the vertices of a strictly convex quadrilateral in cyclic
order, of area `32`, in the Cartesian model of the Euclidean plane. The four
disjuncts cover every choice of two opposite sides and one diagonal: the
opposite-side pairs are `(AB,CD)` and `(BC,DA)`, and the diagonals are `AC` and
`BD`. A real number `L` is a possible length of the “other diagonal” exactly
when there is a strictly convex quadrilateral of area `32` for which one of
the four choices has total length `16` and the remaining diagonal has length
`L`; the statement characterizes this set of lengths by the iff `L = 8√2`.
The forward direction covers all four choices (necessity), and the reverse
direction supplies an attaining quadrilateral (the converse example
`A = (0,0)`, `B = (0,4)`, `C = (8,0)`, `D = (8,-4)`, which has area `32`,
`AB + CD + AC = 16`, and `BD = 8√2`, attained by taking `L = 8√2`). Thus the
complete answer set for the other diagonal is the singleton `{8√2}`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ L : ℝ,
    (∃ A B C D : Plane,
      convexQuad A B C D ∧
      quadArea A B C D = 32 ∧
      ((len A B + len C D + len A C = 16 ∧ len B D = L) ∨
        (len A B + len C D + len B D = 16 ∧ len A C = L) ∨
        (len B C + len D A + len A C = 16 ∧ len B D = L) ∨
        (len B C + len D A + len B D = 16 ∧ len A C = L))) ↔
      L = 8 * Real.sqrt 2


private noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

private def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

private noncomputable def rot90 (u : Plane) : Plane := pt (-u 1) (u 0)

private lemma dot_self (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [dot]
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma rot90_dot_self (u : Plane) : dot (rot90 u) (rot90 u) = dot u u := by
  simp [rot90, pt, dot]; ring

private lemma dot_rot90 (u : Plane) : dot u (rot90 u) = 0 := by
  simp [dot, rot90, pt]; ring

private lemma cross_rot90 (u : Plane) : cross u (rot90 u) = dot u u := by
  simp [cross, dot, rot90, pt]

private lemma norm_rot90 (u : Plane) : ‖rot90 u‖ = ‖u‖ := by
  have h : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← dot_self (rot90 u), ← dot_self u, rot90_dot_self]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma eq_smul_rot90_of_dot_eq_zero {u v : Plane} (hu : u ≠ 0)
    (h : dot u v = 0) : ∃ t : ℝ, v = t • rot90 u := by
  refine ⟨cross u v / dot u u, ?_⟩
  have hdot_ne : dot u u ≠ 0 := by
    rw [dot_self]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  ext i
  fin_cases i
  · change v 0 = (cross u v / dot u u) * (-u 1)
    have hgoal : (cross u v / dot u u) * (-u 1) = (cross u v * (-u 1)) / dot u u := by
      rw [div_mul_eq_mul_div]
    rw [hgoal, eq_div_iff hdot_ne]
    simp only [cross, dot] at h ⊢
    linear_combination (u 0) * h
  · change v 1 = (cross u v / dot u u) * (u 0)
    have hgoal : (cross u v / dot u u) * (u 0) = (cross u v * (u 0)) / dot u u := by
      rw [div_mul_eq_mul_div]
    rw [hgoal, eq_div_iff hdot_ne]
    simp only [cross, dot] at h ⊢
    linear_combination (u 1) * h

private lemma lagrange (u v : Plane) :
    (cross u v) ^ 2 + (dot u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [cross, dot, Fin.sum_univ_two]
  ring

private lemma abs_cross_le (u v : Plane) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  have hlag := lagrange u v
  have hsq : (cross u v) ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hnn : 0 ≤ (‖u‖ * ‖v‖) ^ 2 := by positivity
    nlinarith [hlag, sq_nonneg (dot u v)]
  have h := (sq_le_sq.mp hsq)
  rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h

private lemma dot_eq_zero_of_abs_cross_eq_norm_mul {u v : Plane}
    (h : |cross u v| = ‖u‖ * ‖v‖) : dot u v = 0 := by
  have hlag := lagrange u v
  have hsq_abs : |cross u v| ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by rw [h]
  rw [sq_abs] at hsq_abs
  have hdot_sq : (dot u v) ^ 2 = 0 := by nlinarith [hlag, hsq_abs]
  exact sq_eq_zero_iff.mp hdot_sq

private lemma turn_cyclic1 (A B C : Plane) : turn A B C = turn B C A := by
  simp [turn, cross]; ring

private lemma turn_cyclic2 (A B C : Plane) : turn A B C = turn C A B := by
  simp [turn, cross]; ring

private lemma turn_sum_eq (A B C D : Plane) :
    turn A B C + turn A C D = turn A B D + turn B C D := by
  simp [turn, cross]; ring

private lemma abs_turn_le (A B C : Plane) : |turn A B C| ≤ len A B * len A C := by
  have h := abs_cross_le (B - A) (C - A)
  simpa [turn, len, dist_eq_norm, norm_sub_rev] using h

private lemma abs_add_same_sign {x y : ℝ} (h : (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) :
    |x + y| = |x| + |y| := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_pos (by linarith), abs_of_pos hx, abs_of_pos hy]
  · rw [abs_of_neg (by linarith), abs_of_neg hx, abs_of_neg hy]; ring

private lemma turn_ABC_ACD_same_sign {A B C D : Plane} (hconv : convexQuad A B C D) :
    (0 < turn A B C ∧ 0 < turn A C D) ∨ (turn A B C < 0 ∧ turn A C D < 0) := by
  rcases hconv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨h1, ?_⟩
    rw [turn_cyclic1 A C D]
    exact h3
  · right
    refine ⟨h1, ?_⟩
    rw [turn_cyclic1 A C D]
    exact h3

private lemma turn_ABD_BCD_same_sign {A B C D : Plane} (hconv : convexQuad A B C D) :
    (0 < turn A B D ∧ 0 < turn B C D) ∨ (turn A B D < 0 ∧ turn B C D < 0) := by
  rcases hconv with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    refine ⟨?_, h2⟩
    rw [turn_cyclic2 A B D]
    exact h4
  · right
    refine ⟨?_, h2⟩
    rw [turn_cyclic2 A B D]
    exact h4

private lemma quadArea_eq_abs_turns {A B C D : Plane} (hconv : convexQuad A B C D) :
    quadArea A B C D = (|turn A B C| + |turn A C D|) / 2 := by
  rw [quadArea, signedDoubleArea, abs_add_same_sign (turn_ABC_ACD_same_sign hconv)]

private lemma quadArea_eq_abs_turns_BD {A B C D : Plane} (hconv : convexQuad A B C D) :
    quadArea A B C D = (|turn A B D| + |turn B C D|) / 2 := by
  rw [quadArea, signedDoubleArea, turn_sum_eq, abs_add_same_sign (turn_ABD_BCD_same_sign hconv)]

private lemma dot_eq_neg_norm_mul_norm_of_perp {u v w : Plane}
    (huv : dot u v = 0) (huw : dot u w = 0)
    (hsign : cross u v * cross u w < 0) : dot v w = -(‖v‖ * ‖w‖) := by
  have hu_ne : u ≠ 0 := by
    intro hu0
    subst hu0
    simp [cross] at hsign
  obtain ⟨t, ht⟩ := eq_smul_rot90_of_dot_eq_zero hu_ne huv
  obtain ⟨s, hs⟩ := eq_smul_rot90_of_dot_eq_zero hu_ne huw
  have hdot_pos : 0 < dot u u := by
    rw [dot_self]
    exact pow_pos (norm_pos_iff.mpr hu_ne) 2
  have hcv : cross u v = t * dot u u := by
    rw [ht]
    simp [cross, dot, rot90, pt]
    ring
  have hcw : cross u w = s * dot u u := by
    rw [hs]
    simp [cross, dot, rot90, pt]
    ring
  have hts_neg : t * s < 0 := by
    have hprod : (t * dot u u) * (s * dot u u) < 0 := by
      rwa [← hcv, ← hcw]
    have hU2 : 0 < (dot u u) * (dot u u) := mul_pos hdot_pos hdot_pos
    nlinarith [hprod, hU2]
  have hts_eq : t * s = -(|t| * |s|) := by
    have habs : |t * s| = |t| * |s| := abs_mul t s
    have hneg : |t * s| = -(t * s) := abs_of_neg hts_neg
    linarith [habs, hneg]
  have hvw : dot v w = t * s * dot u u := by
    rw [ht, hs]
    simp [dot, rot90, pt]
    ring
  have hnormv : ‖v‖ = |t| * ‖u‖ := by
    rw [ht, norm_smul, Real.norm_eq_abs, norm_rot90]
  have hnormw : ‖w‖ = |s| * ‖u‖ := by
    rw [hs, norm_smul, Real.norm_eq_abs, norm_rot90]
  have hu2 : ‖u‖ ^ 2 = dot u u := by rw [dot_self]
  rw [hvw, hts_eq, hnormv, hnormw]
  ring_nf
  rw [← hu2]

private lemma dist_sq_of_perp_opposite {P Q R S : Plane}
    (h1 : dot (Q - P) (R - P) = 0)
    (h2 : dot (S - R) (R - P) = 0)
    (hsign : cross (Q - P) (R - P) * cross (S - R) (R - P) < 0) :
    len Q S ^ 2 = len P R ^ 2 + (len P Q + len R S) ^ 2 := by
  set u : Plane := R - P with hu_def
  set v : Plane := Q - P with hv_def
  set w : Plane := S - R with hw_def
  have h1' : dot u v = 0 := by rw [dot_comm]; exact h1
  have h2' : dot u w = 0 := by rw [dot_comm]; exact h2
  have hsign' : cross u v * cross u w < 0 := by
    have : cross u v * cross u w = cross v u * cross w u := by
      simp [cross]; ring
    rwa [this]
  have hvw := dot_eq_neg_norm_mul_norm_of_perp h1' h2' hsign'
  have hSQ : len Q S = ‖S - Q‖ := by
    rw [len, dist_eq_norm, norm_sub_rev]
  have hPR : len P R = ‖u‖ := by
    rw [len, dist_eq_norm, norm_sub_rev]
  have hPQ : len P Q = ‖v‖ := by
    rw [len, dist_eq_norm, norm_sub_rev]
  have hRS : len R S = ‖w‖ := by
    rw [len, dist_eq_norm, norm_sub_rev]
  have hS_Q : S - Q = u + w - v := by
    dsimp [u, v, w]; abel
  have hexp : dot (u + w - v) (u + w - v) =
      dot u u + dot w w + dot v v + 2 * dot u w - 2 * dot u v - 2 * dot w v := by
    simp [dot]; ring
  have hdotwv : dot w v = -(‖v‖ * ‖w‖) := by
    rw [dot_comm]; exact hvw
  have hSQsq : ‖S - Q‖ ^ 2 = ‖u‖ ^ 2 + (‖v‖ + ‖w‖) ^ 2 := by
    rw [← dot_self (S - Q), hS_Q, hexp, h1', h2', hdotwv]
    rw [dot_self u, dot_self v, dot_self w]
    ring
  rw [hSQ, hPR, hPQ, hRS]
  exact hSQsq

private lemma dot_neg_left (u v : Plane) : dot (-u) v = -dot u v := by
  simp [dot]; ring

private lemma dot_neg_right (u v : Plane) : dot u (-v) = -dot u v := by
  simp [dot]; ring

private lemma dot_neg_neg (u v : Plane) : dot (-u) (-v) = dot u v := by
  simp [dot]

private lemma abs_turn_le_BC_AC (A B C : Plane) : |turn A B C| ≤ len B C * len A C := by
  have h := abs_turn_le C A B
  rw [← turn_cyclic2 A B C] at h
  simpa [len, dist_comm, mul_comm] using h

private lemma abs_turn_le_AC_CD (A C D : Plane) : |turn A C D| ≤ len A C * len C D := by
  have h := abs_turn_le C D A
  rw [← turn_cyclic1 A C D] at h
  simpa [len, dist_comm, mul_comm] using h

private lemma abs_turn_le_AB_BD (A B D : Plane) : |turn A B D| ≤ len A B * len B D := by
  have h := abs_turn_le B D A
  rw [← turn_cyclic1 A B D] at h
  simpa [len, dist_comm, mul_comm] using h

private lemma abs_turn_le_AD_BD (A B D : Plane) : |turn A B D| ≤ len A D * len B D := by
  have h := abs_turn_le D A B
  rw [← turn_cyclic2 A B D] at h
  simpa [len, dist_comm, mul_comm] using h

private lemma abs_turn_le_CD_BD (B C D : Plane) : |turn B C D| ≤ len C D * len B D := by
  have h := abs_turn_le D B C
  rw [turn_cyclic1 D B C] at h
  simpa [len, dist_comm, mul_comm] using h

private lemma dot_eq_zero_of_turn_eq_at_X {X Y Z : Plane}
    (h : |turn X Y Z| = len X Y * len X Z) : dot (Y - X) (Z - X) = 0 := by
  have hc : |cross (Y - X) (Z - X)| = ‖Y - X‖ * ‖Z - X‖ := by
    have hlen : len X Y * len X Z = ‖Y - X‖ * ‖Z - X‖ := by
      rw [len, len, dist_eq_norm, dist_eq_norm, norm_sub_rev X Y, norm_sub_rev X Z]
    rw [hlen] at h
    simpa [turn] using h
  exact dot_eq_zero_of_abs_cross_eq_norm_mul hc

private lemma dot_eq_zero_of_turn_eq_at_Y {X Y Z : Plane}
    (h : |turn X Y Z| = len Y X * len Y Z) : dot (X - Y) (Z - Y) = 0 := by
  have htc : turn X Y Z = -cross (X - Y) (Z - Y) := by
    simp [turn, cross]; ring
  have hlen : len Y X * len Y Z = ‖X - Y‖ * ‖Z - Y‖ := by
    rw [len, len, dist_eq_norm, dist_eq_norm, norm_sub_rev Y X, norm_sub_rev Y Z]
  rw [hlen] at h
  rw [htc, abs_neg] at h
  exact dot_eq_zero_of_abs_cross_eq_norm_mul h

private lemma dot_eq_zero_of_turn_eq_at_Z {X Y Z : Plane}
    (h : |turn X Y Z| = len Z X * len Z Y) : dot (X - Z) (Y - Z) = 0 := by
  have htc : turn X Y Z = cross (X - Z) (Y - Z) := by
    simp [turn, cross]; ring
  have hlen : len Z X * len Z Y = ‖X - Z‖ * ‖Y - Z‖ := by
    rw [len, len, dist_eq_norm, dist_eq_norm, norm_sub_rev Z X, norm_sub_rev Z Y]
  rw [hlen] at h
  rw [htc] at h
  exact dot_eq_zero_of_abs_cross_eq_norm_mul h

private lemma diag_eq_eight {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 16)
    (h64 : 64 ≤ x * y) : x = 8 ∧ y = 8 := by
  have hle : x * y ≤ 64 := by nlinarith [sq_nonneg (x - y), hsum]
  have hxy : x * y = 64 := le_antisymm hle h64
  have hsq : (x - y) ^ 2 = 0 := by nlinarith [sq_nonneg (x - y), hsum, hxy]
  have hxy_eq : x = y := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  constructor <;> linarith

private lemma len_eq_eight_sqrt_two_of_sq {P Q R S : Plane}
    (hsq : len Q S ^ 2 = len P R ^ 2 + (len P Q + len R S) ^ 2)
    (hPR : len P R = 8) (hsum : len P Q + len R S = 8) :
    len Q S = 8 * Real.sqrt 2 := by
  have hQS_sq : len Q S ^ 2 = 128 := by rw [hsq, hPR, hsum]; norm_num
  have hrhs : (8 * Real.sqrt 2) ^ 2 = 128 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hQS_nonneg : 0 ≤ len Q S := by rw [len]; exact dist_nonneg
  have hrhs_nonneg : 0 ≤ 8 * Real.sqrt 2 := by positivity
  exact (sq_eq_sq₀ hQS_nonneg hrhs_nonneg).mp (hQS_sq.trans hrhs.symm)

private lemma case1 {A B C D : Plane} (hconv : convexQuad A B C D)
    (harea : quadArea A B C D = 32)
    (hsum : len A B + len C D + len A C = 16) :
    len B D = 8 * Real.sqrt 2 := by
  have h64 : |turn A B C| + |turn A C D| = 64 := by
    have h := harea
    rw [quadArea_eq_abs_turns hconv] at h
    linarith
  have hle1 : |turn A B C| ≤ len A B * len A C := abs_turn_le A B C
  have hle2 : |turn A C D| ≤ len A C * len C D := abs_turn_le_AC_CD A C D
  have hx0 : 0 ≤ len A C := by rw [len]; exact dist_nonneg
  have hy0 : 0 ≤ len A B + len C D := by
    have h1 : 0 ≤ len A B := by rw [len]; exact dist_nonneg
    have h2 : 0 ≤ len C D := by rw [len]; exact dist_nonneg
    linarith
  have hsum' : len A C + (len A B + len C D) = 16 := by linarith
  have hprod64 : 64 ≤ len A C * (len A B + len C D) := by
    have h : |turn A B C| + |turn A C D| ≤
        len A B * len A C + len A C * len C D := by linarith
    have hEq : len A B * len A C + len A C * len C D =
        len A C * (len A B + len C D) := by ring
    rw [hEq] at h
    linarith
  obtain ⟨hAC8, hpair8⟩ := diag_eq_eight hx0 hy0 hsum' hprod64
  have hsum_eq : len A B * len A C + len A C * len C D = 64 := by
    have hEq : len A B * len A C + len A C * len C D =
        len A C * (len A B + len C D) := by ring
    rw [hEq, hAC8, hpair8]
    norm_num
  have e1 : |turn A B C| = len A B * len A C := by linarith
  have e2 : |turn A C D| = len A C * len C D := by linarith
  have hp1 : dot (B - A) (C - A) = 0 := dot_eq_zero_of_turn_eq_at_X e1
  have e2' : |turn A C D| = len C A * len C D := by
    simpa [len, dist_comm] using e2
  have hpc : dot (A - C) (D - C) = 0 := dot_eq_zero_of_turn_eq_at_Y e2'
  have hp2 : dot (D - C) (C - A) = 0 := by
    have h1 : A - C = -(C - A) := by abel
    rw [h1, dot_neg_left] at hpc
    have h2 : dot (C - A) (D - C) = 0 := neg_eq_zero.mp hpc
    rw [dot_comm] at h2
    exact h2
  have hsign : cross (B - A) (C - A) * cross (D - C) (C - A) < 0 := by
    have h1 : cross (B - A) (C - A) = turn A B C := rfl
    have h2 : cross (D - C) (C - A) = -turn A C D := by
      simp [turn, cross]; ring
    rw [h1, h2]
    have hss := turn_ABC_ACD_same_sign hconv
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hd := dist_sq_of_perp_opposite (P := A) (Q := B) (R := C) (S := D) hp1 hp2 hsign
  exact len_eq_eight_sqrt_two_of_sq hd hAC8 hpair8

private lemma case2 {A B C D : Plane} (hconv : convexQuad A B C D)
    (harea : quadArea A B C D = 32)
    (hsum : len B C + len D A + len A C = 16) :
    len B D = 8 * Real.sqrt 2 := by
  have h64 : |turn A B C| + |turn A C D| = 64 := by
    have h := harea
    rw [quadArea_eq_abs_turns hconv] at h
    linarith
  have hle1 : |turn A C D| ≤ len A C * len A D := abs_turn_le A C D
  have hle2 : |turn A B C| ≤ len B C * len A C := abs_turn_le_BC_AC A B C
  have hx0 : 0 ≤ len A C := by rw [len]; exact dist_nonneg
  have hy0 : 0 ≤ len B C + len D A := by
    have h1 : 0 ≤ len B C := by rw [len]; exact dist_nonneg
    have h2 : 0 ≤ len D A := by rw [len]; exact dist_nonneg
    linarith
  have hsum' : len A C + (len B C + len D A) = 16 := by linarith
  have hDA : len A D = len D A := by rw [len, len, dist_comm]
  have hprod64 : 64 ≤ len A C * (len B C + len D A) := by
    have h : |turn A B C| + |turn A C D| ≤
        len A C * len A D + len B C * len A C := by linarith
    have hEq : len A C * len A D + len B C * len A C =
        len A C * (len B C + len D A) := by
      rw [hDA]; ring
    rw [hEq] at h
    linarith
  obtain ⟨hAC8, hpair8⟩ := diag_eq_eight hx0 hy0 hsum' hprod64
  have hsum_eq : len A C * len A D + len B C * len A C = 64 := by
    have hEq : len A C * len A D + len B C * len A C =
        len A C * (len B C + len D A) := by
      rw [hDA]; ring
    rw [hEq, hAC8, hpair8]
    norm_num
  have e1 : |turn A C D| = len A C * len A D := by linarith
  have e2 : |turn A B C| = len B C * len A C := by linarith
  have hp1a : dot (C - A) (D - A) = 0 := dot_eq_zero_of_turn_eq_at_X e1
  have hp1 : dot (D - A) (C - A) = 0 := by
    rw [dot_comm]; exact hp1a
  have e2' : |turn A B C| = len C A * len C B := by
    simpa [len, dist_comm, mul_comm] using e2
  have hpc : dot (A - C) (B - C) = 0 := dot_eq_zero_of_turn_eq_at_Z e2'
  have hp2 : dot (B - C) (C - A) = 0 := by
    have h1 : A - C = -(C - A) := by abel
    rw [h1, dot_neg_left] at hpc
    have h2 : dot (C - A) (B - C) = 0 := neg_eq_zero.mp hpc
    rw [dot_comm] at h2
    exact h2
  have hsign : cross (D - A) (C - A) * cross (B - C) (C - A) < 0 := by
    have h1 : cross (D - A) (C - A) = -turn A C D := by
      simp [turn, cross]; ring
    have h2 : cross (B - C) (C - A) = turn A B C := by
      simp [turn, cross]; ring
    rw [h1, h2]
    have hss := turn_ABC_ACD_same_sign hconv
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hd := dist_sq_of_perp_opposite (P := A) (Q := D) (R := C) (S := B) hp1 hp2 hsign
  have hsumADCB : len A D + len C B = 8 := by
    simpa [len, dist_comm, add_comm] using hpair8
  have hres := len_eq_eight_sqrt_two_of_sq (P := A) (Q := D) (R := C) (S := B) hd hAC8 hsumADCB
  simpa [len, dist_comm] using hres

private lemma case3 {A B C D : Plane} (hconv : convexQuad A B C D)
    (harea : quadArea A B C D = 32)
    (hsum : len A B + len C D + len B D = 16) :
    len A C = 8 * Real.sqrt 2 := by
  have h64 : |turn A B D| + |turn B C D| = 64 := by
    have h := harea
    rw [quadArea_eq_abs_turns_BD hconv] at h
    linarith
  have hle1 : |turn A B D| ≤ len A B * len B D := abs_turn_le_AB_BD A B D
  have hle2 : |turn B C D| ≤ len C D * len B D := abs_turn_le_CD_BD B C D
  have hx0 : 0 ≤ len B D := by rw [len]; exact dist_nonneg
  have hy0 : 0 ≤ len A B + len C D := by
    have h1 : 0 ≤ len A B := by rw [len]; exact dist_nonneg
    have h2 : 0 ≤ len C D := by rw [len]; exact dist_nonneg
    linarith
  have hsum' : len B D + (len A B + len C D) = 16 := by linarith
  have hprod64 : 64 ≤ len B D * (len A B + len C D) := by
    have h : |turn A B D| + |turn B C D| ≤
        len A B * len B D + len C D * len B D := by linarith
    have hEq : len A B * len B D + len C D * len B D =
        len B D * (len A B + len C D) := by ring
    rw [hEq] at h
    linarith
  obtain ⟨hBD8, hpair8⟩ := diag_eq_eight hx0 hy0 hsum' hprod64
  have hsum_eq : len A B * len B D + len C D * len B D = 64 := by
    have hEq : len A B * len B D + len C D * len B D =
        len B D * (len A B + len C D) := by ring
    rw [hEq, hBD8, hpair8]
    norm_num
  have e1 : |turn A B D| = len A B * len B D := by linarith
  have e2 : |turn B C D| = len C D * len B D := by linarith
  have e1' : |turn A B D| = len B A * len B D := by
    simpa [len, dist_comm] using e1
  have hp1 : dot (A - B) (D - B) = 0 := dot_eq_zero_of_turn_eq_at_Y e1'
  have e2' : |turn D B C| = len D B * len D C := by
    rw [turn_cyclic1 D B C]
    simpa [len, dist_comm, mul_comm] using e2
  have hpc : dot (B - D) (C - D) = 0 := dot_eq_zero_of_turn_eq_at_X e2'
  have hp2 : dot (C - D) (D - B) = 0 := by
    have h1 : B - D = -(D - B) := by abel
    have h2 : C - D = -(D - C) := by abel
    rw [h1, h2, dot_neg_neg] at hpc
    rw [dot_comm] at hpc
    have h3 : C - D = -(D - C) := by abel
    rw [h3, dot_neg_left, hpc, neg_zero]
  have hsign : cross (A - B) (D - B) * cross (C - D) (D - B) < 0 := by
    have h1 : cross (A - B) (D - B) = -turn A B D := by
      simp [turn, cross]; ring
    have h2 : cross (C - D) (D - B) = turn B C D := by
      simp [turn, cross]; ring
    rw [h1, h2]
    have hss := turn_ABD_BCD_same_sign hconv
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hd := dist_sq_of_perp_opposite (P := B) (Q := A) (R := D) (S := C) hp1 hp2 hsign
  have hd' : len A C ^ 2 = len B D ^ 2 + (len B A + len D C) ^ 2 := by
    simpa [len, dist_comm] using hd
  have hpair8' : len B A + len D C = 8 := by
    simpa [len, dist_comm, add_comm] using hpair8
  exact len_eq_eight_sqrt_two_of_sq hd' hBD8 hpair8'

private lemma case4 {A B C D : Plane} (hconv : convexQuad A B C D)
    (harea : quadArea A B C D = 32)
    (hsum : len B C + len D A + len B D = 16) :
    len A C = 8 * Real.sqrt 2 := by
  have h64 : |turn A B D| + |turn B C D| = 64 := by
    have h := harea
    rw [quadArea_eq_abs_turns_BD hconv] at h
    linarith
  have hle1 : |turn A B D| ≤ len A D * len B D := abs_turn_le_AD_BD A B D
  have hle2 : |turn B C D| ≤ len B C * len B D := abs_turn_le B C D
  have hx0 : 0 ≤ len B D := by rw [len]; exact dist_nonneg
  have hy0 : 0 ≤ len B C + len D A := by
    have h1 : 0 ≤ len B C := by rw [len]; exact dist_nonneg
    have h2 : 0 ≤ len D A := by rw [len]; exact dist_nonneg
    linarith
  have hsum' : len B D + (len B C + len D A) = 16 := by linarith
  have hDA : len A D = len D A := by rw [len, len, dist_comm]
  have hprod64 : 64 ≤ len B D * (len B C + len D A) := by
    have h : |turn A B D| + |turn B C D| ≤
        len A D * len B D + len B C * len B D := by linarith
    have hEq : len A D * len B D + len B C * len B D =
        len B D * (len B C + len D A) := by
      rw [hDA]; ring
    rw [hEq] at h
    linarith
  obtain ⟨hBD8, hpair8⟩ := diag_eq_eight hx0 hy0 hsum' hprod64
  have hsum_eq : len A D * len B D + len B C * len B D = 64 := by
    have hEq : len A D * len B D + len B C * len B D =
        len B D * (len B C + len D A) := by
      rw [hDA]; ring
    rw [hEq, hBD8, hpair8]
    norm_num
  have e1 : |turn A B D| = len A D * len B D := by linarith
  have e2 : |turn B C D| = len B C * len B D := by linarith
  have e1' : |turn A B D| = len D A * len D B := by
    simpa [len, dist_comm, mul_comm] using e1
  have hp1 : dot (A - D) (B - D) = 0 := dot_eq_zero_of_turn_eq_at_Z e1'
  have hpc : dot (C - B) (D - B) = 0 := dot_eq_zero_of_turn_eq_at_X e2
  have hp2 : dot (C - B) (B - D) = 0 := by
    have h1 : B - D = -(D - B) := by abel
    rw [h1, dot_neg_right, hpc, neg_zero]
  have hsign : cross (A - D) (B - D) * cross (C - B) (B - D) < 0 := by
    have h1 : cross (A - D) (B - D) = turn A B D := by
      simp [turn, cross]; ring
    have h2 : cross (C - B) (B - D) = -turn B C D := by
      simp [turn, cross]; ring
    rw [h1, h2]
    have hss := turn_ABD_BCD_same_sign hconv
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> nlinarith
  have hd := dist_sq_of_perp_opposite (P := D) (Q := A) (R := B) (S := C) hp1 hp2 hsign
  have hpair8' : len D A + len B C = 8 := by
    rw [add_comm]; exact hpair8
  have hBD8' : len D B = 8 := by
    simpa [len, dist_comm] using hBD8
  exact len_eq_eight_sqrt_two_of_sq (P := D) (Q := A) (R := B) (S := C) hd hBD8' hpair8'

private lemma len_pt (x1 y1 x2 y2 : ℝ) :
    len (pt x1 y1) (pt x2 y2) = Real.sqrt ((x1 - x2) ^ 2 + (y1 - y2) ^ 2) := by
  rw [len, dist_eq_norm]
  have hsq : ‖pt x1 y1 - pt x2 y2‖ ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [pt]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma len_pt_eq_of_sq {x1 y1 x2 y2 r : ℝ} (hr : 0 ≤ r)
    (h : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = r ^ 2) :
    len (pt x1 y1) (pt x2 y2) = r := by
  have hsq : (len (pt x1 y1) (pt x2 y2)) ^ 2 = r ^ 2 := by
    rw [len_pt, Real.sq_sqrt (by positivity), h]
  exact (sq_eq_sq₀ (by rw [len]; exact dist_nonneg) hr).mp hsq

public theorem imo_1976_p1 : statement := by
  intro L
  constructor
  · rintro ⟨A, B, C, D, hconv, harea, hdisj⟩
    rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]
      exact case1 hconv harea h1
    · rw [← h2]
      exact case3 hconv harea h1
    · rw [← h2]
      exact case2 hconv harea h1
    · rw [← h2]
      exact case4 hconv harea h1
  · intro hL
    let A : Plane := pt 0 0
    let B : Plane := pt 0 4
    let C : Plane := pt 8 0
    let D : Plane := pt 8 (-4)
    have hconv : convexQuad A B C D := by
      right
      simp [turn, cross, A, B, C, D, pt]
      norm_num
    have harea : quadArea A B C D = 32 := by
      simp [quadArea, signedDoubleArea, turn, cross, A, B, C, D, pt]
      norm_num
    have hAB : len A B = 4 := by
      exact len_pt_eq_of_sq (x1 := 0) (y1 := 0) (x2 := 0) (y2 := 4) (r := 4)
        (by norm_num) (by norm_num)
    have hCD : len C D = 4 := by
      exact len_pt_eq_of_sq (x1 := 8) (y1 := 0) (x2 := 8) (y2 := -4) (r := 4)
        (by norm_num) (by norm_num)
    have hAC : len A C = 8 := by
      exact len_pt_eq_of_sq (x1 := 0) (y1 := 0) (x2 := 8) (y2 := 0) (r := 8)
        (by norm_num) (by norm_num)
    have hBD : len B D = 8 * Real.sqrt 2 := by
      exact len_pt_eq_of_sq (x1 := 0) (y1 := 4) (x2 := 8) (y2 := -4) (r := 8 * Real.sqrt 2)
        (by positivity)
        (by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num)
    refine ⟨A, B, C, D, hconv, harea, Or.inl ?_⟩
    constructor
    · rw [hAB, hCD, hAC]
      norm_num
    · rw [hBD, hL]

end Imo1976P1
