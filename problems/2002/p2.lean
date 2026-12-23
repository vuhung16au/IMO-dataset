/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2002/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2002P2` -> `Imo2002P2`; `public theorem main`
-> `public theorem imo_2002_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module

open scoped RealInnerProductSpace

set_option maxHeartbeats 2000000

namespace Imo2002P2

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = (1 - t) • A + t • B

/-- The ordinary (non-oriented) angle `∠PVQ` with vertex `V`. -/
@[expose] public noncomputable def angleAt (V P Q : Plane) : ℝ :=
  InnerProductGeometry.angle (P - V) (Q - V)

/-- The incenter of a nondegenerate triangle `ABC`, written as the usual
side-length-weighted affine combination
`(|BC| A + |CA| B + |AB| C) / (|BC| + |CA| + |AB|)`.
For a nondegenerate triangle this is the intersection of the internal angle
bisectors and is equidistant from the three sides. -/
@[expose] public noncomputable def incenter (A B C : Plane) : Plane :=
  (1 / (dist B C + dist C A + dist A B)) •
    ((dist B C) • A + (dist C A) • B + (dist A B) • C)

/-- Complete statement of IMO 2002 Problem 2 in the coordinate model of the
Euclidean plane.

The circle has center `O` and radius `r > 0`; `B` and `C` are antipodal
points of the circle with `O` their midpoint. The point `A` lies on the
circle, `A ≠ B` (a nondegeneracy needed for the minor arc `AB` to have a
midpoint), and `∠AOC > 60°`. The angle condition is encoded as
`Real.pi / 3 < angleAt O A C`. Here `angleAt V P Q` computes the ordinary
angle with vertex `V`; thus this call is the official angle at `O` between
`OA` and `OC`.

`E` and `F` are the two points where the perpendicular bisector of `AO`
meets the circle. Equivalently, `E,F` lie on the circle and are both
equidistant from `A` and `O`; because `E ≠ F`, the line `EF` is that
perpendicular bisector. The point `D` is the midpoint of the minor arc
`AB`: it lies on the circle, has `DA = DB`, and lies on the side of the
chord `AB` opposite to `C` (the product of the two orientations is negative).
The point `J` lies on the line `AC` and `OJ` is parallel to `AD`
(`cross (J - O) (D - A) = 0`). The conclusion is `J = incenter C E F`, using
the side-length formula for the incenter. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (O : Plane) (r : ℝ) (A B C D E F J : Plane),
    0 < r →
    dist O B = r →
    dist O C = r →
    O = midpoint B C →
    dist O A = r →
    A ≠ B →
    Real.pi / 3 < angleAt O A C →
    dist O D = r →
    dist D A = dist D B →
    (cross (B - A) (C - A)) * (cross (B - A) (D - A)) < 0 →
    dist O E = r →
    dist O F = r →
    dist A E = r →
    dist A F = r →
    E ≠ F →
    onLine A C J →
    cross (J - O) (D - A) = 0 →
    J = incenter C E F

/-! ### Proof-stage auxiliary elementary vector facts -/

private noncomputable def mk (x y : ℝ) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

private noncomputable def rot90 (u : Plane) : Plane := mk (-u 1) (u 0)

private def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

private def normsq (u : Plane) : ℝ := u 0 ^ 2 + u 1 ^ 2

private lemma inner_eq (u v : Plane) : ⟪u, v⟫ = dot u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma normsq_eq_dot (u : Plane) : normsq u = dot u u := by
  simp [normsq, dot]; ring

private lemma dot_self_eq_normsq (u : Plane) : dot u u = normsq u := by
  simp [dot, normsq]; ring

private lemma norm_sq_eq_normsq (u : Plane) : ‖u‖ ^ 2 = normsq u := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [normsq, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    positivity

private lemma dist_sq_eq_normsq (u v : Plane) : dist u v ^ 2 = normsq (u - v) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp [normsq, Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    positivity

private lemma dist_eq_sqrt_normsq (u v : Plane) : dist u v = Real.sqrt (normsq (u - v)) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  congr 1
  simp [normsq, Fin.sum_univ_two]

private lemma normsq_nonneg (u : Plane) : 0 ≤ normsq u := by
  unfold normsq
  positivity

private lemma normsq_eq_zero_iff (u : Plane) : normsq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h' : u 0 ^ 2 + u 1 ^ 2 = 0 := by simpa [normsq] using h
    have h0sq : u 0 ^ 2 = 0 := by nlinarith [sq_nonneg (u 1), sq_nonneg (u 0)]
    have h1sq : u 1 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h0 : u 0 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h0sq
    have h1 : u 1 = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h1sq
    ext i
    fin_cases i <;> simp [h0, h1]
  · intro h
    rw [h]
    simp [normsq]

private lemma normsq_add (u v : Plane) :
    normsq (u + v) = normsq u + normsq v + 2 * dot u v := by
  simp [normsq, dot]; ring

private lemma normsq_sub (u v : Plane) :
    normsq (u - v) = normsq u + normsq v - 2 * dot u v := by
  simp [normsq, dot]; ring

private lemma normsq_smul (c : ℝ) (u : Plane) : normsq (c • u) = c ^ 2 * normsq u := by
  simp [normsq]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp [dot]; ring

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

private lemma cross_skew (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private lemma rot90_apply_0 (u : Plane) : rot90 u 0 = -u 1 := by simp [rot90, mk]
private lemma rot90_apply_1 (u : Plane) : rot90 u 1 = u 0 := by simp [rot90, mk]

private lemma rot90_add (u v : Plane) : rot90 (u + v) = rot90 u + rot90 v := by
  ext i
  fin_cases i
  · simp [rot90, mk]; ring
  · simp [rot90, mk]

private lemma rot90_sub (u v : Plane) : rot90 (u - v) = rot90 u - rot90 v := by
  ext i
  fin_cases i
  · simp [rot90, mk]; ring
  · simp [rot90, mk]

private lemma rot90_smul (c : ℝ) (u : Plane) : rot90 (c • u) = c • rot90 u := by
  ext i; fin_cases i <;> simp [rot90, mk]

private lemma rot90_rot90 (u : Plane) : rot90 (rot90 u) = -u := by
  ext i; fin_cases i <;> simp [rot90, mk]

private lemma normsq_rot90 (u : Plane) : normsq (rot90 u) = normsq u := by
  simp [normsq, rot90, mk]; ring

private lemma dot_self_rot90 (u : Plane) : dot u (rot90 u) = 0 := by
  simp [dot, rot90, mk]; ring

private lemma dot_rot90_self (u : Plane) : dot (rot90 u) u = 0 := by
  rw [dot_comm, dot_self_rot90]

private lemma dot_rot90 (u v : Plane) : dot u (rot90 v) = -cross u v := by
  simp [dot, cross, rot90, mk]; ring

private lemma dot_rot90_left (u v : Plane) : dot (rot90 u) v = cross u v := by
  simp [dot, cross, rot90, mk]; ring

private lemma dot_rot90_rot90 (u v : Plane) : dot (rot90 u) (rot90 v) = dot u v := by
  simp [dot, rot90, mk]; ring

private lemma cross_rot90_left (u v : Plane) : cross (rot90 u) v = -dot u v := by
  simp [cross, dot, rot90, mk]; ring

private lemma cross_rot90_right (u v : Plane) : cross u (rot90 v) = dot u v := by
  simp [cross, dot, rot90, mk]

private lemma cross_rot90_rot90 (u v : Plane) : cross (rot90 u) (rot90 v) = cross u v := by
  simp [cross, rot90, mk]; ring

private lemma lagrange_plane (u v : Plane) :
    normsq u * normsq v - dot u v * dot u v = cross u v ^ 2 := by
  simp [normsq, dot, cross]; ring

private lemma decomp (w z : Plane) (hz : normsq z ≠ 0) :
    w = (dot w z / normsq z) • z + (dot w (rot90 z) / normsq z) • rot90 z := by
  have hz' : z 0 ^ 2 + z 1 ^ 2 ≠ 0 := by simpa [normsq] using hz
  ext i
  fin_cases i <;> simp [dot, normsq, rot90, mk] <;> field_simp [hz'] <;> ring

private lemma orthogonal_eq_smul_rot90 {u v : Plane} (hu : normsq u ≠ 0)
    (h : dot u v = 0) : ∃ c : ℝ, v = c • rot90 u := by
  refine ⟨dot v (rot90 u) / normsq u, ?_⟩
  have hdecomp := decomp v u hu
  rw [show dot v u = 0 by rw [dot_comm, h], zero_div, zero_smul, zero_add] at hdecomp
  exact hdecomp

private lemma normsq_of_dist_zero_eq_one {u : Plane} (h : dist 0 u = 1) :
    normsq u = 1 := by
  have h1 := dist_sq_eq_normsq 0 u
  rw [h] at h1
  norm_num at h1
  have h2 : normsq (-u) = normsq u := by simp [normsq]
  rw [h2] at h1
  exact h1.symm

private lemma dot_eq_half_of_unit_dist {u v : Plane} (hu : normsq u = 1)
    (hv : normsq v = 1) (h : dist u v = 1) : dot u v = 1 / 2 := by
  have h1 := dist_sq_eq_normsq u v
  rw [h] at h1
  norm_num at h1
  rw [normsq_sub, hu, hv] at h1
  linarith

private lemma mid_eq_neg {B C : Plane} (h : (0 : Plane) = midpoint B C) : C = -B := by
  unfold midpoint at h
  have h2 := congrArg (fun v : Plane => (2 : ℝ) • v) h
  simp only [smul_zero, smul_smul] at h2
  norm_num at h2
  have hBC : B + C = 0 := h2.symm
  rw [eq_neg_iff_add_eq_zero]
  simpa [add_comm] using hBC

private lemma angle_gt_gives_x {A B C : Plane} (hA : dist 0 A = 1)
    (hB : dist 0 B = 1) (_hC : dist 0 C = 1) (hBC : C = -B)
    (hangle : Real.pi / 3 < angleAt 0 A C) : -1 / 2 < dot A B := by
  have hAn : normsq A = 1 := normsq_of_dist_zero_eq_one hA
  have hBn : normsq B = 1 := normsq_of_dist_zero_eq_one hB
  have hnormA : ‖A‖ = 1 := by
    have := norm_sq_eq_normsq A
    rw [hAn] at this
    nlinarith [norm_nonneg A]
  have hnormB : ‖B‖ = 1 := by
    have := norm_sq_eq_normsq B
    rw [hBn] at this
    nlinarith [norm_nonneg B]
  have hcos : Real.cos (angleAt 0 A C) = -dot A B := by
    unfold angleAt
    rw [InnerProductGeometry.cos_angle]
    have hsub : A - 0 = A := sub_zero A
    have hsubC : C - 0 = C := sub_zero C
    rw [hsub, hsubC, hBC]
    have hdotC : dot A (-B) = -dot A B := by
      rw [show -B = (-1 : ℝ) • B by simp]
      rw [dot_smul_right]
      ring
    have hinnerC : ⟪A, -B⟫ = -dot A B := by
      rw [inner_eq, hdotC]
    rw [hinnerC]
    have hnormC : ‖-B‖ = 1 := by simp [hnormB]
    rw [hnormA, hnormC]
    ring
  have hlt : Real.cos (angleAt 0 A C) < 1 / 2 := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (x := Real.pi / 3)
      (y := angleAt 0 A C) (by linarith [Real.pi_pos])
      (InnerProductGeometry.angle_le_pi (A - 0) (C - 0)) hangle
    simpa [Real.cos_pi_div_three] using hc
  rw [hcos] at hlt
  linarith

private lemma basis_decomp_AB {A B : Plane} (hA : normsq A = 1) (hB : normsq B = 1) :
    A = (dot A B) • B + (cross B A) • rot90 B ∧
    (dot A B) ^ 2 + (cross B A) ^ 2 = 1 := by
  have hB0 : B 0 ^ 2 + B 1 ^ 2 = 1 := by simpa [normsq] using hB
  have hA0 : A 0 ^ 2 + A 1 ^ 2 = 1 := by simpa [normsq] using hA
  constructor
  · ext i
    fin_cases i
    · simp [dot, cross, rot90, mk]
      have h : (A 0 * B 0 + A 1 * B 1) * B 0 + -((B 0 * A 1 - B 1 * A 0) * B 1) =
          A 0 * (B 0 ^ 2 + B 1 ^ 2) := by ring
      rw [h, hB0]
      ring
    · simp [dot, cross, rot90, mk]
      have h : (A 0 * B 0 + A 1 * B 1) * B 1 + (B 0 * A 1 - B 1 * A 0) * B 0 =
          A 1 * (B 0 ^ 2 + B 1 ^ 2) := by ring
      rw [h, hB0]
      ring
  · simp [dot, cross] at *
    have h : (A 0 * B 0 + A 1 * B 1) ^ 2 + (B 0 * A 1 - B 1 * A 0) ^ 2 =
        (A 0 ^ 2 + A 1 ^ 2) * (B 0 ^ 2 + B 1 ^ 2) := by ring
    rw [h, hA0, hB0]
    ring

private lemma AB_parallel_rot90 {A B : Plane} (hA : normsq A = 1) (hB : normsq B = 1)
    (hxlo : -1 / 2 < dot A B) :
    A - B = (cross B A / (1 + dot A B)) • rot90 (A + B) := by
  set x := dot A B
  set y := cross B A
  have hx1 : 1 + x ≠ 0 := by linarith
  have hxy := basis_decomp_AB hA hB
  have hx2y2 : x ^ 2 + y ^ 2 = 1 := hxy.2
  have hAdef : A = x • B + y • rot90 B := hxy.1
  have hsum : A + B = (x + 1) • B + y • rot90 B := by
    rw [hAdef]
    ext i
    fin_cases i <;> simp [rot90, mk] <;> ring
  have hrot : rot90 (A + B) = (x + 1) • rot90 B - y • B := by
    rw [hsum, rot90_add, rot90_smul, rot90_smul, rot90_rot90]
    ext i
    fin_cases i <;> simp <;> ring
  have hcoef : y * (y / (1 + x)) = 1 - x := by
    field_simp [hx1]
    nlinarith [hx2y2]
  have hcoef2 : (y / (1 + x)) * (x + 1) = y := by
    field_simp [hx1]
    ring
  calc A - B = (x - 1) • B + y • rot90 B := by
        rw [hAdef]
        ext i
        fin_cases i <;> simp [rot90, mk] <;> ring
    _ = (y / (1 + x)) • rot90 (A + B) := by
        rw [hrot, smul_sub, smul_smul, smul_smul, hcoef2]
        have hcoef' : (y / (1 + x)) * y = 1 - x := by
          rw [mul_comm, hcoef]
        rw [hcoef']
        ext i
        fin_cases i <;> simp <;> ring

private lemma D_formula {A B C D : Plane}
    (hA : normsq A = 1) (hB : normsq B = 1) (hAB : A ≠ B)
    (hxlo : -1 / 2 < dot A B)
    (hD : normsq D = 1) (hDA : dist D A = dist D B)
    (hBC : C = -B)
    (horient : cross (B - A) (C - A) * cross (B - A) (D - A) < 0) :
    D = (1 / Real.sqrt (2 + 2 * dot A B)) • (A + B) := by
  set x := dot A B
  set y := cross B A
  set s := Real.sqrt (2 + 2 * x)
  have hxy := basis_decomp_AB hA hB
  have hx2y2 : x ^ 2 + y ^ 2 = 1 := hxy.2
  have hAdef : A = x • B + y • rot90 B := hxy.1
  have hx1pos : 0 < x + 1 := by linarith
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hAeq : A = x • B := by rw [hAdef, hy0, zero_smul, add_zero]
    have hx2 : x ^ 2 = 1 := by
      have h := congrArg normsq hAeq
      rw [hA, normsq_smul, hB, mul_one] at h
      nlinarith [h]
    have hfac : (x - 1) * (x + 1) = 0 := by nlinarith [hx2]
    have hx1eq : x = 1 := by
      have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hx1pos)
      linarith
    have hAeqB : A = B := by rw [hAeq, hx1eq]; simp
    exact hAB hAeqB
  have hy2pos : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
  have hxlt1 : x < 1 := by nlinarith [hx2y2, hy2pos]
  have hs_sq : s ^ 2 = 2 + 2 * x := Real.sq_sqrt (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_lt2 : s < 2 := by nlinarith [hs_sq, hs_pos, hxlt1]
  have hdAB : dot A B = x := rfl
  have hsum_normsq : normsq (A + B) = 2 + 2 * x := by
    rw [normsq_add, hA, hB, hdAB]
    ring
  have hDAdot : dot D A = dot D B := by
    have hsq : dist D A ^ 2 = dist D B ^ 2 := by rw [hDA]
    rw [dist_sq_eq_normsq, dist_sq_eq_normsq, normsq_sub, normsq_sub, hD, hA, hB] at hsq
    linarith
  have hDorth : dot D (A - B) = 0 := by
    rw [dot_sub_right]
    linarith
  have hcne : y / (1 + x) ≠ 0 := div_ne_zero hy_ne (by linarith)
  have hdot_rot : dot D (rot90 (A + B)) = 0 := by
    have h2 : dot D (A - B) = (y / (1 + x)) * dot D (rot90 (A + B)) := by
      rw [AB_parallel_rot90 hA hB hxlo, dot_smul_right]
    rw [hDorth] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hcne
  have hnorm_sum_ne : normsq (A + B) ≠ 0 := by
    rw [hsum_normsq]
    linarith
  let t := dot D (A + B) / normsq (A + B)
  have ht_form : D = t • (A + B) := by
    have hdec := decomp D (A + B) hnorm_sum_ne
    have hcoef0 : dot D (rot90 (A + B)) / normsq (A + B) = 0 := by
      rw [hdot_rot, zero_div]
    rw [hcoef0, zero_smul, add_zero] at hdec
    exact hdec
  have ht2s2 : t ^ 2 * s ^ 2 = 1 := by
    have h := congrArg normsq ht_form
    rw [hD, normsq_smul, hsum_normsq] at h
    rw [hs_sq]
    exact h.symm
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have ht2sq : t ^ 2 = 1 / s ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hs_ne)]
    exact ht2s2
  have ht2 : t ^ 2 = (1 / s) ^ 2 := by
    rw [ht2sq, div_pow, one_pow]
  have ht_cases : t = 1 / s ∨ t = -1 / s := by
    have h := sq_eq_sq_iff_eq_or_eq_neg.mp ht2
    rcases h with h | h
    · left; exact h
    · right; simpa [neg_div] using h
  have hB0 : B 0 ^ 2 + B 1 ^ 2 = 1 := by simpa [normsq] using hB
  have hBA : B - A = (1 - x) • B - y • rot90 B := by
    rw [hAdef]
    ext i
    fin_cases i <;> simp [rot90, mk] <;> ring
  have hCA : C - A = (-(1 + x)) • B - y • rot90 B := by
    rw [hBC, hAdef]
    ext i
    fin_cases i <;> simp [rot90, mk] <;> ring
  have hDA' : D - A = ((t - 1) * x + t) • B + ((t - 1) * y) • rot90 B := by
    rw [ht_form, hAdef]
    ext i
    fin_cases i <;> simp [rot90, mk] <;> ring
  have hcross1' : cross (B - A) (C - A) = -2 * y * normsq B := by
    rw [hBA, hCA]
    simp [cross, rot90, mk, normsq]
    ring
  have hcross2' : cross (B - A) (D - A) = y * (2 * t - 1) * normsq B := by
    rw [hBA, hDA']
    simp [cross, rot90, mk, normsq]
    ring
  rw [hcross1', hcross2', hB] at horient
  have ht_pos : 0 < 2 * t - 1 := by
    have hsimp : (-2 * y * 1) * (y * (2 * t - 1) * 1) = -2 * y ^ 2 * (2 * t - 1) := by ring
    rw [hsimp] at horient
    have hneg : -2 * y ^ 2 < 0 := by nlinarith [hy2pos]
    by_contra hnot
    have hle : 2 * t - 1 ≤ 0 := le_of_not_gt hnot
    have hprod_nonneg : 0 ≤ (-2 * y ^ 2) * (2 * t - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (le_of_lt hneg) hle
    linarith
  rcases ht_cases with ht1 | htneg
  · rw [ht1] at ht_form
    exact ht_form
  · exfalso
    have hlt : 2 * (-1 / s) - 1 < 0 := by
      have hspos : 0 < 1 / s := by positivity
      have hneg : -1 / s = -(1 / s) := by ring
      rw [hneg]
      nlinarith
    rw [htneg] at ht_pos
    linarith

private noncomputable def E0 (A : Plane) : Plane :=
  (1 / 2 : ℝ) • A + (Real.sqrt 3 / 2) • rot90 A

private noncomputable def F0 (A : Plane) : Plane :=
  (1 / 2 : ℝ) • A - (Real.sqrt 3 / 2) • rot90 A

private lemma eq_E0_or_F0 {A P : Plane} (hA : normsq A = 1)
    (hP : dist 0 P = 1) (hPA : dist A P = 1) :
    P = E0 A ∨ P = F0 A := by
  have hPn : normsq P = 1 := normsq_of_dist_zero_eq_one hP
  have hAP : dot A P = 1 / 2 := dot_eq_half_of_unit_dist hA hPn hPA
  have hAP' : dot P A = 1 / 2 := by rw [dot_comm, hAP]
  let w := P - (1 / 2 : ℝ) • A
  have hwnorm : normsq w = 3 / 4 := by
    dsimp [w]
    rw [normsq_sub, normsq_smul, hPn, hA, dot_smul_right, hAP']
    norm_num
  have hwdot : dot w A = 0 := by
    dsimp [w]
    rw [dot_sub_left, dot_smul_left, hAP', dot_self_eq_normsq, hA]
    norm_num
  have hdecomp := decomp w A (by rw [hA]; norm_num)
  rw [hwdot, hA] at hdecomp
  norm_num at hdecomp
  set c := dot w (rot90 A) with hcdef
  have hw_eq : w = c • rot90 A := by
    simpa [c] using hdecomp
  have hc2 : c ^ 2 = 3 / 4 := by
    have h := congrArg normsq hw_eq
    rw [hwnorm, normsq_smul, normsq_rot90, hA, mul_one] at h
    exact h.symm
  have hsqrt3sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : c ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    rw [div_pow, hsqrt3sq]
    norm_num
    exact hc2
  have hPw : P = w + (1 / 2 : ℝ) • A := by
    dsimp [w]
    rw [sub_add_cancel]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hc | hc
  · left
    rw [hPw, hw_eq, hc, add_comm]
    rfl
  · right
    rw [hPw, hw_eq, hc]
    ext i
    fin_cases i <;> simp [F0, rot90, mk] <;> ring

private lemma E0_ne_F0 {A : Plane} (hA : normsq A = 1) : E0 A ≠ F0 A := by
  intro h
  have hdiff : E0 A - F0 A = Real.sqrt 3 • rot90 A := by
    ext i
    fin_cases i <;> simp [E0, F0, rot90, mk] <;> ring
  have hnormsq : normsq (E0 A - F0 A) = 3 := by
    rw [hdiff, normsq_smul, normsq_rot90, hA, mul_one]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hzero : normsq (E0 A - F0 A) = 0 := by
    rw [h, sub_self]
    simp [normsq]
  rw [hnormsq] at hzero
  norm_num at hzero

private lemma incenter_symm (X Y Z : Plane) : incenter X Y Z = incenter X Z Y := by
  unfold incenter
  rw [dist_comm Z Y, dist_comm Y X, dist_comm Z X, dist_comm X Z]
  ext i
  fin_cases i <;> simp <;> ring

private lemma normsq_E0 {A : Plane} (hA : normsq A = 1) : normsq (E0 A) = 1 := by
  unfold E0
  rw [normsq_add, normsq_smul, normsq_smul, normsq_rot90, hA,
    dot_smul_left, dot_smul_right, dot_self_rot90]
  have hc2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hc2]
  norm_num

private lemma normsq_F0 {A : Plane} (hA : normsq A = 1) : normsq (F0 A) = 1 := by
  unfold F0
  rw [normsq_sub, normsq_smul, normsq_smul, normsq_rot90, hA,
    dot_smul_left, dot_smul_right, dot_self_rot90]
  have hc2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [hc2]
  norm_num


private lemma incenter_E0_F0 {A B : Plane} (hA : normsq A = 1) (hB : normsq B = 1)
    (hxlo : -1 / 2 < dot A B) :
    incenter (-B) (E0 A) (F0 A) =
      A - (1 / Real.sqrt (2 + 2 * dot A B)) • (A + B) := by
  set x := dot A B
  set y := cross B A
  set c := Real.sqrt 3
  set s := Real.sqrt (2 + 2 * x)
  have hc2 : c ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 + 2 * x := Real.sq_sqrt (by linarith)
  have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hxy := basis_decomp_AB hA hB
  have hx2y2 : x ^ 2 + y ^ 2 = 1 := hxy.2
  have hAdef : A = x • B + y • rot90 B := hxy.1
  have hE0n : normsq (E0 A) = 1 := normsq_E0 hA
  have hF0n : normsq (F0 A) = 1 := normsq_F0 hA
  have hE0B : dot (E0 A) B = x / 2 - c * y / 2 := by
    unfold E0
    rw [dot_add_left, dot_smul_left, dot_smul_left, dot_rot90_left]
    rw [show dot A B = x from rfl, cross_skew, show cross B A = y from rfl]
    ring
  have hF0B : dot (F0 A) B = x / 2 + c * y / 2 := by
    unfold F0
    rw [dot_sub_left, dot_smul_left, dot_smul_left, dot_rot90_left]
    rw [show dot A B = x from rfl, cross_skew, show cross B A = y from rfl]
    ring
  let u := dist (-B) (E0 A)
  let v := dist (F0 A) (-B)
  let w := dist (E0 A) (F0 A)
  have hu2 : u ^ 2 = 2 + x - c * y := by
    dsimp [u]
    rw [dist_comm, dist_sq_eq_normsq,
      show E0 A - (-B) = E0 A + B by ext i; fin_cases i <;> simp]
    rw [normsq_add, hE0n, hB, hE0B]
    ring
  have hv2 : v ^ 2 = 2 + x + c * y := by
    dsimp [v]
    rw [dist_sq_eq_normsq,
      show F0 A - (-B) = F0 A + B by ext i; fin_cases i <;> simp]
    rw [normsq_add, hF0n, hB, hF0B]
    ring
  have hw : w = c := by
    dsimp [w]
    rw [dist_eq_sqrt_normsq]
    have hdiff : E0 A - F0 A = c • rot90 A := by
      unfold E0 F0
      ext i
      fin_cases i <;> simp [rot90, mk] <;> ring
    rw [hdiff, normsq_smul, normsq_rot90, hA, mul_one, hc2]
  have huv_sq : (u * v) ^ 2 = (2 * x + 1) ^ 2 := by
    have hsq : (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
    rw [hsq, hu2, hv2]
    nlinarith [hx2y2, hc2]
  have huv_nonneg : 0 ≤ u * v := mul_nonneg dist_nonneg dist_nonneg
  have h2x1_pos : 0 < 2 * x + 1 := by linarith
  have huv : u * v = 2 * x + 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with h | h
    · exact h
    · exfalso
      nlinarith [huv_nonneg, h2x1_pos]
  have huv_sum_sq : (u + v) ^ 2 = (c * s) ^ 2 := by
    have hsq : (u + v) ^ 2 = u ^ 2 + v ^ 2 + 2 * (u * v) := by ring
    rw [hsq, hu2, hv2, huv]
    rw [mul_pow, hc2, hs2]
    ring
  have huv_sum_nonneg : 0 ≤ u + v := add_nonneg dist_nonneg dist_nonneg
  have hcs_pos : 0 < c * s := mul_pos hcpos hspos
  have huv_sum : u + v = c * s := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sum_sq with h | h
    · exact h
    · exfalso
      nlinarith [huv_sum_nonneg, hcs_pos]
  have hvusub : v - u = 2 * y / s := by
    have hprod : (v - u) * (v + u) = 2 * c * y := by
      have hsq : (v - u) * (v + u) = v ^ 2 - u ^ 2 := by ring
      rw [hsq, hv2, hu2]
      ring
    have huv_sum' : v + u = c * s := by rw [add_comm, huv_sum]
    rw [huv_sum'] at hprod
    have hcne : c ≠ 0 := ne_of_gt hcpos
    have hsne : s ≠ 0 := ne_of_gt hspos
    rw [eq_div_iff hsne]
    have h1 : c * ((v - u) * s) = c * (2 * y) := by
      calc c * ((v - u) * s) = (v - u) * (c * s) := by ring
        _ = 2 * c * y := hprod
        _ = c * (2 * y) := by ring
    exact mul_left_cancel₀ hcne h1
  have hJA : rot90 A = x • rot90 B - y • B := by
    have h := congrArg rot90 hAdef
    rw [rot90_add, rot90_smul, rot90_smul, rot90_rot90] at h
    simpa [sub_eq_add_neg] using h
  have hyJA : y • rot90 A = x • A - B := by
    rw [hJA, hAdef]
    have hcoef : x ^ 2 - 1 = -(y ^ 2) := by linarith [hx2y2]
    have h1 : y • (x • rot90 B - y • B) = (x * y) • rot90 B + (-(y ^ 2)) • B := by
      module
    have h2 : x • (x • B + y • rot90 B) - B = (x * y) • rot90 B + (x ^ 2 - 1) • B := by
      module
    rw [h1, h2, hcoef]
  let u' := u
  let D := w + v + u'
  let N := w • (-B) + v • E0 A + u' • F0 A
  let j := A - (1 / s) • (A + B)
  have hDval : D = c * (1 + s) := by
    dsimp [D, u']
    rw [hw]
    have huv_sum' : v + u = c * s := by rw [add_comm, huv_sum]
    calc c + v + u = c + (v + u) := by ring
      _ = c + c * s := by rw [huv_sum']
      _ = c * (1 + s) := by ring
  have hDne : D ≠ 0 := by
    rw [hDval]
    positivity
  have hu_eq : u' = (c * s - 2 * y / s) / 2 := by
    dsimp [u']
    linarith
  have hv_eq : v = (c * s + 2 * y / s) / 2 := by
    linarith
  have hN : N = c • (-B + (s / 2) • A + (y / s) • rot90 A) := by
    dsimp [N]
    rw [hw]
    unfold E0 F0
    rw [hu_eq, hv_eq]
    module
  have hDN : D • j = N := by
    have hyJA' : (y / s) • rot90 A = (1 / s) • (x • A - B) := by
      rw [← hyJA]
      module
    rw [hDval, hN, hyJA']
    dsimp [j]
    rw [← smul_smul]
    apply smul_right_injective Plane (ne_of_gt hcpos)
    rw [smul_sub, smul_smul]
    have hcoef : (1 + s) * (1 / s) = 1 + 1 / s := by
      field_simp [ne_of_gt hspos]
      ring
    rw [hcoef]
    have hx_eq : x = s ^ 2 / 2 - 1 := by linarith [hs2]
    rw [hx_eq]
    ext i
    fin_cases i <;> simp <;> field_simp [ne_of_gt hspos] <;> ring
  have hin : incenter (-B) (E0 A) (F0 A) = (1 / D) • N := rfl
  rw [hin, ← hDN, smul_smul, one_div_mul_cancel hDne, one_smul]


private lemma cross_BA_ne_zero {A B : Plane} (hA : normsq A = 1) (hB : normsq B = 1)
    (hAB : A ≠ B) (hxlo : -1 / 2 < dot A B) : cross B A ≠ 0 := by
  intro hy0
  set x := dot A B
  have hxy := basis_decomp_AB hA hB
  have hAdef : A = x • B + (cross B A) • rot90 B := hxy.1
  have hAeq : A = x • B := by rw [hAdef, hy0, zero_smul, add_zero]
  have hx2 : x ^ 2 = 1 := by
    have h := congrArg normsq hAeq
    rw [hA, normsq_smul, hB, mul_one] at h
    nlinarith [h]
  have hx1pos : 0 < x + 1 := by linarith
  have hfac : (x - 1) * (x + 1) = 0 := by nlinarith [hx2]
  have hx1 : x = 1 := by
    have := (mul_eq_zero.mp hfac).resolve_right (ne_of_gt hx1pos)
    linarith
  have hAeqB : A = B := by rw [hAeq, hx1]; simp
  exact hAB hAeqB

private lemma J_formula {A B C D J : Plane}
    (hA : normsq A = 1) (hB : normsq B = 1) (hAB : A ≠ B)
    (hxlo : -1 / 2 < dot A B)
    (hD : normsq D = 1) (hDA : dist D A = dist D B)
    (hBC : C = -B)
    (horient : cross (B - A) (C - A) * cross (B - A) (D - A) < 0)
    (hJline : onLine A C J) (hJpar : cross J (D - A) = 0) :
    J = A - (1 / Real.sqrt (2 + 2 * dot A B)) • (A + B) := by
  set x := dot A B
  set y := cross B A
  set s := Real.sqrt (2 + 2 * x)
  have hy_ne : y ≠ 0 := cross_BA_ne_zero hA hB hAB hxlo
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hDform : D = (1 / s) • (A + B) := by
    have h := D_formula hA hB hAB hxlo hD hDA hBC horient
    simpa [s, x] using h
  obtain ⟨t, ht⟩ := hJline
  let w := A + B
  have hJ_eq : J = A - t • w := by
    rw [ht, hBC]
    dsimp [w]
    module
  have hJpar' : cross (A - t • w) ((1 / s) • w - A) = 0 := by
    rw [hJ_eq, hDform] at hJpar
    exact hJpar
  have hAw : cross A w = -y := by
    dsimp [w]
    rw [cross_add_right, cross_self, zero_add, cross_skew]
  have hcalc : cross (A - t • w) ((1 / s) • w - A) = cross A w * (1 / s - t) := by
    simp only [cross_sub_left, cross_sub_right, cross_smul_left, cross_smul_right,
      cross_self]
    rw [cross_skew w A]
    ring
  rw [hcalc, hAw] at hJpar'
  have hcne : -y ≠ 0 := neg_ne_zero.mpr hy_ne
  have hts : 1 / s - t = 0 := (mul_eq_zero.mp hJpar').resolve_left hcne
  have ht_eq : t = 1 / s := by linarith
  rw [hJ_eq, ht_eq]

private lemma incenter_of_E0_F0 {A B C E F : Plane} (_hA : normsq A = 1)
    (hBC : C = -B) (hE : E = E0 A ∨ E = F0 A) (hF : F = E0 A ∨ F = F0 A)
    (hEF : E ≠ F) :
    incenter C E F = incenter (-B) (E0 A) (F0 A) := by
  rcases hE with rfl | rfl <;> rcases hF with rfl | rfl
  · exfalso
    exact hEF rfl
  · rw [hBC]
  · rw [hBC]
    exact (incenter_symm (-B) (E0 A) (F0 A)).symm
  · exfalso
    exact hEF rfl

private lemma normalized_core {A B C D E F J : Plane}
    (hA : dist 0 A = 1) (hB : dist 0 B = 1) (hC : dist 0 C = 1)
    (hBC : (0 : Plane) = midpoint B C) (hAB : A ≠ B)
    (hangle : Real.pi / 3 < angleAt 0 A C)
    (hD : dist 0 D = 1) (hDA : dist D A = dist D B)
    (horient : cross (B - A) (C - A) * cross (B - A) (D - A) < 0)
    (hE : dist 0 E = 1) (hF : dist 0 F = 1)
    (hAE : dist A E = 1) (hAF : dist A F = 1) (hEF : E ≠ F)
    (hJline : onLine A C J) (hJpar : cross J (D - A) = 0) :
    J = incenter C E F := by
  have hAn : normsq A = 1 := normsq_of_dist_zero_eq_one hA
  have hBn : normsq B = 1 := normsq_of_dist_zero_eq_one hB
  have hBCneg : C = -B := mid_eq_neg hBC
  have hDn : normsq D = 1 := normsq_of_dist_zero_eq_one hD
  have hxlo : -1 / 2 < dot A B := angle_gt_gives_x hA hB hC hBCneg hangle
  have hJform := J_formula hAn hBn hAB hxlo hDn hDA hBCneg horient hJline hJpar
  have hEor : E = E0 A ∨ E = F0 A := eq_E0_or_F0 hAn hE hAE
  have hFor : F = E0 A ∨ F = F0 A := eq_E0_or_F0 hAn hF hAF
  have hinc1 : incenter C E F = incenter (-B) (E0 A) (F0 A) :=
    incenter_of_E0_F0 hAn hBCneg hEor hFor hEF
  have hinc2 : incenter (-B) (E0 A) (F0 A) =
      A - (1 / Real.sqrt (2 + 2 * dot A B)) • (A + B) :=
    incenter_E0_F0 hAn hBn hxlo
  rw [hinc1, hinc2]
  exact hJform


private lemma dist_unscale {O : Plane} {r : ℝ} (hr : 0 < r) (P Q : Plane) :
    dist (O + r • P) (O + r • Q) = r * dist P Q := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : O + r • P - (O + r • Q) = r • (P - Q) := by module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]

private lemma incenter_unscale {O : Plane} {r : ℝ} (hr : 0 < r) (X Y Z : Plane)
    (hS : dist Y Z + dist Z X + dist X Y ≠ 0) :
    incenter (O + r • X) (O + r • Y) (O + r • Z) = O + r • incenter X Y Z := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hd : ∀ P Q : Plane, dist (O + r • P) (O + r • Q) = r * dist P Q :=
    fun P Q => dist_unscale hr P Q
  unfold incenter
  simp only [hd]
  let A := dist Y Z
  let B := dist Z X
  let C := dist X Y
  let S := A + B + C
  have hS' : S ≠ 0 := hS
  have hsum : r * A + r * B + r * C = r * S := by
    dsimp [S]; ring
  rw [hsum]
  have hnum : (r * A) • (O + r • X) + (r * B) • (O + r • Y) +
      (r * C) • (O + r • Z) =
      (r * S) • O + r ^ 2 • (A • X + B • Y + C • Z) := by
    dsimp [S]
    module
  rw [hnum]
  have hcoef1 : (1 / (r * S)) * (r * S) = 1 := by
    field_simp [hrne, hS']
  have hcoef2 : (1 / (r * S)) * r ^ 2 = r * (1 / S) := by
    field_simp [hrne, hS']
  rw [smul_add, smul_smul, smul_smul, hcoef1, hcoef2, one_smul]
  congr 1
  rw [smul_smul]


private lemma unscale_scale {O : Plane} {r : ℝ} (hr : r ≠ 0) (P : Plane) :
    O + r • ((1 / r) • (P - O)) = P := by
  have hcoef : r * (1 / r) = 1 := by field_simp [hr]
  rw [smul_smul, hcoef, one_smul]
  module

public theorem imo_2002_p2 : statement := by
  intro O r A B C D E F J hr hOB hOC hOBC hOA hAB hangle hOD hDA horient
    hOE hOF hAE hAF hEF hJline hJpar
  let a := (1 / r) • (A - O)
  let b := (1 / r) • (B - O)
  let c := (1 / r) • (C - O)
  let d := (1 / r) • (D - O)
  let e := (1 / r) • (E - O)
  let f := (1 / r) • (F - O)
  let j := (1 / r) • (J - O)
  have hrne : r ≠ 0 := ne_of_gt hr
  have hdist_scale : ∀ P Q : Plane,
      dist ((1 / r) • (P - O)) ((1 / r) • (Q - O)) = dist P Q / r := by
    intro P Q
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : (1 / r) • (P - O) - (1 / r) • (Q - O) = (1 / r) • (P - Q) := by
      module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    field_simp [hrne]
  have hd0 : ∀ P : Plane, dist 0 ((1 / r) • (P - O)) = dist O P / r := by
    intro P
    have hscaleO : (1 / r) • (O - O) = 0 := by simp
    rw [← hscaleO]
    exact hdist_scale O P
  have hA' : dist 0 a = 1 := by
    rw [hd0 A, hOA]
    field_simp [hrne]
  have hB' : dist 0 b = 1 := by
    rw [hd0 B, hOB]
    field_simp [hrne]
  have hC' : dist 0 c = 1 := by
    rw [hd0 C, hOC]
    field_simp [hrne]
  have hD' : dist 0 d = 1 := by
    rw [hd0 D, hOD]
    field_simp [hrne]
  have hE' : dist 0 e = 1 := by
    rw [hd0 E, hOE]
    field_simp [hrne]
  have hF' : dist 0 f = 1 := by
    rw [hd0 F, hOF]
    field_simp [hrne]
  have hBCsum : B - O + (C - O) = 0 := by
    have h2 := congrArg (fun v : Plane => (2 : ℝ) • v) hOBC
    unfold midpoint at h2
    simp only [smul_smul] at h2
    norm_num at h2
    have hBC2 : B + C = (2 : ℝ) • O := h2.symm
    have : B - O + (C - O) = B + C - (2 : ℝ) • O := by module
    rw [this, hBC2]
    module
  have hbc0 : b + c = 0 := by
    dsimp [b, c]
    have : (1 / r) • (B - O) + (1 / r) • (C - O) =
        (1 / r) • ((B - O) + (C - O)) := by module
    rw [this, hBCsum, smul_zero]
  have hBC' : (0 : Plane) = midpoint b c := by
    unfold midpoint
    rw [hbc0, smul_zero]
  have hAB' : a ≠ b := by
    intro h
    apply hAB
    have h1 : A - O = B - O := by
      apply smul_right_injective Plane (by positivity : (1 / r : ℝ) ≠ 0)
      simpa [a, b] using h
    have := congrArg (fun v : Plane => v + O) h1
    simpa using this
  have hangle_eq : angleAt 0 a c = angleAt O A C := by
    unfold angleAt
    rw [sub_zero, sub_zero]
    have h := InnerProductGeometry.angle_smul_smul (V := Plane)
      (by positivity : (1 / r : ℝ) ≠ 0) (A - O) (C - O)
    simpa [a, c] using h
  have hangle' : Real.pi / 3 < angleAt 0 a c := by
    rw [hangle_eq]
    exact hangle
  have hDA' : dist d a = dist d b := by
    dsimp [d, a, b]
    rw [hdist_scale D A, hdist_scale D B, hDA]
  have hcross_scale : ∀ P Q R S : Plane,
      cross ((1 / r) • (P - O) - (1 / r) • (Q - O))
          ((1 / r) • (R - O) - (1 / r) • (S - O)) =
        (1 / r) ^ 2 * cross (P - Q) (R - S) := by
    intro P Q R S
    have h1 : (1 / r) • (P - O) - (1 / r) • (Q - O) = (1 / r) • (P - Q) := by
      module
    have h2 : (1 / r) • (R - O) - (1 / r) • (S - O) = (1 / r) • (R - S) := by
      module
    rw [h1, h2, cross_smul_left, cross_smul_right]
    ring
  have hc_scale : cross (b - a) (c - a) = (1 / r) ^ 2 * cross (B - A) (C - A) := by
    simpa [b, a, c] using hcross_scale B A C A
  have hd_scale : cross (b - a) (d - a) = (1 / r) ^ 2 * cross (B - A) (D - A) := by
    simpa [b, a, d] using hcross_scale B A D A
  have hpos_scale : 0 < (1 / r) ^ 2 := by positivity
  have horient' : cross (b - a) (c - a) * cross (b - a) (d - a) < 0 := by
    rw [hc_scale, hd_scale]
    have heq : ((1 / r) ^ 2 * cross (B - A) (C - A)) *
        ((1 / r) ^ 2 * cross (B - A) (D - A)) =
        ((1 / r) ^ 2) ^ 2 * (cross (B - A) (C - A) * cross (B - A) (D - A)) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (by positivity) horient
  have hAE' : dist a e = 1 := by
    dsimp [a, e]
    rw [hdist_scale A E, hAE]
    field_simp [hrne]
  have hAF' : dist a f = 1 := by
    dsimp [a, f]
    rw [hdist_scale A F, hAF]
    field_simp [hrne]
  have hEF' : e ≠ f := by
    intro h
    apply hEF
    have h1 : E - O = F - O := by
      apply smul_right_injective Plane (by positivity : (1 / r : ℝ) ≠ 0)
      simpa [e, f] using h
    have := congrArg (fun v : Plane => v + O) h1
    simpa using this
  obtain ⟨t, ht⟩ := hJline
  have hJline' : onLine a c j := by
    refine ⟨t, ?_⟩
    dsimp [j, a, c]
    rw [ht]
    module
  have hJpar' : cross j (d - a) = 0 := by
    have hda : d - a = (1 / r) • (D - A) := by
      dsimp [d, a]
      module
    dsimp [j]
    rw [hda, cross_smul_left, cross_smul_right, hJpar]
    ring
  have hcore : j = incenter c e f :=
    normalized_core hA' hB' hC' hBC' hAB' hangle' hD' hDA' horient' hE' hF' hAE' hAF' hEF' hJline' hJpar'
  -- nondegeneracy of the normalized triangle `c e f`
  have hAn : normsq a = 1 := normsq_of_dist_zero_eq_one hA'
  have hBn : normsq b = 1 := normsq_of_dist_zero_eq_one hB'
  have hBCneg : c = -b := mid_eq_neg hBC'
  have hxlo : -1 / 2 < dot a b := angle_gt_gives_x hA' hB' hC' hBCneg hangle'
  have hACgt : 1 < dist a c := by
    have h1 : dist a c ^ 2 = normsq (a - c) := dist_sq_eq_normsq a c
    have h2 : normsq (a - c) = 2 + 2 * dot a b := by
      rw [show a - c = a + b by rw [hBCneg]; module]
      rw [normsq_add, hAn, hBn]
      ring
    have h3 : 1 < dist a c ^ 2 := by
      rw [h1, h2]
      linarith
    nlinarith [show 0 ≤ dist a c from dist_nonneg]
  have hce_pos : 0 < dist c e := by
    by_contra h
    have h0 : dist c e = 0 := le_antisymm (le_of_not_gt h) dist_nonneg
    have hce : c = e := dist_eq_zero.mp h0
    have : dist a e = dist a c := by rw [← hce]
    linarith
  have hcf_pos : 0 < dist c f := by
    by_contra h
    have h0 : dist c f = 0 := le_antisymm (le_of_not_gt h) dist_nonneg
    have hcf : c = f := dist_eq_zero.mp h0
    have : dist a f = dist a c := by rw [← hcf]
    linarith
  have hS : dist e f + dist f c + dist c e ≠ 0 := by
    have h1 : 0 < dist e f := dist_pos.mpr hEF'
    have h2 : 0 < dist f c := by rwa [dist_comm] at hcf_pos
    have h3 : 0 < dist c e := hce_pos
    positivity
  have hC_eq : C = O + r • c := by
    dsimp [c]
    exact (unscale_scale hrne C).symm
  have hE_eq : E = O + r • e := by
    dsimp [e]
    exact (unscale_scale hrne E).symm
  have hF_eq : F = O + r • f := by
    dsimp [f]
    exact (unscale_scale hrne F).symm
  have hinc_scale : incenter (O + r • c) (O + r • e) (O + r • f) =
      O + r • incenter c e f := incenter_unscale hr c e f hS
  rw [← hC_eq, ← hE_eq, ← hF_eq] at hinc_scale
  have hJ_unscale : J = O + r • j := by
    dsimp [j]
    exact (unscale_scale hrne J).symm
  calc J = O + r • j := hJ_unscale
    _ = O + r • incenter c e f := by rw [hcore]
    _ = incenter C E F := hinc_scale.symm

end Imo2002P2
