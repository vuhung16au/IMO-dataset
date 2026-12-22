/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1990/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1990P6` -> `Imo1990P6`; `public theorem main`
-> `public theorem imo_1990_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

namespace Imo1990P6

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The non-oriented angle `∠XVY` in radians, with `V` as its vertex. Thus the
interior angle at `V i` is `angleAt (V i) (V (i + 1989)) (V (i + 1))`, where
`i + 1989` is the predecessor modulo 1990. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The vertices are in strictly convex position in counterclockwise cyclic
order: every non-adjacent vertex is strictly to the left of every directed
edge. -/
@[expose] public def ccwConvex (V : Fin 1990 → Plane) : Prop :=
  ∀ i j : Fin 1990, j ≠ i → j ≠ i + 1 →
    0 < cross (V (i + 1) - V i) (V j - V i)

/-- The clockwise mirror of `ccwConvex`. -/
@[expose] public def cwConvex (V : Fin 1990 → Plane) : Prop :=
  ∀ i j : Fin 1990, j ≠ i → j ≠ i + 1 →
    0 < cross (V j - V i) (V (i + 1) - V i)

/-- The vertices form a strictly convex 1990-gon in cyclic order. -/
@[expose] public def convexPolygon (V : Fin 1990 → Plane) : Prop :=
  ccwConvex V ∨ cwConvex V

/-- All interior angles of the 1990-gon are equal. -/
@[expose] public noncomputable def equiangular (V : Fin 1990 → Plane) : Prop :=
  ∀ i : Fin 1990,
    angleAt (V i) (V (i + 1989)) (V (i + 1)) =
      angleAt (V 0) (V (1989 : Fin 1990)) (V 1)

/-- The 1990 side lengths are `1^2, 2^2, ..., 1990^2` in some order: there is
a permutation `σ` of `Fin 1990` such that the side from `V i` to `V (i + 1)`
has length `(σ i + 1)^2`. -/
@[expose] public noncomputable def isSquareSideLengths (V : Fin 1990 → Plane) : Prop :=
  ∃ σ : Equiv.Perm (Fin 1990),
    ∀ i : Fin 1990,
      dist (V i) (V (i + 1)) = (((σ i).val + 1 : ℕ) : ℝ) ^ 2

/-- Complete statement of IMO 1990 Problem 6.

There exists a strictly convex 1990-gon, with vertices `V : Fin 1990 → Plane`
in cyclic order, whose interior angles are all equal and whose 1990 side
lengths are the numbers `1², 2², …, 1990²` in some order. -/
@[expose] public noncomputable def statement : Prop :=
  ∃ V : Fin 1990 → Plane,
    convexPolygon V ∧ equiangular V ∧ isSquareSideLengths V

section construction

open scoped BigOperators

/-- The primitive `1990`-th root of unity used to build the polygon. -/
private noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 1990)

private lemma omega_prim : IsPrimitiveRoot omega 1990 := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp 1990 (by norm_num)

private lemma omega_pow : omega ^ 1990 = 1 := omega_prim.pow_eq_one

private lemma omega_ne_one : omega ≠ 1 := omega_prim.ne_one (by norm_num)

private lemma omega_norm : ‖omega‖ = 1 := by
  unfold omega
  have h : 2 * (Real.pi : ℂ) * Complex.I / 1990 =
      ((2 * Real.pi / 1990 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma omega_pow_norm (k : ℕ) : ‖omega ^ k‖ = 1 := by
  rw [norm_pow, omega_norm, one_pow]

private lemma omega_pow_ne_zero (k : ℕ) : omega ^ k ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [omega_pow_norm, norm_zero] at this
  exact zero_ne_one this.symm

private lemma omega_pow_half : omega ^ 995 = -1 := by
  have hsq : (omega ^ 995) ^ 2 = 1 := by
    rw [← pow_mul, omega_pow]
  have hne : omega ^ 995 ≠ 1 := by
    intro h
    have hdvd := (omega_prim.pow_eq_one_iff_dvd 995).mp h
    norm_num at hdvd
  rw [pow_two] at hsq
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact absurd h hne
  · exact h

private lemma conj_omega : (starRingEnd ℂ) omega = omega⁻¹ :=
  (Complex.inv_eq_conj omega_norm).symm

private lemma conj_omega_pow (k : ℕ) :
    (starRingEnd ℂ) (omega ^ k) = (omega ^ k)⁻¹ := by
  rw [map_pow, conj_omega, inv_pow]

/-- The prime-pairing index: for `j ∈ [0, 994]`, `kk j` runs through
`1, …, 995`. -/
private def kk (j : ℕ) : ℕ := 5 * (j % 199) + (j % 5) + 1

/-- The square root of the side length assigned to direction `i`: it runs
through `1, …, 1990` as `i` runs through `0, …, 1989`. -/
private def root (i : ℕ) : ℕ := 2 * kk (i % 995) - i % 2

private lemma kk_bounds (j : ℕ) : 1 ≤ kk j ∧ kk j ≤ 995 := by
  unfold kk
  have h1 : j % 199 < 199 := Nat.mod_lt _ (by norm_num)
  have h2 : j % 5 < 5 := Nat.mod_lt _ (by norm_num)
  omega

private lemma kk_inj {j j' : ℕ} (hj : j < 995) (hj' : j' < 995)
    (h : kk j = kk j') : j = j' := by
  unfold kk at h
  omega

private lemma root_bounds (i : ℕ) : 1 ≤ root i ∧ root i ≤ 1990 := by
  unfold root
  have h := kk_bounds (i % 995)
  have h2 : i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  omega

private lemma root_inj {i i' : ℕ} (hi : i < 1990) (hi' : i' < 1990)
    (h : root i = root i') : i = i' := by
  unfold root at h
  have ha1 := (kk_bounds (i % 995)).1
  have ha2 := (kk_bounds (i' % 995)).1
  have hpar : i % 2 = i' % 2 := by omega
  have hkk : kk (i % 995) = kk (i' % 995) := by omega
  have hj : i % 995 = i' % 995 :=
    kk_inj (by omega) (by omega) hkk
  omega

/-- The vertex-to-side-length value map, sending the `i`-th direction to
`root i - 1 ∈ {0, …, 1989}`. -/
private def permFun (i : Fin 1990) : Fin 1990 :=
  ⟨root i.val - 1, by have := (root_bounds i.val).2; omega⟩

private lemma permFun_injective : Function.Injective permFun := by
  intro a b h
  have hval : root a.val - 1 = root b.val - 1 := by
    simpa [permFun] using congrArg Fin.val h
  have hroot : root a.val = root b.val := by
    have ha := (root_bounds a.val).1
    have hb := (root_bounds b.val).1
    omega
  exact Fin.ext (root_inj a.isLt b.isLt hroot)

/-- The permutation `σ` of the statement: direction `i` is assigned the square
`(perm i + 1)²`. -/
private noncomputable def perm : Equiv.Perm (Fin 1990) :=
  Equiv.ofBijective permFun (Finite.injective_iff_bijective.mp permFun_injective)

/-- The side length attached to direction `i` before binding it to `Fin 1990`. -/
private def lenNat (i : ℕ) : ℝ := ((root i : ℕ) : ℝ) ^ 2

/-- The side length attached to direction `i` (as a real number). -/
private noncomputable def len (i : Fin 1990) : ℝ := lenNat i.val

private lemma lenNat_pos (i : ℕ) : 0 < lenNat i := by
  unfold lenNat
  have h : (0 : ℝ) < (root i : ℝ) := by
    exact_mod_cast (root_bounds i).1
  exact pow_pos h 2

private lemma len_pos (i : Fin 1990) : 0 < len i := lenNat_pos i.val

private lemma len_eq_perm_sq (i : Fin 1990) :
    len i = (((perm i).val + 1 : ℕ) : ℝ) ^ 2 := by
  have hval : (perm i).val + 1 = root i.val := by
    have h : (perm i).val = root i.val - 1 := by
      simp [perm, permFun]
    have := (root_bounds i.val).1
    omega
  unfold len lenNat
  rw [hval]

/-! ### The closure relation for the constructed side lengths -/

private lemma root_add_995 {j : ℕ} (hj : j < 995) :
    root (j + 995) = 2 * kk j - (1 - j % 2) := by
  unfold root
  have h1 : (j + 995) % 995 = j := by omega
  have h2 : (j + 995) % 2 = 1 - j % 2 := by omega
  rw [h1, h2]

private lemma root_of_lt {j : ℕ} (hj : j < 995) :
    root j = 2 * kk j - j % 2 := by
  unfold root
  have h1 : j % 995 = j := by omega
  rw [h1]

/-- Difference of the two side lengths assigned to opposite directions. -/
private lemma lenNat_sub_add_995 {j : ℕ} (hj : j < 995) :
    lenNat j - lenNat (j + 995) =
      (-1 : ℝ) ^ j * ((20 * (j % 199) + 4 * (j % 5) + 3 : ℕ) : ℝ) := by
  have hk := kk_bounds j
  have hB : ((20 * (j % 199) + 4 * (j % 5) + 3 : ℕ) : ℝ) =
      4 * (kk j : ℝ) - 1 := by
    have hnat : 20 * (j % 199) + 4 * (j % 5) + 3 = 4 * kk j - 1 := by
      unfold kk
      omega
    rw [hnat]
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * kk j)]
    push_cast
    ring
  have hpair_even : ((2 * kk j : ℕ) : ℝ) ^ 2 - ((2 * kk j - 1 : ℕ) : ℝ) ^ 2 =
      4 * (kk j : ℝ) - 1 := by
    have hcast : ((2 * kk j - 1 : ℕ) : ℝ) = 2 * (kk j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * kk j)]
      push_cast
      ring
    rw [hcast]
    push_cast
    ring
  have hpair_odd : ((2 * kk j - 1 : ℕ) : ℝ) ^ 2 - ((2 * kk j : ℕ) : ℝ) ^ 2 =
      -(4 * (kk j : ℝ) - 1) := by
    have hcast : ((2 * kk j - 1 : ℕ) : ℝ) = 2 * (kk j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * kk j)]
      push_cast
      ring
    rw [hcast]
    push_cast
    ring
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · have hrj : root j = 2 * kk j := by simpa [h0] using root_of_lt hj
    have hrj2 : root (j + 995) = 2 * kk j - 1 := by
      simpa [h0] using root_add_995 hj
    have hneg : (-1 : ℝ) ^ j = 1 :=
      Even.neg_one_pow (even_iff_two_dvd.mpr (Nat.dvd_iff_mod_eq_zero.mpr h0))
    unfold lenNat
    rw [hrj, hrj2, hpair_even, hB, hneg]
    ring
  · have hrj : root j = 2 * kk j - 1 := by simpa [h1] using root_of_lt hj
    have hrj2 : root (j + 995) = 2 * kk j := by
      simpa [h1] using root_add_995 hj
    have hneg : (-1 : ℝ) ^ j = -1 :=
      Odd.neg_one_pow (Nat.odd_iff.mpr h1)
    unfold lenNat
    rw [hrj, hrj2, hpair_odd, hB, hneg]
    ring

/-- Complex form of the opposite-direction length difference. -/
private lemma lenNat_diff_complex {j : ℕ} (hj : j < 995) :
    ((lenNat j - lenNat (j + 995) : ℝ) : ℂ) =
      ((20 * (j % 199) + 4 * (j % 5) + 3 : ℕ) : ℂ) * (-1 : ℂ) ^ j := by
  rw [lenNat_sub_add_995 hj]
  push_cast
  ring

/-- `omega` negated is a primitive `995`-th root of unity. -/
private lemma neg_omega_prim : IsPrimitiveRoot (-omega) 995 := by
  have heta : IsPrimitiveRoot (omega ^ 2) 995 :=
    omega_prim.pow (by norm_num) (by norm_num)
  have hx : (-omega) = (omega ^ 2) ^ 498 := by
    rw [← pow_mul]
    rw [show 2 * 498 = 995 + 1 by norm_num, pow_add, omega_pow_half]
    ring
  rw [hx]
  exact heta.pow_of_coprime 498 (by norm_num)

/-- Reindex a sum over `0, …, m*n-1` into `n` blocks of length `m`. -/
private lemma sum_range_blocks {M : Type*} [AddCommMonoid M] (g : ℕ → M) (m n : ℕ) :
    ∑ j ∈ Finset.range (m * n), g j =
      ∑ r ∈ Finset.range n, ∑ a ∈ Finset.range m, g (a + m * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

private lemma sum_a_vanishes :
    ∑ j ∈ Finset.range 995, ((j % 199 : ℕ) : ℂ) * (-omega) ^ j = 0 := by
  have hx := neg_omega_prim
  have h995 : 995 = 199 * 5 := by norm_num
  rw [h995, sum_range_blocks (fun j : ℕ => ((j % 199 : ℕ) : ℂ) * (-omega) ^ j) 199 5]
  have hstep : ∀ r ∈ Finset.range 5,
      ∑ a ∈ Finset.range 199,
          ((a + 199 * r) % 199 : ℕ) * (-omega) ^ (a + 199 * r) =
        (∑ a ∈ Finset.range 199, (a : ℂ) * (-omega) ^ a) *
          ((-omega) ^ 199) ^ r := by
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha199 : a < 199 := Finset.mem_range.mp ha
    have hmod : (a + 199 * r) % 199 = a := by omega
    rw [hmod, pow_add, pow_mul]
    ring
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.mul_sum]
  have hprim : IsPrimitiveRoot ((-omega) ^ 199) 5 :=
    hx.pow (by norm_num) (by norm_num : 995 = 199 * 5)
  have hgeom : ∑ r ∈ Finset.range 5, ((-omega) ^ 199) ^ r = 0 :=
    hprim.geom_sum_eq_zero (by norm_num)
  rw [hgeom, mul_zero]

private lemma sum_b_vanishes :
    ∑ j ∈ Finset.range 995, ((j % 5 : ℕ) : ℂ) * (-omega) ^ j = 0 := by
  have hx := neg_omega_prim
  have h995 : 995 = 5 * 199 := by norm_num
  rw [h995, sum_range_blocks (fun j : ℕ => ((j % 5 : ℕ) : ℂ) * (-omega) ^ j) 5 199]
  have hstep : ∀ r ∈ Finset.range 199,
      ∑ a ∈ Finset.range 5,
          ((a + 5 * r) % 5 : ℕ) * (-omega) ^ (a + 5 * r) =
        (∑ a ∈ Finset.range 5, (a : ℂ) * (-omega) ^ a) *
          ((-omega) ^ 5) ^ r := by
    intro r _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have ha5 : a < 5 := Finset.mem_range.mp ha
    have hmod : (a + 5 * r) % 5 = a := by omega
    rw [hmod, pow_add, pow_mul]
    ring
  rw [Finset.sum_congr rfl hstep]
  rw [← Finset.mul_sum]
  have hprim : IsPrimitiveRoot ((-omega) ^ 5) 199 :=
    hx.pow (by norm_num) (by norm_num : 995 = 5 * 199)
  have hgeom : ∑ r ∈ Finset.range 199, ((-omega) ^ 5) ^ r = 0 :=
    hprim.geom_sum_eq_zero (by norm_num)
  rw [hgeom, mul_zero]

private lemma sum_unit_vanishes :
    ∑ j ∈ Finset.range 995, (-omega) ^ j = 0 :=
  neg_omega_prim.geom_sum_eq_zero (by norm_num)

/-- The constructed side lengths satisfy the complex closure relation. -/
private lemma closure :
    ∑ j ∈ Finset.range 1990, (lenNat j : ℂ) * omega ^ j = 0 := by
  have hsplit :
      ∑ j ∈ Finset.range 1990, (lenNat j : ℂ) * omega ^ j =
        ∑ j ∈ Finset.range 995,
          ((lenNat j : ℂ) * omega ^ j +
            (lenNat (995 + j) : ℂ) * omega ^ (995 + j)) := by
    rw [show 1990 = 995 + 995 by norm_num, Finset.sum_range_add]
    rw [← Finset.sum_add_distrib]
  calc
    ∑ j ∈ Finset.range 1990, (lenNat j : ℂ) * omega ^ j
        = ∑ j ∈ Finset.range 995,
            (((lenNat j - lenNat (j + 995) : ℝ) : ℂ) * omega ^ j) := by
          rw [hsplit]
          apply Finset.sum_congr rfl
          intro j hj
          have hj995 : j < 995 := Finset.mem_range.mp hj
          have h995j : 995 + j = j + 995 := by omega
          have hω' : omega ^ (j + 995) = -omega ^ j := by
            rw [pow_add, omega_pow_half]
            ring
          rw [h995j, hω']
          rw [Complex.ofReal_sub]
          ring
    _ = ∑ j ∈ Finset.range 995,
          ((((20 * (j % 199) + 4 * (j % 5) + 3 : ℕ) : ℂ) * (-1 : ℂ) ^ j) *
            omega ^ j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [lenNat_diff_complex (Finset.mem_range.mp hj)]
    _ = ∑ j ∈ Finset.range 995,
          (20 * ((j % 199 : ℕ) : ℂ) + 4 * ((j % 5 : ℕ) : ℂ) + 3) *
            (-omega) ^ j := by
          apply Finset.sum_congr rfl
          intro j _
          have hpow : (-omega) ^ j = (-1 : ℂ) ^ j * omega ^ j := by
            rw [show (-omega : ℂ) = (-1) * omega by ring, mul_pow]
          rw [hpow]
          push_cast
          ring
    _ = 20 * (∑ j ∈ Finset.range 995, ((j % 199 : ℕ) : ℂ) * (-omega) ^ j) +
          4 * (∑ j ∈ Finset.range 995, ((j % 5 : ℕ) : ℂ) * (-omega) ^ j) +
          3 * (∑ j ∈ Finset.range 995, (-omega) ^ j) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = 0 := by
          rw [sum_a_vanishes, sum_b_vanishes, sum_unit_vanishes]
          ring

end construction

section polygon

open scoped BigOperators RealInnerProductSpace

/-! ### Complex coordinates for the plane -/

/-- Map a complex number `x + iy` to the point `(x, y)` of the Euclidean plane. -/
private noncomputable def toPlane (z : ℂ) : Plane := WithLp.toLp 2 ![z.re, z.im]

private lemma toPlane_zero : toPlane 0 = 0 := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [toPlane]

private lemma toPlane_neg (z : ℂ) : toPlane (-z) = -toPlane z := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [toPlane]

private lemma toPlane_add (z w : ℂ) : toPlane (z + w) = toPlane z + toPlane w := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [toPlane]

private lemma toPlane_sub (z w : ℂ) : toPlane (z - w) = toPlane z - toPlane w := by
  apply WithLp.ofLp_injective
  ext i
  fin_cases i <;> simp [toPlane]

private lemma dot_toPlane (z w : ℂ) :
    ⟪toPlane z, toPlane w⟫ = ((starRingEnd ℂ) z * w).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [toPlane, dotProduct, Fin.sum_univ_two, Complex.mul_re]
  ring

private lemma cross_toPlane (z w : ℂ) :
    cross (toPlane z) (toPlane w) = ((starRingEnd ℂ) z * w).im := by
  simp [toPlane, cross, Complex.mul_im]
  ring

private lemma norm_toPlane (z : ℂ) : ‖toPlane z‖ = ‖z‖ := by
  have h : ‖toPlane z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [toPlane, Fin.sum_univ_two]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

/-! ### The vertices of the polygon -/

/-- Partial sum of the side vectors: the vertex `j` is `Z j`. -/
private noncomputable def Z (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, (lenNat j : ℂ) * omega ^ j

/-- The `k`-th side vector, extended periodically. -/
private noncomputable def eNat (k : ℕ) : ℂ :=
  (lenNat (k % 1990) : ℂ) * omega ^ (k % 1990)

/-- The vertices of the polygon in the plane. -/
private noncomputable def V (i : Fin 1990) : Plane := toPlane (Z i.val)

private lemma Z_succ (k : ℕ) :
    Z (k + 1) = Z k + (lenNat k : ℂ) * omega ^ k := by
  unfold Z
  rw [Finset.sum_range_succ]

private lemma Z_1990 : Z 1990 = 0 := closure

private lemma Z_zero : Z 0 = 0 := by simp [Z]

private lemma eNat_eq_of_lt {k : ℕ} (hk : k < 1990) :
    eNat k = (lenNat k : ℂ) * omega ^ k := by
  unfold eNat
  rw [Nat.mod_eq_of_lt hk]

private lemma eNat_add_1990 (k : ℕ) : eNat (k + 1990) = eNat k := by
  unfold eNat
  have h : (k + 1990) % 1990 = k % 1990 := by omega
  rw [h]

private lemma eNat_1990_add (k : ℕ) : eNat (1990 + k) = eNat k := by
  rw [show 1990 + k = k + 1990 by omega]
  exact eNat_add_1990 k

private lemma eNat_eq_edge (i : Fin 1990) :
    eNat i.val = (len i : ℂ) * omega ^ i.val := by
  rw [eNat_eq_of_lt i.isLt]
  rfl

/-- The side from `V i` to `V (i+1)` is the `i`-th edge vector. -/
private lemma edge_eq (i : Fin 1990) :
    V (i + 1) - V i = toPlane (eNat i.val) := by
  by_cases hlast : i.val = 1989
  · have hsucc : i + 1 = 0 := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
      omega
    have hi : i = ⟨1989, by norm_num⟩ := by
      apply Fin.ext
      exact hlast
    have hneg : -Z 1989 = eNat 1989 := by
      have h := Z_succ 1989
      rw [Z_1990] at h
      have he : eNat 1989 = (lenNat 1989 : ℂ) * omega ^ 1989 := eNat_eq_of_lt (by norm_num)
      have hz : Z 1989 + (lenNat 1989 : ℂ) * omega ^ 1989 = 0 := h.symm
      have hZ : Z 1989 = -((lenNat 1989 : ℂ) * omega ^ 1989) :=
        eq_neg_of_add_eq_zero_left hz
      rw [he, hZ]
      ring
    rw [hsucc, hi]
    calc V 0 - V ⟨1989, by norm_num⟩ = toPlane (Z 0 - Z 1989) := by
          rw [V, V, ← toPlane_sub]
          norm_num
      _ = toPlane (-Z 1989) := by rw [Z_zero, zero_sub]
      _ = toPlane (eNat 1989) := by rw [hneg]
      _ = toPlane (eNat (⟨1989, by norm_num⟩ : Fin 1990).val) := rfl
  · have hlt : i.val < 1989 := by omega
    have hsuccval : (i + 1).val = i.val + 1 := by
      simp only [Fin.val_add, Fin.val_one]
      omega
    rw [show eNat i.val = (lenNat i.val : ℂ) * omega ^ i.val from eNat_eq_of_lt i.isLt]
    calc V (i + 1) - V i = toPlane (Z (i.val + 1) - Z i.val) := by
          rw [V, V, toPlane_sub, hsuccval]
      _ = toPlane ((lenNat i.val : ℂ) * omega ^ i.val) := by
          rw [Z_succ]
          congr 1
          ring

private lemma V_sub (i j : Fin 1990) :
    V j - V i = toPlane (Z j.val - Z i.val) := by
  rw [V, V, ← toPlane_sub]

/-- The initial block of the periodic edge sequence equals `Z i`. -/
private lemma eNat_head (i : Fin 1990) :
    ∑ s ∈ Finset.range i.val, eNat s = Z i.val := by
  unfold Z
  apply Finset.sum_congr rfl
  intro s hs
  rw [eNat_eq_of_lt (by have := Finset.mem_range.mp hs; omega)]

/-- The final block of the periodic edge sequence equals `-Z i`. -/
private lemma eNat_tail (i : Fin 1990) :
    ∑ t ∈ Finset.range (1990 - i.val), eNat (i.val + t) = -Z i.val := by
  have h := Finset.sum_range_add
    (fun k : ℕ => (lenNat k : ℂ) * omega ^ k) i.val (1990 - i.val)
  rw [show i.val + (1990 - i.val) = 1990 by omega] at h
  change Z 1990 = Z i.val +
    ∑ t ∈ Finset.range (1990 - i.val),
      (lenNat (i.val + t) : ℂ) * omega ^ (i.val + t) at h
  rw [Z_1990] at h
  have hraw : ∑ t ∈ Finset.range (1990 - i.val),
      (lenNat (i.val + t) : ℂ) * omega ^ (i.val + t) = -Z i.val :=
    eq_neg_of_add_eq_zero_right h.symm
  rw [← hraw]
  apply Finset.sum_congr rfl
  intro t ht
  rw [eNat_eq_of_lt (by have := Finset.mem_range.mp ht; omega)]

/-- Sum of a full period of edge vectors is zero. -/
private lemma eNat_period_sum (i : Fin 1990) :
    ∑ t ∈ Finset.range 1990, eNat (i.val + t) = 0 := by
  have hsplit : ∑ t ∈ Finset.range 1990, eNat (i.val + t) =
      ∑ t ∈ Finset.range (1990 - i.val), eNat (i.val + t) +
        ∑ s ∈ Finset.range i.val, eNat s := by
    have h := Finset.sum_range_add (fun s : ℕ => eNat (i.val + s))
      (1990 - i.val) i.val
    rw [show (1990 - i.val) + i.val = 1990 by omega] at h
    rw [h]
    rw [add_right_inj]
    apply Finset.sum_congr rfl
    intro s _
    have hEq : i.val + (1990 - i.val + s) = 1990 + s := by omega
    rw [hEq]
    exact eNat_1990_add s
  rw [hsplit, eNat_tail, eNat_head]
  ring

/-- The difference `Z j - Z i` is the sum of the forward arc of edge vectors. -/
private lemma Z_arc (i j : Fin 1990) :
    Z j.val - Z i.val =
      ∑ t ∈ Finset.range ((j.val + 1990 - i.val) % 1990), eNat (i.val + t) := by
  by_cases hle : i.val ≤ j.val
  · have hd : (j.val + 1990 - i.val) % 1990 = j.val - i.val := by omega
    rw [hd]
    have hsum : Z j.val =
        Z i.val + ∑ t ∈ Finset.range (j.val - i.val), eNat (i.val + t) := by
      unfold Z
      have h := Finset.sum_range_add
        (fun k : ℕ => (lenNat k : ℂ) * omega ^ k) i.val (j.val - i.val)
      rw [show i.val + (j.val - i.val) = j.val by omega] at h
      rw [h]
      rw [add_right_inj]
      apply Finset.sum_congr rfl
      intro t ht
      rw [eNat_eq_of_lt (by have := Finset.mem_range.mp ht; omega)]
    rw [hsum]
    ring
  · have hlt : j.val < i.val := by omega
    have hd : (j.val + 1990 - i.val) % 1990 = (1990 - i.val) + j.val := by omega
    rw [hd]
    have hsplit : ∑ t ∈ Finset.range ((1990 - i.val) + j.val), eNat (i.val + t) =
        ∑ t ∈ Finset.range (1990 - i.val), eNat (i.val + t) +
          ∑ s ∈ Finset.range j.val, eNat s := by
      rw [Finset.sum_range_add]
      rw [add_right_inj]
      apply Finset.sum_congr rfl
      intro s _
      have hEq : i.val + (1990 - i.val + s) = 1990 + s := by omega
      rw [hEq]
      exact eNat_1990_add s
    rw [hsplit, eNat_tail, eNat_head]
    ring

private lemma im_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, (f i).im) = (∑ i ∈ s, f i).im := (im_sum s f).symm

/-- The summand of the signed chord-cross-edge expression. -/
private noncomputable def arcTerm (i : Fin 1990) (t : ℕ) : ℝ :=
  len i * lenNat ((i.val + t) % 1990) * (omega ^ t).im

/-- The imaginary part of `omega ^ t` is positive for `1 ≤ t ≤ 994`. -/
private lemma im_omega_pos {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 994) :
    0 < (omega ^ t).im := by
  have h : omega ^ t =
      Complex.exp (((2 * Real.pi * t / 1990 : ℝ) : ℂ) * Complex.I) := by
    unfold omega
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have ht : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    positivity
  · have ht : (t : ℝ) ≤ 994 := by exact_mod_cast ht2
    have hpi : (2 * Real.pi * t / 1990 : ℝ) = Real.pi * (2 * t / 1990) := by ring
    rw [hpi]
    have h2t : (2 * t / 1990 : ℝ) < 1 := by
      rw [div_lt_one (by norm_num : (0 : ℝ) < 1990)]
      linarith
    nlinarith [Real.pi_pos]

/-- The imaginary part of `omega ^ t` is negative for `996 ≤ t ≤ 1989`. -/
private lemma im_omega_neg {t : ℕ} (ht1 : 996 ≤ t) (ht2 : t ≤ 1989) :
    (omega ^ t).im < 0 := by
  let s := 1990 - t
  have hs1 : 1 ≤ s := by omega
  have hs2 : s ≤ 994 := by omega
  have hpos := im_omega_pos hs1 hs2
  have hpow : omega ^ t = (omega ^ s)⁻¹ := by
    have hmul : omega ^ t * omega ^ s = 1 := by
      rw [← pow_add, show t + s = 1990 by omega, omega_pow]
    have hmul' : omega ^ s * omega ^ t = 1 := by
      rw [mul_comm]
      exact hmul
    exact eq_inv_of_mul_eq_one_right hmul'
  have hnorm : ‖omega ^ s‖ = 1 := omega_pow_norm s
  have hconj : omega ^ t = (starRingEnd ℂ) (omega ^ s) := by
    rw [← Complex.inv_eq_conj hnorm]
    exact hpow
  rw [hconj, Complex.conj_im]
  linarith

/-- Cross product of an edge with a later edge, written through `omega`. -/
private lemma cross_term (i : Fin 1990) (t : ℕ) :
    cross (toPlane (eNat i.val)) (toPlane (eNat (i.val + t))) =
      arcTerm i t := by
  let k := (i.val + t) % 1990
  have hklt : k < 1990 := Nat.mod_lt _ (by norm_num)
  have hkdiv : 1990 * ((i.val + t) / 1990) + k = i.val + t := Nat.div_add_mod _ _
  have hpowk : omega ^ k = omega ^ (i.val + t) := by
    have h : omega ^ (i.val + t) = omega ^ k := by
      conv_lhs => rw [← hkdiv]
      rw [pow_add, pow_mul, omega_pow]
      norm_num
    exact h.symm
  have hcancel : (omega ^ i.val)⁻¹ * omega ^ (i.val + t) = omega ^ t := by
    rw [pow_add]
    rw [← mul_assoc, inv_mul_cancel₀ (omega_pow_ne_zero i.val), one_mul]
  rw [cross_toPlane]
  unfold eNat
  rw [Nat.mod_eq_of_lt i.isLt]
  change (((starRingEnd ℂ) ((len i : ℂ) * omega ^ i.val)) *
      ((lenNat k : ℂ) * omega ^ k)).im = len i * lenNat k * (omega ^ t).im
  have hprod : ((starRingEnd ℂ) ((len i : ℂ) * omega ^ i.val)) *
      ((lenNat k : ℂ) * omega ^ k) = ((len i * lenNat k : ℝ) : ℂ) * omega ^ t := by
    rw [map_mul, Complex.conj_ofReal, conj_omega_pow, hpowk]
    calc (len i : ℂ) * (omega ^ i.val)⁻¹ * ((lenNat k : ℂ) * omega ^ (i.val + t))
        = ((len i * lenNat k : ℝ) : ℂ) *
            ((omega ^ i.val)⁻¹ * omega ^ (i.val + t)) := by
          push_cast
          ring
      _ = ((len i * lenNat k : ℝ) : ℂ) * omega ^ t := by rw [hcancel]
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Cross product of an edge with the chord to a vertex, as an arc sum. -/
private lemma cross_edge_arc (i j : Fin 1990) :
    cross (V (i + 1) - V i) (V j - V i) =
      ∑ t ∈ Finset.range ((j.val + 1990 - i.val) % 1990),
        arcTerm i t := by
  rw [edge_eq, V_sub, cross_toPlane, Z_arc]
  rw [show (starRingEnd ℂ) (eNat i.val) *
      (∑ t ∈ Finset.range ((j.val + 1990 - i.val) % 1990), eNat (i.val + t)) =
      ∑ t ∈ Finset.range ((j.val + 1990 - i.val) % 1990),
        (starRingEnd ℂ) (eNat i.val) * eNat (i.val + t) from Finset.mul_sum _ _ _]
  rw [im_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have htlt : t < 1990 := by
    have hdl : (j.val + 1990 - i.val) % 1990 < 1990 := Nat.mod_lt _ (by norm_num)
    have := Finset.mem_range.mp ht
    omega
  rw [← cross_toPlane]
  exact cross_term i t

private lemma pred_succ (i : Fin 1990) : (i + 1989) + 1 = i := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_one]
  omega

/-- The difference from the predecessor vertex. -/
private lemma pred_sub (i : Fin 1990) :
    V (i + 1989) - V i = -toPlane (eNat (i + 1989).val) := by
  have h := edge_eq (i + 1989)
  rw [pred_succ] at h
  calc V (i + 1989) - V i = -(V i - V (i + 1989)) := by rw [neg_sub]
    _ = -toPlane (eNat (i + 1989).val) := by rw [h]

/-! ### Convexity -/

private lemma cross_pos (i j : Fin 1990) (hji : j ≠ i) (hj1 : j ≠ i + 1) :
    0 < cross (V (i + 1) - V i) (V j - V i) := by
  let d := (j.val + 1990 - i.val) % 1990
  have hdlt : d < 1990 := Nat.mod_lt _ (by norm_num)
  have hd2 : 2 ≤ d := by
    by_contra h2
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with h0 | h1
    · have hval : j.val = i.val := by
        unfold d at h0
        omega
      exact hji (Fin.ext hval)
    · have hval : j.val = (i + 1).val := by
        simp only [Fin.val_add, Fin.val_one]
        unfold d at h1
        omega
      exact hj1 (Fin.ext hval)
  rw [cross_edge_arc]
  change 0 < ∑ t ∈ Finset.range d, arcTerm i t
  by_cases hle : d ≤ 995
  · have hpos : ∀ t ∈ Finset.range (d - 1), 0 < arcTerm i (t + 1) := by
      intro t ht
      have ht' : t + 1 < d := by have := Finset.mem_range.mp ht; omega
      have him := im_omega_pos (by omega : 1 ≤ t + 1) (by omega : t + 1 ≤ 994)
      have hli : 0 < len i := len_pos i
      have hlk : 0 < lenNat ((i.val + (t + 1)) % 1990) := lenNat_pos _
      unfold arcTerm
      exact mul_pos (mul_pos hli hlk) him
    have hsumpos : 0 < ∑ t ∈ Finset.range (d - 1), arcTerm i (t + 1) :=
      Finset.sum_pos hpos ⟨0, by simp; omega⟩
    rw [show d = (d - 1) + 1 by omega, Finset.sum_range_succ']
    have hzero : arcTerm i 0 = 0 := by
      unfold arcTerm
      simp
    rw [hzero, add_zero]
    exact hsumpos
  · have hd996 : 996 ≤ d := by omega
    have htotal : ∑ t ∈ Finset.range 1990, arcTerm i t = 0 := by
      have h1 : ∑ t ∈ Finset.range 1990, eNat (i.val + t) = 0 := eNat_period_sum i
      have h2 : (∑ t ∈ Finset.range 1990,
          (starRingEnd ℂ) (eNat i.val) * eNat (i.val + t)).im = 0 := by
        rw [← Finset.mul_sum, h1, mul_zero]
        simp
      rw [im_sum] at h2
      calc ∑ t ∈ Finset.range 1990, arcTerm i t
          = ∑ t ∈ Finset.range 1990,
              ((starRingEnd ℂ) (eNat i.val) * eNat (i.val + t)).im := by
              apply Finset.sum_congr rfl
              intro t _
              rw [← cross_toPlane]
              exact (cross_term i t).symm
        _ = 0 := h2
    have hsplit := Finset.sum_range_add (arcTerm i) d (1990 - d)
    rw [show d + (1990 - d) = 1990 by omega, htotal] at hsplit
    have hA : ∑ t ∈ Finset.range d, arcTerm i t =
        -∑ s ∈ Finset.range (1990 - d), arcTerm i (d + s) :=
      eq_neg_of_add_eq_zero_left hsplit.symm
    have hneg : ∀ s ∈ Finset.range (1990 - d), arcTerm i (d + s) < 0 := by
      intro s hs
      have hs' : s < 1990 - d := Finset.mem_range.mp hs
      have ht1 : 996 ≤ d + s := by omega
      have ht2 : d + s ≤ 1989 := by omega
      have him := im_omega_neg ht1 ht2
      have hli : 0 < len i := len_pos i
      have hlk : 0 < lenNat ((i.val + (d + s)) % 1990) := lenNat_pos _
      unfold arcTerm
      have hpos : 0 < len i * lenNat ((i.val + (d + s)) % 1990) := mul_pos hli hlk
      nlinarith
    have hsumneg : ∑ s ∈ Finset.range (1990 - d), arcTerm i (d + s) < 0 := by
      have hpos : 0 < ∑ s ∈ Finset.range (1990 - d), -arcTerm i (d + s) :=
        Finset.sum_pos (fun s hs => by linarith [hneg s hs])
          ⟨0, by simp; omega⟩
      have hnegdist : ∑ s ∈ Finset.range (1990 - d), -arcTerm i (d + s) =
          -∑ s ∈ Finset.range (1990 - d), arcTerm i (d + s) :=
        Finset.sum_neg_distrib (fun s => arcTerm i (d + s))
      rw [hnegdist] at hpos
      linarith
    rw [hA]
    linarith

private lemma ccw_convex : ccwConvex V := by
  intro i j hji hj1
  exact cross_pos i j hji hj1

/-! ### Equiangularity -/

private lemma omega_pred_mul (i : Fin 1990) :
    omega ^ (i + 1989).val * omega = omega ^ i.val := by
  by_cases hi : i.val = 0
  · have hp : (i + 1989).val = 1989 := by
      simp only [Fin.val_add]
      rw [hi]
      omega
    rw [hp, hi, ← pow_succ, show 1989 + 1 = 1990 by norm_num, omega_pow, pow_zero]
  · have hp : (i + 1989).val = i.val - 1 := by
      simp only [Fin.val_add]
      omega
    rw [hp, ← pow_succ, show i.val - 1 + 1 = i.val by omega]

private lemma conj_omega_pred_mul (i : Fin 1990) :
    (starRingEnd ℂ) (omega ^ (i + 1989).val) * omega ^ i.val = omega := by
  rw [conj_omega_pow, ← omega_pred_mul i]
  rw [← mul_assoc, inv_mul_cancel₀ (omega_pow_ne_zero _), one_mul]

/-- Every interior angle has cosine `-Re ω`, hence all interior angles are equal. -/
private lemma cos_angle_V (i : Fin 1990) :
    Real.cos (angleAt (V i) (V (i + 1989)) (V (i + 1))) = -omega.re := by
  have hu : V (i + 1989) - V i =
      toPlane (-((len (i + 1989) : ℂ) * omega ^ (i + 1989).val)) := by
    rw [pred_sub, ← toPlane_neg, eNat_eq_edge]
  have hv : V (i + 1) - V i = toPlane ((len i : ℂ) * omega ^ i.val) := by
    rw [edge_eq, eNat_eq_edge]
  have hdot : ⟪V (i + 1989) - V i, V (i + 1) - V i⟫ =
      -((len (i + 1989) : ℝ) * (len i : ℝ)) * omega.re := by
    rw [hu, hv, dot_toPlane]
    have hc : (starRingEnd ℂ) (-((len (i + 1989) : ℂ) * omega ^ (i + 1989).val)) *
        ((len i : ℂ) * omega ^ i.val) =
        -(((len (i + 1989) : ℝ) * (len i : ℝ) : ℝ) : ℂ) * omega := by
      simp only [map_neg, map_mul, Complex.conj_ofReal]
      calc -((len (i + 1989) : ℂ) * (starRingEnd ℂ) (omega ^ (i + 1989).val)) *
            ((len i : ℂ) * omega ^ i.val)
          = -(((len (i + 1989) : ℂ) * (len i : ℂ)) *
              ((starRingEnd ℂ) (omega ^ (i + 1989).val) * omega ^ i.val)) := by ring
        _ = -(((len (i + 1989) : ℂ) * (len i : ℂ)) * omega) := by
              rw [conj_omega_pred_mul i]
        _ = -(((len (i + 1989) : ℝ) * (len i : ℝ) : ℝ) : ℂ) * omega := by
              push_cast
              ring
    rw [hc]
    have hre : (-(((len (i + 1989) : ℝ) * (len i : ℝ) : ℝ) : ℂ) * omega).re =
        -((len (i + 1989) : ℝ) * (len i : ℝ)) * omega.re := by
      rw [show -(((len (i + 1989) : ℝ) * (len i : ℝ) : ℝ) : ℂ) =
          (((-(len (i + 1989) : ℝ) * (len i : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        Complex.re_ofReal_mul]
      ring
    exact hre
  have hnu : ‖V (i + 1989) - V i‖ = len (i + 1989) := by
    rw [hu, norm_toPlane, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (len_pos _), omega_pow_norm, mul_one]
  have hnv : ‖V (i + 1) - V i‖ = len i := by
    rw [hv, norm_toPlane, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (len_pos i), omega_pow_norm, mul_one]
  have hden : len (i + 1989) * len i ≠ 0 :=
    mul_ne_zero (ne_of_gt (len_pos _)) (ne_of_gt (len_pos i))
  unfold angleAt
  rw [InnerProductGeometry.cos_angle, hdot, hnu, hnv]
  rw [div_eq_iff hden]
  ring

private lemma equiangular_V : equiangular V := by
  intro i
  have hmem : ∀ k : Fin 1990,
      angleAt (V k) (V (k + 1989)) (V (k + 1)) ∈ Set.Icc (0 : ℝ) Real.pi := by
    intro k
    exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have h := Real.injOn_cos (hmem i) (hmem 0) (by rw [cos_angle_V i, cos_angle_V 0])
  simpa using h

/-- The side lengths of `V` are `1², …, 1990²` in the order given by `perm`. -/
private lemma side_dist (i : Fin 1990) :
    dist (V i) (V (i + 1)) = len i := by
  rw [dist_eq_norm, ← neg_sub, norm_neg, edge_eq, norm_toPlane, eNat_eq_edge, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (len_pos i), omega_pow_norm, mul_one]

end polygon

public theorem imo_1990_p6 : statement := by
  refine ⟨V, Or.inl ccw_convex, equiangular_V, perm, ?_⟩
  intro i
  rw [side_dist, len_eq_perm_sq]

end Imo1990P6
