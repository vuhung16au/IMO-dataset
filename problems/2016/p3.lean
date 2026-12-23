/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2016/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2016P3` -> `Imo2016P3`; `public theorem main`
-> `public theorem imo_2016_p3`; this provenance header added.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators

namespace Imo2016P3

/-- The integer lattice points of the plane. -/
public abbrev Point := ℤ × ℤ

/-- The real Euclidean plane. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point of the real plane corresponding to an integer lattice point. -/
@[expose] public noncomputable def planePoint (P : Point) : Plane :=
  WithLp.toLp 2 ![(P.1 : ℝ), (P.2 : ℝ)]

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The cyclic successor of an index in `Fin k`. -/
@[expose] public def nextIdx {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, by
    have hk : k ≠ 0 := by
      intro h
      rw [h] at i
      exact Fin.elim0 i
    exact Nat.mod_lt _ (Nat.pos_of_ne_zero hk)⟩

/-- The polygon with vertices `A` is strictly convex in the given cyclic order:
all vertices other than those of each directed edge lie strictly on the same
side of that edge, with the same orientation throughout. -/
@[expose] public noncomputable def strictConvex {k : ℕ}
    (A : Fin k → Point) : Prop :=
  (∀ (i : Fin k) (j : Fin k), j ≠ i → j ≠ nextIdx i →
      0 < cross (planePoint (A (nextIdx i)) - planePoint (A i))
               (planePoint (A j) - planePoint (A i))) ∨
    (∀ (i : Fin k) (j : Fin k), j ≠ i → j ≠ nextIdx i →
      cross (planePoint (A (nextIdx i)) - planePoint (A i))
            (planePoint (A j) - planePoint (A i)) < 0)

/-- The polygon with vertices `A` is cyclic: there is a circle through all its
vertices. -/
@[expose] public noncomputable def cyclic {k : ℕ} (A : Fin k → Point) : Prop :=
  ∃ (O : Plane) (r : ℝ), 0 < r ∧ ∀ i : Fin k, dist O (planePoint (A i)) = r

/-- The squared distance of two integer lattice points, as an integer. -/
@[expose] public def sqDist (P Q : Point) : ℤ :=
  (P.1 - Q.1) ^ 2 + (P.2 - Q.2) ^ 2

/-- The integer shoelace sum `∑ (x_i y_{i+1} - y_i x_{i+1})` of a polygon with
integral vertices in the given cyclic order. For a strictly convex polygon this
equals `2S` or `-2S`, where `S` is its area. -/
@[expose] public def shoelace {k : ℕ} (A : Fin k → Point) : ℤ :=
  ∑ i : Fin k,
    ((A i).1 * (A (nextIdx i)).2 - (A i).2 * (A (nextIdx i)).1)

/-- Complete statement of IMO 2016 Problem 3.

A convex polygon is represented by a sequence of `k ≥ 3` integer lattice
points in cyclic order. `strictConvex` expresses strict convexity in that
order, `cyclic` says that all vertices lie on one circle, and `sqDist` is the
integer squared side length. The hypothesis `odd positive n divides every
squared side length` is encoded by `Odd n`, `0 < n`, and divisibility of each
`sqDist` by `n` in `ℤ`. Since vertices have integral coordinates, the shoelace
sum of a strictly convex polygon in cyclic order is a sign times `2S`; the
conclusion `(n : ℤ) ∣ shoelace A` is therefore exactly the assertion that the
integer `2S` is divisible by `n` (divisibility is unaffected by the sign). -/
@[expose] public def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (n : ℕ),
    0 < n → Odd n →
    ∀ A : Fin k → Point,
      strictConvex A →
      cyclic A →
      (∀ i : Fin k, (n : ℤ) ∣ sqDist (A i) (A (nextIdx i))) →
      (n : ℤ) ∣ shoelace A

/-! ### Helper definitions and lemmas -/

private noncomputable def strictConvexPos {k : ℕ} (A : Fin k → Point) : Prop :=
  ∀ (i j : Fin k), j ≠ i → j ≠ nextIdx i →
    0 < cross (planePoint (A (nextIdx i)) - planePoint (A i))
              (planePoint (A j) - planePoint (A i))

private def reflectY (P : Point) : Point := (P.1, -P.2)

private lemma planePoint_reflectY (P : Point) (i : Fin 2) :
    planePoint (reflectY P) i = if i = 0 then (P.1 : ℝ) else -(P.2 : ℝ) := by
  fin_cases i <;> simp [planePoint, reflectY]

private lemma cross_reflectY (P Q R : Point) :
    cross (planePoint (reflectY P) - planePoint (reflectY Q))
          (planePoint (reflectY R) - planePoint (reflectY Q)) =
      - cross (planePoint P - planePoint Q) (planePoint R - planePoint Q) := by
  simp only [cross, PiLp.sub_apply, planePoint]
  simp only [reflectY, Int.cast_neg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma sqDist_reflectY (P Q : Point) :
    sqDist (reflectY P) (reflectY Q) = sqDist P Q := by
  simp only [sqDist, reflectY]
  ring

private lemma shoelace_reflectY {k : ℕ} (A : Fin k → Point) :
    shoelace (fun i => reflectY (A i)) = - shoelace A := by
  simp only [shoelace, reflectY, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma cyclic_reflectY {k : ℕ} (A : Fin k → Point) (h : cyclic A) :
    cyclic (fun i => reflectY (A i)) := by
  rcases h with ⟨O, r, hr, hdist⟩
  refine ⟨WithLp.toLp 2 ![O 0, -O 1], r, hr, fun i => ?_⟩
  have h1 := hdist i
  rw [EuclideanSpace.dist_eq] at h1 ⊢
  rw [← h1]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, planePoint, reflectY,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg]
  ring

private lemma planePoint_inj {P Q : Point} (h : planePoint P = planePoint Q) : P = Q := by
  have h0 : (planePoint P) 0 = (planePoint Q) 0 := congrArg (fun x => x 0) h
  have h1 : (planePoint P) 1 = (planePoint Q) 1 := congrArg (fun x => x 1) h
  simp only [planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

private lemma cross_sub_zero_left {u v : Plane} : cross (u - u) v = 0 := by
  simp [cross]

private lemma cross_sub_zero_right {u v : Plane} : cross u (v - v) = 0 := by
  simp [cross]

private lemma exists_third_fin {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    ∃ m : Fin k, m ≠ i ∧ m ≠ j := by
  have hcard : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
  have hlt : ({i, j} : Finset (Fin k)).card < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨m, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, not_or, true_and] at hm
  exact ⟨m, hm.1, hm.2⟩

private lemma strictConvexPos_inj {k : ℕ} (hk : 3 ≤ k) {A : Fin k → Point}
    (hc : strictConvexPos A) : Function.Injective A := by
  intro i j hij
  by_contra hne
  by_cases hnext : j = nextIdx i
  · obtain ⟨m, hm1, hm2⟩ := exists_third_fin hk i j
    have hpos := hc i m hm1 (hnext ▸ hm2)
    rw [hij, ← hnext] at hpos
    simp [cross] at hpos
  · have hpos := hc i j (Ne.symm hne) hnext
    rw [hij] at hpos
    simp [cross] at hpos

private lemma sqDist_pos_of_ne {k : ℕ} (hk : 3 ≤ k) {A : Fin k → Point}
    (hc : strictConvexPos A) {i j : Fin k} (hij : i ≠ j) : 0 < sqDist (A i) (A j) := by
  have hne : A i ≠ A j := fun h => hij (strictConvexPos_inj hk hc h)
  dsimp [sqDist]
  have h1 : 0 ≤ ((A i).1 - (A j).1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((A i).2 - (A j).2) ^ 2 := sq_nonneg _
  by_contra hle
  have h0 : ((A i).1 - (A j).1) ^ 2 + ((A i).2 - (A j).2) ^ 2 = 0 := by omega
  have hx : (A i).1 = (A j).1 := by nlinarith
  have hy : (A i).2 = (A j).2 := by nlinarith
  exact hne (Prod.ext hx hy)

private lemma dist_planePoint_eq_sqrt_sqDist (P Q : Point) :
    dist (planePoint P) (planePoint Q) = Real.sqrt ((sqDist P Q : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, planePoint, sqDist,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

private lemma nextIdx_val_lt {k : ℕ} {i : Fin k} (hi : i.val + 1 < k) :
    (nextIdx i).val = i.val + 1 := by
  simp [nextIdx, Nat.mod_eq_of_lt hi]

private lemma nextIdx_last {k : ℕ} (hk : 0 < k) (i : Fin k) (hi : i.val + 1 = k) :
    nextIdx i = ⟨0, hk⟩ := by
  ext
  simp [nextIdx, hi]

/-! ### Rotating and splitting polygons -/

private def rotatePoly {k : ℕ} (A : Fin k → Point) (a : Fin k) : Fin k → Point :=
  fun i => A ⟨(a.val + i.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; rw [h] at a; exact Fin.elim0 a))⟩

private lemma add_mod_inj {k a i j : ℕ} (hk : 0 < k) (hi : i < k) (hj : j < k)
    (h : (a + i) % k = (a + j) % k) : i = j := by
  have ha : a % k < k := Nat.mod_lt _ hk
  rw [Nat.add_mod a i, Nat.add_mod a j, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
  have hmod : ∀ x, x < 2 * k → x % k = if x < k then x else x - k := fun x hx => by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod (a % k + i) (by omega), hmod (a % k + j) (by omega)] at h
  split_ifs at h <;> omega

private lemma rotatePoly_nextIdx {k : ℕ} (A : Fin k → Point) (a i : Fin k) :
    rotatePoly A a (nextIdx i) =
      A (nextIdx ⟨(a.val + i.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; rw [h] at a; exact Fin.elim0 a))⟩) := by
  dsimp [rotatePoly, nextIdx]
  congr 2
  simp only [Nat.add_mod_mod, Nat.mod_add_mod, add_assoc]

private lemma rotatePoly_strictConvexPos {k : ℕ} {A : Fin k → Point}
    (hc : strictConvexPos A) (a : Fin k) : strictConvexPos (rotatePoly A a) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h] at a; exact Fin.elim0 a)
  intro i j hji hjni
  rw [rotatePoly_nextIdx]
  dsimp [rotatePoly]
  let i' : Fin k := ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩
  let j' : Fin k := ⟨(a.val + j.val) % k, Nat.mod_lt _ hk⟩
  have hij' : j' ≠ i' := by
    intro h
    apply hji
    ext
    exact add_mod_inj hk j.isLt i.isLt (congrArg Fin.val h)
  have hjni' : j' ≠ nextIdx i' := by
    intro h
    apply hjni
    ext
    have hval := congrArg Fin.val h
    dsimp [i', j', nextIdx] at hval
    have h2 : (a.val + (i.val + 1) % k) % k = ((a.val + i.val) % k + 1) % k := by
      rw [Nat.add_mod a ((i.val + 1) % k), Nat.mod_mod, ← Nat.add_mod,
          Nat.add_mod ((a.val + i.val) % k) 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    exact add_mod_inj hk j.isLt (Nat.mod_lt _ hk) (hval.trans h2.symm)
  exact hc i' j' hij' hjni'

private lemma rotatePoly_cyclic {k : ℕ} {A : Fin k → Point}
    (h : cyclic A) (a : Fin k) : cyclic (rotatePoly A a) := by
  rcases h with ⟨O, r, hr, hdist⟩
  exact ⟨O, r, hr, fun i => hdist _⟩

private lemma rotatePoly_shoelace {k : ℕ} (A : Fin k → Point) (a : Fin k) :
    shoelace (rotatePoly A a) = shoelace A := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h] at a; exact Fin.elim0 a)
  dsimp [shoelace]
  have heq : ∀ i : Fin k,
      (rotatePoly A a i).1 * (rotatePoly A a (nextIdx i)).2 -
        (rotatePoly A a i).2 * (rotatePoly A a (nextIdx i)).1 =
      (A ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩).1 *
          (A (nextIdx ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩)).2 -
        (A ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩).2 *
          (A (nextIdx ⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩)).1 := by
    intro i
    rw [rotatePoly_nextIdx]
    rfl
  simp_rw [heq]
  refine Fintype.sum_bijective (fun i : Fin k => (⟨(a.val + i.val) % k, Nat.mod_lt _ hk⟩ : Fin k))
    ⟨?_, ?_⟩ _ _ (fun _ => rfl)
  · intro i j hij
    ext
    exact add_mod_inj hk i.isLt j.isLt (congrArg Fin.val hij)
  · intro j
    refine ⟨⟨(k - a.val % k + j.val) % k, Nat.mod_lt _ hk⟩, ?_⟩
    ext
    dsimp
    have ha : a.val % k < k := Nat.mod_lt _ hk
    have hj : j.val < k := j.isLt
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod a.val k (k - a.val % k + j.val)]
    rw [show a.val % k + (k - a.val % k + j.val) = k + j.val by omega]
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]

private lemma rotatePoly_sqDist_side {k : ℕ} (A : Fin k → Point) (a i : Fin k) :
    sqDist (rotatePoly A a i) (rotatePoly A a (nextIdx i)) =
      sqDist (A ⟨(a.val + i.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; rw [h] at a; exact Fin.elim0 a))⟩)
      (A (nextIdx ⟨(a.val + i.val) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
        intro h; rw [h] at a; exact Fin.elim0 a))⟩)) := by
  rw [rotatePoly_nextIdx]
  rfl

private lemma cross_plucker (u v w z : Plane) :
    cross u w * cross v z = cross u v * cross w z + cross u z * cross v w := by
  simp only [cross]
  ring

private lemma cross_neg_of_lt {k : ℕ} (hk : 3 ≤ k) {A : Fin k → Point}
    (hc : strictConvexPos A) :
    ∀ b : ℕ, (hb : b < k) → ∀ j : ℕ, 0 < j → (hjb : j < b) →
      cross (planePoint (A ⟨b, hb⟩) - planePoint (A ⟨0, by omega⟩))
            (planePoint (A ⟨j, by omega⟩) - planePoint (A ⟨0, by omega⟩)) < 0 := by
  intro b hb
  induction b with
  | zero => intro j hj0 hjb; omega
  | succ b ih =>
    intro j hj0 hjb
    by_cases hjb_eq : j = b
    · subst hjb_eq
      have h0j : (⟨0, by omega⟩ : Fin k) ≠ ⟨j, by omega⟩ := by simp [Fin.ext_iff]; omega
      have h0nj : (⟨0, by omega⟩ : Fin k) ≠ nextIdx ⟨j, by omega⟩ := by
        simp [Fin.ext_iff, nextIdx, Nat.mod_eq_of_lt hb]
      have hpos := hc ⟨j, by omega⟩ ⟨0, by omega⟩ h0j h0nj
      have hnext : nextIdx ⟨j, by omega⟩ = ⟨j + 1, hb⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt hb]
      rw [hnext] at hpos
      have hid : cross (planePoint (A ⟨j + 1, hb⟩) - planePoint (A ⟨0, by omega⟩))
                       (planePoint (A ⟨j, by omega⟩) - planePoint (A ⟨0, by omega⟩)) =
          - cross (planePoint (A ⟨j + 1, hb⟩) - planePoint (A ⟨j, by omega⟩))
                  (planePoint (A ⟨0, by omega⟩) - planePoint (A ⟨j, by omega⟩)) := by
        simp only [cross, PiLp.sub_apply]; ring
      linarith
    · have hj_lt_b : j < b := by omega
      have hb_pos : 0 < b := by omega
      have hih : cross (planePoint (A ⟨b, by omega⟩) - planePoint (A ⟨0, by omega⟩))
                       (planePoint (A ⟨j, by omega⟩) - planePoint (A ⟨0, by omega⟩)) < 0 :=
        ih (by omega) j hj0 hj_lt_b
      let O0 : Plane := planePoint (A ⟨0, by omega⟩)
      let u : Plane := planePoint (A ⟨1, by omega⟩) - O0
      let v : Plane := planePoint (A ⟨j, by omega⟩) - O0
      let w : Plane := planePoint (A ⟨b, by omega⟩) - O0
      let z : Plane := planePoint (A ⟨b + 1, hb⟩) - O0
      have hnext0 : nextIdx (⟨0, by omega⟩ : Fin k) = ⟨1, by omega⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < k)]
      by_cases hj1 : j = 1
      · subst hj1
        have hb0' : (⟨b + 1, hb⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
        have hb1' : (⟨b + 1, hb⟩ : Fin k) ≠ nextIdx ⟨0, by omega⟩ := by
          rw [hnext0]; simp [Fin.ext_iff]; omega
        have hpos := hc ⟨0, by omega⟩ ⟨b + 1, hb⟩ hb0' hb1'
        rw [hnext0] at hpos
        have hid : cross (planePoint (A ⟨b + 1, hb⟩) - planePoint (A ⟨0, by omega⟩))
                         (planePoint (A ⟨1, by omega⟩) - planePoint (A ⟨0, by omega⟩)) =
            - cross (planePoint (A ⟨1, by omega⟩) - planePoint (A ⟨0, by omega⟩))
                    (planePoint (A ⟨b + 1, hb⟩) - planePoint (A ⟨0, by omega⟩)) := by
          simp only [cross, PiLp.sub_apply]; ring
        linarith
      · have huv : 0 < cross u v := by
          have hj0' : (⟨j, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hj1' : (⟨j, by omega⟩ : Fin k) ≠ nextIdx ⟨0, by omega⟩ := by
            rw [hnext0]; simp [Fin.ext_iff]; omega
          simpa [u, v, O0, hnext0] using hc ⟨0, by omega⟩ ⟨j, by omega⟩ hj0' hj1'
        have huw : 0 < cross u w := by
          have hb0' : (⟨b, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]; omega
          have hb1' : (⟨b, by omega⟩ : Fin k) ≠ nextIdx ⟨0, by omega⟩ := by
            rw [hnext0]; simp [Fin.ext_iff]; omega
          simpa [u, w, O0, hnext0] using hc ⟨0, by omega⟩ ⟨b, by omega⟩ hb0' hb1'
        have huz : 0 < cross u z := by
          have hb0' : (⟨b + 1, hb⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
          have hb1' : (⟨b + 1, hb⟩ : Fin k) ≠ nextIdx ⟨0, by omega⟩ := by
            rw [hnext0]; simp [Fin.ext_iff]; omega
          simpa [u, z, O0, hnext0] using hc ⟨0, by omega⟩ ⟨b + 1, hb⟩ hb0' hb1'
        have hvw : 0 < cross v w := by
          have hid : cross v w = - cross w v := by simp only [cross]; ring
          linarith
        have hwz : 0 < cross w z := by
          have h0b : (⟨0, by omega⟩ : Fin k) ≠ ⟨b, by omega⟩ := by simp [Fin.ext_iff]; omega
          have h0nb : (⟨0, by omega⟩ : Fin k) ≠ nextIdx ⟨b, by omega⟩ := by
            simp [Fin.ext_iff, nextIdx, Nat.mod_eq_of_lt hb]
          have hpos := hc ⟨b, by omega⟩ ⟨0, by omega⟩ h0b h0nb
          have hnextb : nextIdx ⟨b, by omega⟩ = ⟨b + 1, hb⟩ := by
            ext; simp [nextIdx, Nat.mod_eq_of_lt hb]
          rw [hnextb] at hpos
          have hid : cross w z = cross (planePoint (A ⟨b + 1, hb⟩) - planePoint (A ⟨b, by omega⟩))
                                       (planePoint (A ⟨0, by omega⟩) - planePoint (A ⟨b, by omega⟩)) := by
            simp only [w, z, O0, cross, PiLp.sub_apply]; ring
          linarith
        have hpl := cross_plucker u v w z
        have hvz_pos : 0 < cross v z := by nlinarith
        have hid : cross z v = - cross v z := by simp only [cross]; ring
        linarith

private def prefixPoly {k : ℕ} (A : Fin k → Point) (m : ℕ) (hm : m ≤ k) : Fin m → Point :=
  fun i => A ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

private lemma prefixPoly_cyclic {k : ℕ} {A : Fin k → Point} (h : cyclic A)
    (m : ℕ) (hm : m ≤ k) : cyclic (prefixPoly A m hm) := by
  rcases h with ⟨O, r, hr, hdist⟩
  exact ⟨O, r, hr, fun i => hdist _⟩

private lemma sqDist_symm (P Q : Point) : sqDist P Q = sqDist Q P := by
  simp only [sqDist]; ring

private lemma prefixPoly_sqDist_side {k : ℕ} {A : Fin k → Point} {d : ℤ}
    (hd : ∀ i : Fin k, d ∣ sqDist (A i) (A (nextIdx i)))
    (m : ℕ) (hm3 : 3 ≤ m) (hm : m < k)
    (hdiag : d ∣ sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩)) :
    ∀ i : Fin m, d ∣ sqDist (prefixPoly A m (by omega) i)
                           (prefixPoly A m (by omega) (nextIdx i)) := by
  intro i
  dsimp [prefixPoly]
  by_cases hi : i.val + 1 < m
  · have hni : nextIdx i = ⟨i.val + 1, hi⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hi]
    rw [hni]
    have hnk : nextIdx (⟨i.val, by omega⟩ : Fin k) = ⟨i.val + 1, by omega⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)]
    simpa [hnk] using hd ⟨i.val, by omega⟩
  · have hi_eq : i.val = m - 1 := by omega
    have hni : nextIdx i = ⟨0, by omega⟩ := by
      ext; simp [nextIdx, show i.val + 1 = m by omega]
    rw [hni, sqDist_symm]
    simpa [hi_eq] using hdiag

private lemma prefixPoly_strictConvexPos {k : ℕ} {A : Fin k → Point}
    (hc : strictConvexPos A) (m : ℕ) (hm3 : 3 ≤ m) (hm : m < k) :
    strictConvexPos (prefixPoly A m (by omega)) := by
  intro i j hji hjni
  dsimp [prefixPoly]
  by_cases hi : i.val + 1 < m
  · have hni : nextIdx i = ⟨i.val + 1, hi⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hi]
    rw [hni]
    have hnk : nextIdx (⟨i.val, by omega⟩ : Fin k) = ⟨i.val + 1, by omega⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)]
    have hji' : (⟨j.val, by omega⟩ : Fin k) ≠ ⟨i.val, by omega⟩ := by
      intro h; apply hji; ext; exact congrArg (Fin.val : Fin k → ℕ) h
    have hjni' : (⟨j.val, by omega⟩ : Fin k) ≠ nextIdx ⟨i.val, by omega⟩ := by
      rw [hnk]; intro h; apply hjni; rw [hni]; ext; exact congrArg (Fin.val : Fin k → ℕ) h
    simpa [hnk] using hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hji' hjni'
  · have hi_eq : i.val = m - 1 := by omega
    have hni : nextIdx i = ⟨0, by omega⟩ := by
      ext; simp [nextIdx, show i.val + 1 = m by omega]
    rw [hni]
    have hj0 : 0 < j.val := by
      by_contra h0
      apply hjni
      rw [hni]; ext; simp; omega
    have hjm : j.val < m - 1 := by
      have : j.val ≠ i.val := fun h => hji (Fin.ext h)
      omega
    have hneg := cross_neg_of_lt (by omega) hc (m - 1) (by omega) j.val hj0 hjm
    have hid : cross (planePoint (A ⟨0, by omega⟩) - planePoint (A ⟨i.val, by omega⟩))
                     (planePoint (A ⟨j.val, by omega⟩) - planePoint (A ⟨i.val, by omega⟩)) =
        - cross (planePoint (A ⟨m - 1, by omega⟩) - planePoint (A ⟨0, by omega⟩))
                (planePoint (A ⟨j.val, by omega⟩) - planePoint (A ⟨0, by omega⟩)) := by
      simp only [hi_eq, cross, PiLp.sub_apply]; ring
    linarith

private def edgeTerm (P Q : Point) : ℤ := P.1 * Q.2 - P.2 * Q.1

private lemma edgeTerm_antisymm (P Q : Point) : edgeTerm P Q + edgeTerm Q P = 0 := by
  simp only [edgeTerm]; ring

private lemma shoelace_split {k : ℕ} (A : Fin k → Point) (b : ℕ) (hb2 : 2 ≤ b) (hbk : b ≤ k - 2) :
    shoelace A =
      shoelace (prefixPoly A (b + 1) (by omega)) +
        shoelace (prefixPoly (rotatePoly A ⟨b, by omega⟩) (k - b + 1) (by omega)) := by
  have hk : 3 ≤ k := by omega
  -- Rewrite first shoelace
  have h1 : shoelace (prefixPoly A (b + 1) (by omega)) =
      (∑ i : Fin b, edgeTerm (A ⟨i.val, by omega⟩) (A ⟨i.val + 1, by omega⟩)) +
        edgeTerm (A ⟨b, by omega⟩) (A ⟨0, by omega⟩) := by
    dsimp [shoelace, prefixPoly]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hni : nextIdx i.castSucc = ⟨i.val + 1, by omega⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : i.val + 1 < b + 1)]
      rw [hni]; rfl
    · have hnl : nextIdx (Fin.last b) = ⟨0, by omega⟩ := by
        ext; simp [nextIdx]
      rw [hnl]; rfl
  -- Rewrite second shoelace
  have h2 : shoelace (prefixPoly (rotatePoly A ⟨b, by omega⟩) (k - b + 1) (by omega)) =
      (∑ i : Fin (k - b), edgeTerm (A ⟨b + i.val, by omega⟩)
          (A (nextIdx ⟨b + i.val, by omega⟩))) +
        edgeTerm (A ⟨0, by omega⟩) (A ⟨b, by omega⟩) := by
    dsimp [shoelace, prefixPoly, rotatePoly]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hni : nextIdx i.castSucc = ⟨i.val + 1, by omega⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : i.val + 1 < k - b + 1)]
      rw [hni]
      have hlt1 : b + i.val < k := by omega
      simp only [Fin.val_castSucc, Nat.mod_eq_of_lt hlt1]
      by_cases hi : b + i.val + 1 < k
      · have hnk : nextIdx (⟨b + i.val, hlt1⟩ : Fin k) = ⟨b + i.val + 1, hi⟩ := by
          ext; simp [nextIdx, Nat.mod_eq_of_lt hi]
        rw [hnk]
        simp only [← add_assoc]
        simp only [show (b + i.val + 1) % k = b + i.val + 1 by
          rw [Nat.mod_eq_of_lt (by omega)]]
        rfl
      · have heq : b + (i.val + 1) = k := by omega
        have hnk : nextIdx (⟨b + i.val, hlt1⟩ : Fin k) = ⟨0, by omega⟩ := by
          ext; simp [nextIdx, show b + i.val + 1 = k by omega]
        rw [hnk]
        simp only [heq, Nat.mod_self]
        rfl
    · have hnl : nextIdx (Fin.last (k - b)) = ⟨0, by omega⟩ := by
        ext; simp [nextIdx]
      rw [hnl]
      simp only [Fin.val_last, show b + (k - b) = k by omega, Nat.mod_self, add_zero,
        Nat.mod_eq_of_lt (by omega : b < k)]
      rfl
  rw [h1, h2]
  have hcancel : edgeTerm (A ⟨b, by omega⟩) (A ⟨0, by omega⟩) +
      edgeTerm (A ⟨0, by omega⟩) (A ⟨b, by omega⟩) = 0 := edgeTerm_antisymm _ _
  have hsumA : shoelace A =
      (∑ i : Fin b, edgeTerm (A ⟨i.val, by omega⟩) (A ⟨i.val + 1, by omega⟩)) +
        ∑ i : Fin (k - b), edgeTerm (A ⟨b + i.val, by omega⟩)
          (A (nextIdx ⟨b + i.val, by omega⟩)) := by
    dsimp [shoelace]
    have hfin : b + (k - b) = k := by omega
    have hleft : (∑ i : Fin b, edgeTerm (A ⟨i.val, by omega⟩) (A ⟨i.val + 1, by omega⟩)) =
        ∑ i : Fin b, ((A (Fin.cast hfin (Fin.castAdd (k - b) i))).1 *
          (A (nextIdx (Fin.cast hfin (Fin.castAdd (k - b) i)))).2 -
          (A (Fin.cast hfin (Fin.castAdd (k - b) i))).2 *
          (A (nextIdx (Fin.cast hfin (Fin.castAdd (k - b) i)))).1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnk : nextIdx (Fin.cast hfin (Fin.castAdd (k - b) i)) = ⟨i.val + 1, by omega⟩ := by
        ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : i.val + 1 < k)]
      rw [hnk]; rfl
    have hright : (∑ i : Fin (k - b), edgeTerm (A ⟨b + i.val, by omega⟩)
          (A (nextIdx ⟨b + i.val, by omega⟩))) =
        ∑ i : Fin (k - b), ((A (Fin.cast hfin (Fin.natAdd b i))).1 *
          (A (nextIdx (Fin.cast hfin (Fin.natAdd b i)))).2 -
          (A (Fin.cast hfin (Fin.natAdd b i))).2 *
          (A (nextIdx (Fin.cast hfin (Fin.natAdd b i)))).1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq1 : Fin.cast hfin (Fin.natAdd b i) = ⟨b + i.val, by omega⟩ := by ext; simp
      rw [heq1]; rfl
    have hadd := Fin.sum_univ_add (a := b) (b := k - b) (fun x : Fin (b + (k - b)) =>
      ((A (Fin.cast hfin x)).1 * (A (nextIdx (Fin.cast hfin x))).2 -
       (A (Fin.cast hfin x)).2 * (A (nextIdx (Fin.cast hfin x))).1))
    rw [hleft, hright, ← hadd]
    exact (Fintype.sum_equiv (finCongr hfin) _ _ (fun _ => rfl)).symm
  linarith

/-! ### Base case k = 3 -/

private lemma shoelace_fin3 (A : Fin 3 → Point) :
    shoelace A = ((A 1).1 - (A 0).1) * ((A 2).2 - (A 0).2) -
                 ((A 1).2 - (A 0).2) * ((A 2).1 - (A 0).1) := by
  simp only [shoelace, Fin.sum_univ_three]
  have h0 : nextIdx (0 : Fin 3) = 1 := by decide
  have h1 : nextIdx (1 : Fin 3) = 2 := by decide
  have h2 : nextIdx (2 : Fin 3) = 0 := by decide
  rw [h0, h1, h2]
  ring

private lemma four_mul_shoelace_sq_fin3 (A : Fin 3 → Point) :
    4 * shoelace A ^ 2 =
      2 * sqDist (A 0) (A 1) * sqDist (A 1) (A 2) +
      2 * sqDist (A 1) (A 2) * sqDist (A 2) (A 0) +
      2 * sqDist (A 2) (A 0) * sqDist (A 0) (A 1) -
      sqDist (A 0) (A 1) ^ 2 - sqDist (A 1) (A 2) ^ 2 - sqDist (A 2) (A 0) ^ 2 := by
  rw [shoelace_fin3]
  simp only [sqDist]
  ring

private lemma dvd_of_prime_pow_dvd_sq_int {p a : ℕ} (hp : p.Prime) {W : ℤ}
    (h : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ W ^ 2) : ((p ^ (a + 1) : ℕ) : ℤ) ∣ W := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_natCast] at h ⊢
  rw [Int.natAbs_pow] at h
  by_cases hw : W.natAbs = 0
  · simp [hw]
  have hle : 2 * a + 1 ≤ (W.natAbs ^ 2).factorization p :=
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hw)).mp h
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
  have hle' : a + 1 ≤ W.natAbs.factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization hw).mpr hle'

private lemma dvd_of_prime_pow_dvd_sq_even_int {p t : ℕ} (hp : p.Prime) {W : ℤ}
    (h : ((p ^ (2 * t) : ℕ) : ℤ) ∣ W ^ 2) : ((p ^ t : ℕ) : ℤ) ∣ W := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_natCast] at h ⊢
  rw [Int.natAbs_pow] at h
  by_cases hw : W.natAbs = 0
  · simp [hw]
  have hle : 2 * t ≤ (W.natAbs ^ 2).factorization p :=
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hw)).mp h
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
  have hle' : t ≤ W.natAbs.factorization p := by omega
  exact (hp.pow_dvd_iff_le_factorization hw).mpr hle'

private lemma dvd_shoelace_k3 {p t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (A : Fin 3 → Point)
    (hdvd : ∀ i : Fin 3, ((p ^ t : ℕ) : ℤ) ∣ sqDist (A i) (A (nextIdx i))) :
    ((p ^ t : ℕ) : ℤ) ∣ shoelace A := by
  have ha : ((p ^ t : ℕ) : ℤ) ∣ sqDist (A 0) (A 1) := by
    have h0 : nextIdx (0 : Fin 3) = 1 := by decide
    simpa [h0] using hdvd 0
  have hb : ((p ^ t : ℕ) : ℤ) ∣ sqDist (A 1) (A 2) := by
    have h1 : nextIdx (1 : Fin 3) = 2 := by decide
    simpa [h1] using hdvd 1
  have hc : ((p ^ t : ℕ) : ℤ) ∣ sqDist (A 2) (A 0) := by
    have h2 : nextIdx (2 : Fin 3) = 0 := by decide
    simpa [h2] using hdvd 2
  set d : ℤ := ((p ^ t : ℕ) : ℤ)
  have h4 : d ^ 2 ∣ 4 * shoelace A ^ 2 := by
    rw [four_mul_shoelace_sq_fin3]
    have h1 : d ^ 2 ∣ 2 * sqDist (A 0) (A 1) * sqDist (A 1) (A 2) := by
      rcases ha with ⟨x, hx⟩; rcases hb with ⟨y, hy⟩
      exact ⟨2 * x * y, by rw [hx, hy]; ring⟩
    have h2 : d ^ 2 ∣ 2 * sqDist (A 1) (A 2) * sqDist (A 2) (A 0) := by
      rcases hb with ⟨x, hx⟩; rcases hc with ⟨y, hy⟩
      exact ⟨2 * x * y, by rw [hx, hy]; ring⟩
    have h3 : d ^ 2 ∣ 2 * sqDist (A 2) (A 0) * sqDist (A 0) (A 1) := by
      rcases hc with ⟨x, hx⟩; rcases ha with ⟨y, hy⟩
      exact ⟨2 * x * y, by rw [hx, hy]; ring⟩
    have h5 : d ^ 2 ∣ sqDist (A 0) (A 1) ^ 2 := pow_dvd_pow_of_dvd ha 2
    have h6 : d ^ 2 ∣ sqDist (A 1) (A 2) ^ 2 := pow_dvd_pow_of_dvd hb 2
    have h7 : d ^ 2 ∣ sqDist (A 2) (A 0) ^ 2 := pow_dvd_pow_of_dvd hc 2
    exact (((((h1.add h2).add h3).sub h5).sub h6).sub h7)
  have hcop : IsCoprime (d ^ 2) (4 : ℤ) := by
    have hcop2 : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun h =>
        hp2 ((Nat.dvd_prime hp).mp h |>.resolve_left (by norm_num)).symm)
    have hcop_pow : Nat.Coprime ((p ^ t) ^ 2) 4 := by
      simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (hcop2.pow_left t |>.pow_left 2 |>.pow_right 2)
    simpa [d] using hcop_pow.isCoprime
  have hsq : ((p ^ (2 * t) : ℕ) : ℤ) ∣ shoelace A ^ 2 := by
    have hd2 : ((p ^ (2 * t) : ℕ) : ℤ) = d ^ 2 := by
      dsimp [d]; rw [← pow_mul, mul_comm]
    rw [hd2]
    exact hcop.dvd_of_dvd_mul_left h4
  exact dvd_of_prime_pow_dvd_sq_even_int hp hsq

/-! ### Ptolemy's theorem and p-adic valuation step -/

private noncomputable def toC (P : Plane) : ℂ := ⟨P 0, P 1⟩

private lemma toC_sub (P Q : Plane) : toC (P - Q) = toC P - toC Q := by
  apply Complex.ext <;> simp [toC]

private lemma normSq_toC_sub (P Q : Plane) : Complex.normSq (toC P - toC Q) = dist P Q ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [toC, Complex.normSq_apply, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  ring

private lemma norm_toC_sub (P Q : Plane) : ‖toC P - toC Q‖ = dist P Q := by
  rw [← Real.sqrt_sq dist_nonneg, ← normSq_toC_sub, Complex.norm_def]

private lemma toC_sub_ne_zero_of_cross {P Q R : Plane} (h : cross (P - Q) R ≠ 0) :
    toC P - toC Q ≠ 0 := by
  intro h0
  have : P - Q = 0 := by
    ext i; fin_cases i
    · simpa [toC, Complex.ext_iff] using congrArg Complex.re h0
    · simpa [toC, Complex.ext_iff] using congrArg Complex.im h0
  apply h
  simp [this, cross]

private lemma im_div_neg_of_cross_pos {u v : Plane} (hc : 0 < cross u v) :
    (toC u / toC v).im < 0 := by
  have hv : toC v ≠ 0 := by
    intro h0
    have : v = 0 := by
      ext i; fin_cases i
      · simpa [toC, Complex.ext_iff] using congrArg Complex.re h0
      · simpa [toC, Complex.ext_iff] using congrArg Complex.im h0
    simp [this, cross] at hc
  have hns : 0 < Complex.normSq (toC v) := Complex.normSq_pos.mpr hv
  rw [Complex.div_im, ← sub_div, div_neg_iff]
  right
  refine ⟨?_, hns⟩
  have : (toC u).im * (toC v).re - (toC u).re * (toC v).im = - cross u v := by
    simp [cross, toC]
  linarith

private lemma im_div_pos_of_cross_pos {u v : Plane} (hc : 0 < cross v u) :
    0 < (toC u / toC v).im := by
  have hv : toC v ≠ 0 := by
    intro h0
    have : v = 0 := by
      ext i; fin_cases i
      · simpa [toC, Complex.ext_iff] using congrArg Complex.re h0
      · simpa [toC, Complex.ext_iff] using congrArg Complex.im h0
    simp [this, cross] at hc
  have hns : 0 < Complex.normSq (toC v) := Complex.normSq_pos.mpr hv
  rw [Complex.div_im, ← sub_div, div_pos_iff]
  left
  refine ⟨?_, hns⟩
  have : (toC u).im * (toC v).re - (toC u).re * (toC v).im = cross v u := by
    simp [cross, toC]; ring
  linarith

private lemma ptolemy_plane (P0 P1 P2 P3 O : Plane) (r : ℝ) (hr : 0 < r)
    (h0 : dist O P0 = r) (h1 : dist O P1 = r) (h2 : dist O P2 = r) (h3 : dist O P3 = r)
    (hc1 : 0 < cross (P1 - P0) (P2 - P0))
    (hc2 : 0 < cross (P2 - P0) (P3 - P0))
    (hc3 : 0 < cross (P3 - P2) (P1 - P2))
    (hc4 : 0 < cross (P2 - P1) (P3 - P1)) :
    dist P0 P3 * dist P1 P2 + dist P0 P1 * dist P2 P3 = dist P0 P2 * dist P1 P3 := by
  set z0 := toC P0 - toC O
  set z1 := toC P1 - toC O
  set z2 := toC P2 - toC O
  set z3 := toC P3 - toC O
  have hz0 : z0 * starRingEnd ℂ z0 = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj, normSq_toC_sub, dist_comm, h0]
  have hz1 : z1 * starRingEnd ℂ z1 = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj, normSq_toC_sub, dist_comm, h1]
  have hz2 : z2 * starRingEnd ℂ z2 = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj, normSq_toC_sub, dist_comm, h2]
  have hz3 : z3 * starRingEnd ℂ z3 = (r : ℂ) ^ 2 := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow, Complex.ofReal_inj, normSq_toC_sub, dist_comm, h3]
  have h20 : z2 - z0 ≠ 0 := by
    simpa [z2, z0] using toC_sub_ne_zero_of_cross hc2.ne'
  have h31 : z3 - z1 ≠ 0 := by
    have : cross (P3 - P1) (P2 - P1) ≠ 0 := by
      have : cross (P3 - P1) (P2 - P1) = - cross (P2 - P1) (P3 - P1) := by simp [cross]; ring
      linarith
    simpa [z3, z1] using toC_sub_ne_zero_of_cross this
  have h32 : z3 - z2 ≠ 0 := by
    simpa [z3, z2] using toC_sub_ne_zero_of_cross hc3.ne'
  have h21 : z2 - z1 ≠ 0 := by
    simpa [z2, z1] using toC_sub_ne_zero_of_cross hc4.ne'
  set cr : ℂ := ((z1 - z0) * (z3 - z2)) / ((z2 - z0) * (z3 - z1))
  have hden : (z2 - z0) * (z3 - z1) ≠ 0 := mul_ne_zero h20 h31
  have hr_ne : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.ne')
  have hz0_ne : z0 ≠ 0 := fun h => hr_ne (by simpa [h] using hz0.symm)
  have hz1_ne : z1 ≠ 0 := fun h => hr_ne (by simpa [h] using hz1.symm)
  have hz2_ne : z2 ≠ 0 := fun h => hr_ne (by simpa [h] using hz2.symm)
  have hz3_ne : z3 ≠ 0 := fun h => hr_ne (by simpa [h] using hz3.symm)
  have hc0 : starRingEnd ℂ z0 = (r : ℂ) ^ 2 / z0 := eq_div_of_mul_eq hz0_ne (by rw [mul_comm]; exact hz0)
  have hc1' : starRingEnd ℂ z1 = (r : ℂ) ^ 2 / z1 := eq_div_of_mul_eq hz1_ne (by rw [mul_comm]; exact hz1)
  have hc2' : starRingEnd ℂ z2 = (r : ℂ) ^ 2 / z2 := eq_div_of_mul_eq hz2_ne (by rw [mul_comm]; exact hz2)
  have hc3' : starRingEnd ℂ z3 = (r : ℂ) ^ 2 / z3 := eq_div_of_mul_eq hz3_ne (by rw [mul_comm]; exact hz3)
  have hcr_conj : starRingEnd ℂ cr = cr := by
    have hsub10 : starRingEnd ℂ (z1 - z0) = (r : ℂ) ^ 2 / z1 - (r : ℂ) ^ 2 / z0 := by
      rw [map_sub, hc1', hc0]
    have hsub32 : starRingEnd ℂ (z3 - z2) = (r : ℂ) ^ 2 / z3 - (r : ℂ) ^ 2 / z2 := by
      rw [map_sub, hc3', hc2']
    have hsub20 : starRingEnd ℂ (z2 - z0) = (r : ℂ) ^ 2 / z2 - (r : ℂ) ^ 2 / z0 := by
      rw [map_sub, hc2', hc0]
    have hsub31 : starRingEnd ℂ (z3 - z1) = (r : ℂ) ^ 2 / z3 - (r : ℂ) ^ 2 / z1 := by
      rw [map_sub, hc3', hc1']
    dsimp [cr]
    have hden_conj : starRingEnd ℂ ((z2 - z0) * (z3 - z1)) ≠ 0 := by
      intro h; apply hden
      have h' := congrArg (starRingEnd ℂ) h
      simpa using h'
    rw [map_div₀, div_eq_div_iff hden_conj hden, map_mul, map_mul]
    rw [hsub10, hsub32, hsub20, hsub31]
    field_simp [hz0_ne, hz1_ne, hz2_ne, hz3_ne]
    ring
  have hcr_im : cr.im = 0 := by
    have := congrArg Complex.im hcr_conj
    simp only [Complex.conj_im] at this
    linarith
  set t : ℝ := cr.re
  have hcr_eq : cr = (t : ℂ) := Complex.ext rfl hcr_im
  have h_id1 : (z1 - z0) / (z2 - z0) = (t : ℂ) * ((z3 - z1) / (z3 - z2)) := by
    rw [← hcr_eq]; dsimp [cr]; field_simp [h20, h31, h32]
  have h_id2 : (z3 - z0) / (z2 - z0) = (1 - (t : ℂ)) * ((z3 - z1) / (z2 - z1)) := by
    have h1cr : 1 - cr = ((z3 - z0) * (z2 - z1)) / ((z2 - z0) * (z3 - z1)) := by
      dsimp [cr]; field_simp [hden]; ring
    rw [← hcr_eq, h1cr]; field_simp [h20, h31, h21]
  have him_lhs1 : ((z1 - z0) / (z2 - z0)).im < 0 := by
    rw [show z1 - z0 = toC (P1 - P0) by rw [toC_sub]; simp [z0, z1]]
    rw [show z2 - z0 = toC (P2 - P0) by rw [toC_sub]; simp [z0, z2]]
    exact im_div_neg_of_cross_pos hc1
  have him_rhs1 : ((z3 - z1) / (z3 - z2)).im < 0 := by
    rw [show z3 - z1 = toC (P3 - P1) by rw [toC_sub]; simp [z1, z3]]
    rw [show z3 - z2 = toC (P3 - P2) by rw [toC_sub]; simp [z2, z3]]
    apply im_div_neg_of_cross_pos
    have : cross (P3 - P1) (P3 - P2) = cross (P3 - P2) (P1 - P2) := by simp [cross]; ring
    linarith
  have ht_pos : 0 < t := by
    have := congrArg Complex.im h_id1
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
    nlinarith
  have him_lhs2 : 0 < ((z3 - z0) / (z2 - z0)).im := by
    rw [show z3 - z0 = toC (P3 - P0) by rw [toC_sub]; simp [z0, z3]]
    rw [show z2 - z0 = toC (P2 - P0) by rw [toC_sub]; simp [z0, z2]]
    exact im_div_pos_of_cross_pos hc2
  have him_rhs2 : 0 < ((z3 - z1) / (z2 - z1)).im := by
    rw [show z3 - z1 = toC (P3 - P1) by rw [toC_sub]; simp [z1, z3]]
    rw [show z2 - z1 = toC (P2 - P1) by rw [toC_sub]; simp [z1, z2]]
    exact im_div_pos_of_cross_pos hc4
  have ht_lt : t < 1 := by
    have := congrArg Complex.im h_id2
    have h1t : (1 - (t : ℂ)).re = 1 - t := by simp
    have h1ti : (1 - (t : ℂ)).im = 0 := by simp
    rw [Complex.mul_im, h1t, h1ti, zero_mul, add_zero] at this
    nlinarith
  have hn1 : dist P0 P3 * dist P1 P2 = (1 - t) * (dist P0 P2 * dist P1 P3) := by
    have h1cr : 1 - cr = ((z3 - z0) * (z2 - z1)) / ((z2 - z0) * (z3 - z1)) := by
      dsimp [cr]; field_simp [hden]; ring
    have h1t : (z3 - z0) * (z2 - z1) = (1 - (t : ℂ)) * ((z2 - z0) * (z3 - z1)) := by
      rw [← hcr_eq, h1cr]; field_simp [hden]
    have hnorm := congrArg (‖·‖) h1t
    simp only [norm_mul] at hnorm
    have h1tnorm : ‖(1 - (t : ℂ))‖ = 1 - t := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by simp, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
    rw [h1tnorm] at hnorm
    have hd03 : ‖z3 - z0‖ = dist P0 P3 := by
      rw [show z3 - z0 = toC P3 - toC P0 by simp [z0, z3], norm_toC_sub, dist_comm]
    have hd12 : ‖z2 - z1‖ = dist P1 P2 := by
      rw [show z2 - z1 = toC P2 - toC P1 by simp [z1, z2], norm_toC_sub, dist_comm]
    have hd02 : ‖z2 - z0‖ = dist P0 P2 := by
      rw [show z2 - z0 = toC P2 - toC P0 by simp [z0, z2], norm_toC_sub, dist_comm]
    have hd13 : ‖z3 - z1‖ = dist P1 P3 := by
      rw [show z3 - z1 = toC P3 - toC P1 by simp [z1, z3], norm_toC_sub, dist_comm]
    rw [hd03, hd12, hd02, hd13] at hnorm
    exact hnorm
  have hn2 : dist P0 P1 * dist P2 P3 = t * (dist P0 P2 * dist P1 P3) := by
    have ht' : (z1 - z0) * (z3 - z2) = (t : ℂ) * ((z2 - z0) * (z3 - z1)) := by
      rw [← hcr_eq]; dsimp [cr]; field_simp [hden]
    have hnorm := congrArg (‖·‖) ht'
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at hnorm
    have hd01 : ‖z1 - z0‖ = dist P0 P1 := by
      rw [show z1 - z0 = toC P1 - toC P0 by simp [z0, z1], norm_toC_sub, dist_comm]
    have hd23 : ‖z3 - z2‖ = dist P2 P3 := by
      rw [show z3 - z2 = toC P3 - toC P2 by simp [z2, z3], norm_toC_sub, dist_comm]
    have hd02 : ‖z2 - z0‖ = dist P0 P2 := by
      rw [show z2 - z0 = toC P2 - toC P0 by simp [z0, z2], norm_toC_sub, dist_comm]
    have hd13 : ‖z3 - z1‖ = dist P1 P3 := by
      rw [show z3 - z1 = toC P3 - toC P1 by simp [z1, z3], norm_toC_sub, dist_comm]
    rw [hd01, hd23, hd02, hd13] at hnorm
    exact hnorm
  linarith

private lemma ptolemy_sqDist {k : ℕ} (hk : 4 ≤ k) {A : Fin k → Point}
    (hc : strictConvexPos A) (hcyc : cyclic A)
    (m : ℕ) (hm2 : 2 ≤ m) (hm1 : m + 1 < k) :
    let X : ℕ := (sqDist (A ⟨0, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs *
                 (sqDist (A ⟨m - 1, by omega⟩) (A ⟨m, by omega⟩)).natAbs
    let Y : ℕ := (sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩)).natAbs *
                 (sqDist (A ⟨m, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs
    let Z : ℕ := (sqDist (A ⟨0, by omega⟩) (A ⟨m, by omega⟩)).natAbs *
                 (sqDist (A ⟨m - 1, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs
    ((Z : ℤ) - X - Y) ^ 2 = 4 * X * Y := by
  intro X Y Z
  rcases hcyc with ⟨O, r, hr, hdist⟩
  let P0 := planePoint (A ⟨0, by omega⟩)
  let P1 := planePoint (A ⟨m - 1, by omega⟩)
  let P2 := planePoint (A ⟨m, by omega⟩)
  let P3 := planePoint (A ⟨m + 1, hm1⟩)
  have hc1 : 0 < cross (P1 - P0) (P2 - P0) := by
    have hneg := cross_neg_of_lt (by omega) hc m (by omega) (m - 1) (by omega) (by omega)
    have hid : cross (P1 - P0) (P2 - P0) = - cross (P2 - P0) (P1 - P0) := by
      simp only [cross]; ring
    linarith
  have hc2 : 0 < cross (P2 - P0) (P3 - P0) := by
    have hneg := cross_neg_of_lt (by omega) hc (m + 1) hm1 m (by omega) (by omega)
    have hid : cross (P2 - P0) (P3 - P0) = - cross (P3 - P0) (P2 - P0) := by
      simp only [cross]; ring
    linarith
  have hc3 : 0 < cross (P3 - P2) (P1 - P2) := by
    have hnext : nextIdx (⟨m, by omega⟩ : Fin k) = ⟨m + 1, hm1⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hm1]
    have h1 : (⟨m - 1, by omega⟩ : Fin k) ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨m - 1, by omega⟩ : Fin k) ≠ nextIdx ⟨m, by omega⟩ := by
      rw [hnext]; exact Fin.ne_of_val_ne (by dsimp; omega)
    simpa [P1, P2, P3, hnext] using hc ⟨m, by omega⟩ ⟨m - 1, by omega⟩ h1 h2
  have hc4 : 0 < cross (P2 - P1) (P3 - P1) := by
    have hmk : m - 1 + 1 < k := by omega
    have hnext : nextIdx (⟨m - 1, by omega⟩ : Fin k) = ⟨m, by omega⟩ := by
      ext; simp [nextIdx, Nat.mod_eq_of_lt hmk]; omega
    have h1 : (⟨m + 1, hm1⟩ : Fin k) ≠ ⟨m - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨m + 1, hm1⟩ : Fin k) ≠ nextIdx ⟨m - 1, by omega⟩ := by
      rw [hnext]; exact Fin.ne_of_val_ne (by dsimp; omega)
    simpa [P1, P2, P3, hnext] using hc ⟨m - 1, by omega⟩ ⟨m + 1, hm1⟩ h1 h2
  have hpt := ptolemy_plane P0 P1 P2 P3 O r hr (hdist _) (hdist _) (hdist _) (hdist _)
    hc1 hc2 hc3 hc4
  -- Convert dist P_i P_j to Real.sqrt of natural numbers
  have hX : (dist P0 P3 * dist P1 P2) ^ 2 = (X : ℝ) := by
    rw [mul_pow, dist_planePoint_eq_sqrt_sqDist, dist_planePoint_eq_sqrt_sqDist]
    have h03 : 0 ≤ sqDist (A ⟨0, by omega⟩) (A ⟨m + 1, hm1⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    have h12 : 0 ≤ sqDist (A ⟨m - 1, by omega⟩) (A ⟨m, by omega⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    rw [Real.sq_sqrt (by exact_mod_cast h03), Real.sq_sqrt (by exact_mod_cast h12)]
    dsimp [X]
    have h03' : sqDist (A ⟨0, by omega⟩) (A ⟨m + 1, hm1⟩) =
        ((sqDist (A ⟨0, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h03).symm
    have h12' : sqDist (A ⟨m - 1, by omega⟩) (A ⟨m, by omega⟩) =
        ((sqDist (A ⟨m - 1, by omega⟩) (A ⟨m, by omega⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h12).symm
    rw [h03', h12']; norm_cast
  have hY : (dist P0 P1 * dist P2 P3) ^ 2 = (Y : ℝ) := by
    rw [mul_pow, dist_planePoint_eq_sqrt_sqDist, dist_planePoint_eq_sqrt_sqDist]
    have h01 : 0 ≤ sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    have h23 : 0 ≤ sqDist (A ⟨m, by omega⟩) (A ⟨m + 1, hm1⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    rw [Real.sq_sqrt (by exact_mod_cast h01), Real.sq_sqrt (by exact_mod_cast h23)]
    dsimp [Y]
    have h01' : sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩) =
        ((sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h01).symm
    have h23' : sqDist (A ⟨m, by omega⟩) (A ⟨m + 1, hm1⟩) =
        ((sqDist (A ⟨m, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h23).symm
    rw [h01', h23']; norm_cast
  have hZ : (dist P0 P2 * dist P1 P3) ^ 2 = (Z : ℝ) := by
    rw [mul_pow, dist_planePoint_eq_sqrt_sqDist, dist_planePoint_eq_sqrt_sqDist]
    have h02 : 0 ≤ sqDist (A ⟨0, by omega⟩) (A ⟨m, by omega⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    have h13 : 0 ≤ sqDist (A ⟨m - 1, by omega⟩) (A ⟨m + 1, hm1⟩) :=
      (sqDist_pos_of_ne (by omega) hc (Fin.ne_of_val_ne (by dsimp; omega))).le
    rw [Real.sq_sqrt (by exact_mod_cast h02), Real.sq_sqrt (by exact_mod_cast h13)]
    dsimp [Z]
    have h02' : sqDist (A ⟨0, by omega⟩) (A ⟨m, by omega⟩) =
        ((sqDist (A ⟨0, by omega⟩) (A ⟨m, by omega⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h02).symm
    have h13' : sqDist (A ⟨m - 1, by omega⟩) (A ⟨m + 1, hm1⟩) =
        ((sqDist (A ⟨m - 1, by omega⟩) (A ⟨m + 1, hm1⟩)).natAbs : ℤ) :=
      (Int.natAbs_of_nonneg h13).symm
    rw [h02', h13']; norm_cast
  have hreal : ((Z : ℝ) - X - Y) ^ 2 = 4 * X * Y := by
    set u := dist P0 P3 * dist P1 P2
    set v := dist P0 P1 * dist P2 P3
    set w := dist P0 P2 * dist P1 P3
    have huv : w ^ 2 = (u + v) ^ 2 := by rw [hpt]
    have h2 : (w ^ 2 - u ^ 2 - v ^ 2) ^ 2 = 4 * u ^ 2 * v ^ 2 := by
      calc (w ^ 2 - u ^ 2 - v ^ 2) ^ 2
          = ((u + v) ^ 2 - u ^ 2 - v ^ 2) ^ 2 := by rw [huv]
        _ = (2 * u * v) ^ 2 := by ring
        _ = 4 * u ^ 2 * v ^ 2 := by ring
    rwa [hX, hY, hZ] at h2
  exact_mod_cast hreal

private lemma valuation_step {p X Y Z : ℕ} (hp : p.Prime)
    (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z)
    (heq : ((Z : ℤ) - X - Y) ^ 2 = 4 * X * Y)
    (hYZ : Z.factorization p < Y.factorization p) :
    X.factorization p = Z.factorization p := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- X.factorization p < Z.factorization p
    set a := X.factorization p
    have haZ : p ^ (a + 1) ∣ Z := (hp.pow_dvd_iff_le_factorization hZ.ne').mpr (by omega)
    have haY : p ^ (a + 1) ∣ Y := (hp.pow_dvd_iff_le_factorization hY.ne').mpr (by omega)
    have h2a : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ ((Z : ℤ) - X - Y) ^ 2 := by
      rw [heq]
      have hdX : ((p ^ a : ℕ) : ℤ) ∣ (X : ℤ) := by
        exact_mod_cast (hp.pow_dvd_iff_le_factorization hX.ne').mpr le_rfl
      have hdY : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Y : ℤ) := by exact_mod_cast haY
      rcases hdX with ⟨x, hx⟩
      rcases hdY with ⟨y, hy⟩
      refine ⟨4 * x * y, ?_⟩
      rw [hx, hy]
      push_cast
      rw [show 2 * a + 1 = a + (a + 1) by omega, pow_add]
      ring
    have hdvdW : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Z : ℤ) - X - Y :=
      dvd_of_prime_pow_dvd_sq_int hp h2a
    have hdvdX : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (X : ℤ) := by
      have h1 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Z : ℤ) := by exact_mod_cast haZ
      have h2 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Y : ℤ) := by exact_mod_cast haY
      have h3 : (X : ℤ) = (Z : ℤ) - Y - ((Z : ℤ) - X - Y) := by ring
      rw [h3]
      exact (h1.sub h2).sub hdvdW
    have hdvdX_nat : p ^ (a + 1) ∣ X := by exact_mod_cast hdvdX
    have hle := (hp.pow_dvd_iff_le_factorization hX.ne').mp hdvdX_nat
    omega
  · -- Z.factorization p < X.factorization p
    set a := Z.factorization p
    have haX : p ^ (a + 1) ∣ X := (hp.pow_dvd_iff_le_factorization hX.ne').mpr (by omega)
    have haY : p ^ (a + 1) ∣ Y := (hp.pow_dvd_iff_le_factorization hY.ne').mpr (by omega)
    have h2a : ((p ^ (2 * a + 1) : ℕ) : ℤ) ∣ ((Z : ℤ) - X - Y) ^ 2 := by
      rw [heq]
      have hdX : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (X : ℤ) := by exact_mod_cast haX
      have hdY : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Y : ℤ) := by exact_mod_cast haY
      rcases hdX with ⟨x, hx⟩
      rcases hdY with ⟨y, hy⟩
      refine ⟨4 * p * x * y, ?_⟩
      rw [hx, hy]
      push_cast
      rw [show 2 * a + 1 = a + 1 + a by omega]
      ring
    have hdvdW : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Z : ℤ) - X - Y :=
      dvd_of_prime_pow_dvd_sq_int hp h2a
    have hdvdZ : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Z : ℤ) := by
      have h1 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (X : ℤ) := by exact_mod_cast haX
      have h2 : ((p ^ (a + 1) : ℕ) : ℤ) ∣ (Y : ℤ) := by exact_mod_cast haY
      have h3 : (Z : ℤ) = ((Z : ℤ) - X - Y) + X + Y := by ring
      rw [h3]
      exact (hdvdW.add h1).add h2
    have hdvdZ_nat : p ^ (a + 1) ∣ Z := by exact_mod_cast hdvdZ
    have hle := (hp.pow_dvd_iff_le_factorization hZ.ne').mp hdvdZ_nat
    omega

private lemma main_prime_pow (k : ℕ) :
    3 ≤ k →
    ∀ (p t : ℕ), p.Prime → p ≠ 2 → 1 ≤ t →
    ∀ A : Fin k → Point,
      strictConvexPos A →
      cyclic A →
      (∀ i : Fin k, ((p ^ t : ℕ) : ℤ) ∣ sqDist (A i) (A (nextIdx i))) →
      ((p ^ t : ℕ) : ℤ) ∣ shoelace A := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk p t hp hp2 ht A hc hcyc hdvd
    by_cases hk3 : k = 3
    · subst hk3
      exact dvd_shoelace_k3 hp hp2 A hdvd
    · have hk4 : 4 ≤ k := by omega
      by_cases hdiag : ∃ (a b : Fin k), a ≠ b ∧ b ≠ nextIdx a ∧ a ≠ nextIdx b ∧
          ((p ^ t : ℕ) : ℤ) ∣ sqDist (A a) (A b)
      · rcases hdiag with ⟨a, b, hab, hbna, hanb, hdvd_ab⟩
        let A' := rotatePoly A a
        have hc' : strictConvexPos A' := rotatePoly_strictConvexPos hc a
        have hcyc' : cyclic A' := rotatePoly_cyclic hcyc a
        have hsh' : shoelace A' = shoelace A := rotatePoly_shoelace A a
        have hdvd' : ∀ i : Fin k, ((p ^ t : ℕ) : ℤ) ∣ sqDist (A' i) (A' (nextIdx i)) := by
          intro i
          rw [rotatePoly_sqDist_side]
          exact hdvd _
        -- Index b' of b in A'
        let b' : Fin k := ⟨(k - a.val % k + b.val) % k, Nat.mod_lt _ (by omega)⟩
        have hb'_eq : A' b' = A b := by
          dsimp [A', rotatePoly, b']
          congr 1; ext; dsimp
          have ha : a.val % k < k := Nat.mod_lt _ (by omega)
          have hb : b.val < k := b.isLt
          rw [Nat.add_mod_mod, ← Nat.mod_add_mod a.val k (k - a.val % k + b.val)]
          rw [show a.val % k + (k - a.val % k + b.val) = k + b.val by omega]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
        have ha'_eq : A' ⟨0, by omega⟩ = A a := by
          dsimp [A', rotatePoly]
          congr 1; ext; simp [Nat.mod_eq_of_lt a.isLt]
        have hb'_ne0 : b' ≠ ⟨0, by omega⟩ := by
          intro h
          apply hab
          have : A' b' = A' ⟨0, by omega⟩ := congrArg A' h
          rw [hb'_eq, ha'_eq] at this
          exact (strictConvexPos_inj (by omega) hc this).symm
        have hb'_ne1 : b' ≠ nextIdx ⟨0, by omega⟩ := by
          intro h
          apply hbna
          have : A' b' = A' (nextIdx ⟨0, by omega⟩) := congrArg A' h
          rw [hb'_eq] at this
          dsimp [A'] at this
          rw [rotatePoly_nextIdx] at this
          have h1 : A b = A (nextIdx a) := by
            simpa [Nat.mod_eq_of_lt a.isLt] using this
          exact strictConvexPos_inj (by omega) hc h1
        have hb'_nelast : ⟨0, by omega⟩ ≠ nextIdx b' := by
          intro h
          apply hanb
          have : A' ⟨0, by omega⟩ = A' (nextIdx b') := congrArg A' h
          rw [ha'_eq] at this
          dsimp [A'] at this
          rw [rotatePoly_nextIdx] at this
          have h1 : A a = A (nextIdx b) := by
            have hb_eq : (⟨(a.val + b'.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b := by
              ext; dsimp [b']
              have ha : a.val % k < k := Nat.mod_lt _ (by omega)
              have hb : b.val < k := b.isLt
              rw [Nat.add_mod_mod, ← Nat.mod_add_mod a.val k (k - a.val % k + b.val)]
              rw [show a.val % k + (k - a.val % k + b.val) = k + b.val by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
            rwa [hb_eq] at this
          exact strictConvexPos_inj (by omega) hc h1
        have hb2 : 2 ≤ b'.val := by
          have h0 : b'.val ≠ 0 := fun h => hb'_ne0 (Fin.ext h)
          have h1 : b'.val ≠ 1 := by
            intro h
            apply hb'_ne1
            ext; simp [nextIdx, Nat.mod_eq_of_lt (by omega : 1 < k), h]
          omega
        have hbk : b'.val ≤ k - 2 := by
          by_contra hgt
          have hlast : b'.val = k - 1 := by omega
          apply hb'_nelast
          ext; simp [nextIdx, hlast, show k - 1 + 1 = k by omega]
        have hdvd_0b : ((p ^ t : ℕ) : ℤ) ∣ sqDist (A' ⟨0, by omega⟩) (A' b') := by
          rw [ha'_eq, hb'_eq]; exact hdvd_ab
        let P1 := prefixPoly A' (b'.val + 1) (by omega)
        let P2 := prefixPoly (rotatePoly A' b') (k - b'.val + 1) (by omega)
        have hP1 : ((p ^ t : ℕ) : ℤ) ∣ shoelace P1 := by
          apply ih (b'.val + 1) (by omega) (by omega) p t hp hp2 ht P1
          · exact prefixPoly_strictConvexPos hc' (b'.val + 1) (by omega) (by omega)
          · exact prefixPoly_cyclic hcyc' (b'.val + 1) (by omega)
          · exact prefixPoly_sqDist_side hdvd' (b'.val + 1) (by omega) (by omega) (by
              simpa [show b'.val + 1 - 1 = b'.val by omega] using hdvd_0b)
        have hP2 : ((p ^ t : ℕ) : ℤ) ∣ shoelace P2 := by
          apply ih (k - b'.val + 1) (by omega) (by omega) p t hp hp2 ht P2
          · exact prefixPoly_strictConvexPos (rotatePoly_strictConvexPos hc' b')
              (k - b'.val + 1) (by omega) (by omega)
          · exact prefixPoly_cyclic (rotatePoly_cyclic hcyc' b') (k - b'.val + 1) (by omega)
          · refine prefixPoly_sqDist_side (fun i => ?_) (k - b'.val + 1) (by omega) (by omega) ?_
            · rw [rotatePoly_sqDist_side]; exact hdvd' _
            · dsimp [rotatePoly]
              have h0b : (⟨b'.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = b' := by
                ext; simp [Nat.mod_eq_of_lt b'.isLt]
              have hkb : (⟨(b'.val + (k - b'.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
                  ⟨0, by omega⟩ := by
                ext; simp [show b'.val + (k - b'.val) = k by omega]
              rw [h0b, hkb, sqDist_symm]
              exact hdvd_0b
        rw [← hsh', shoelace_split A' b'.val hb2 hbk]
        exact hP1.add hP2
      · -- No diagonal is divisible by p ^ t
        push Not at hdiag
        let d : ℕ → ℕ → ℕ := fun i j =>
          if hi : i < k then if hj : j < k then (sqDist (A ⟨i, hi⟩) (A ⟨j, hj⟩)).natAbs else 0 else 0
        have hd_pos : ∀ i j, i < k → j < k → i ≠ j → 0 < d i j := by
          intro i j hi hj hij
          simp only [d, hi, hj, ↓reduceDIte, Int.natAbs_pos]
          have hne : (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := Fin.ne_of_val_ne hij
          have hpos := sqDist_pos_of_ne (by omega) hc hne
          omega
        have hd_side : ∀ i, i + 1 < k → t ≤ (d i (i + 1)).factorization p := by
          intro i hi
          have hpos := hd_pos i (i + 1) (by omega) hi (by omega)
          have hnext : nextIdx (⟨i, by omega⟩ : Fin k) = ⟨i + 1, hi⟩ := by
            ext; simp [nextIdx, Nat.mod_eq_of_lt hi]
          have hdvd_i := hdvd ⟨i, by omega⟩
          rw [hnext] at hdvd_i
          have hdvd_nat : p ^ t ∣ d i (i + 1) := by
            simp only [d, show i < k by omega, hi, ↓reduceDIte, ← Int.natCast_dvd]
            exact hdvd_i
          exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd_nat
        have hd_side_last : t ≤ (d 0 (k - 1)).factorization p := by
          have hpos := hd_pos 0 (k - 1) (by omega) (by omega) (by omega)
          have hnext : nextIdx (⟨k - 1, by omega⟩ : Fin k) = ⟨0, by omega⟩ := by
            ext; simp [nextIdx, show k - 1 + 1 = k by omega]
          have hdvd_i := hdvd ⟨k - 1, by omega⟩
          rw [hnext, sqDist_symm] at hdvd_i
          have hdvd_nat : p ^ t ∣ d 0 (k - 1) := by
            simp only [d, show 0 < k by omega, show k - 1 < k by omega, ↓reduceDIte, ← Int.natCast_dvd]
            exact hdvd_i
          exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd_nat
        have hd_diag : ∀ i j (hi : i < k) (hj : j < k), i ≠ j →
            (⟨j, hj⟩ : Fin k) ≠ nextIdx ⟨i, hi⟩ → (⟨i, hi⟩ : Fin k) ≠ nextIdx ⟨j, hj⟩ →
            (d i j).factorization p < t := by
          intro i j hi hj hij h1 h2
          by_contra hge
          have hle : t ≤ (d i j).factorization p := by omega
          have hdvd_nat : p ^ t ∣ d i j :=
            (hp.pow_dvd_iff_le_factorization (hd_pos i j hi hj hij).ne').mpr hle
          have hdvd_int : ((p ^ t : ℕ) : ℤ) ∣ sqDist (A ⟨i, hi⟩) (A ⟨j, hj⟩) := by
            simp only [d, hi, hj, ↓reduceDIte] at hdvd_nat
            exact Int.natCast_dvd.mpr hdvd_nat
          exact hdiag ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h)) h1 h2 hdvd_int
        -- Prove by induction on m: 1 ≤ m → m ≤ k - 1 → (d 0 m).factorization p < (d 0 1).factorization p?
        -- Actually: for 2 ≤ m ≤ k - 1, (d 0 m).factorization p < (d 0 (m - 1)).factorization p
        have hchain : ∀ m : ℕ, 2 ≤ m → m < k →
            (d 0 m).factorization p < (d 0 (m - 1)).factorization p := by
          intro m
          induction m with
          | zero => intro hm; omega
          | succ m ihm =>
            intro hm2 hm_lt
            by_cases hm_eq : m = 1
            · subst hm_eq
              have h01 : t ≤ (d 0 1).factorization p := hd_side 0 (by omega)
              have h02 : (d 0 2).factorization p < t := by
                apply hd_diag 0 2 (by omega) (by omega) (by omega)
                · simp [Fin.ext_iff, nextIdx, Nat.mod_eq_of_lt (by omega : 1 < k)]
                · intro h
                  have hval := congrArg Fin.val h
                  simp [nextIdx] at hval
                  have : 3 % k = 0 := hval.symm
                  have h3lt : 3 < k := by omega
                  rw [Nat.mod_eq_of_lt h3lt] at this
                  omega
              simp only [Nat.reduceAdd, show (2 - 1 : ℕ) = 1 by rfl]
              omega
            · have hm2' : 2 ≤ m := by omega
              have hih : (d 0 m).factorization p < (d 0 (m - 1)).factorization p :=
                ihm hm2' (by omega)
              have hside : t ≤ (d m (m + 1)).factorization p := hd_side m hm_lt
              have hdiag_m : (d (m - 1) (m + 1)).factorization p < t := by
                apply hd_diag (m - 1) (m + 1) (by omega) hm_lt (by omega)
                · simp [Fin.ext_iff, nextIdx, Nat.mod_eq_of_lt (by omega : m - 1 + 1 < k)]; omega
                · intro h
                  have hval := congrArg Fin.val h
                  simp [nextIdx] at hval
                  by_cases hmk : m + 2 < k
                  · rw [Nat.mod_eq_of_lt hmk] at hval; omega
                  · have : m + 2 = k := by omega
                    rw [this, Nat.mod_self] at hval; omega
              have hpt := ptolemy_sqDist hk4 hc hcyc m hm2' hm_lt
              set X := d 0 (m + 1) * d (m - 1) m
              set Y := d 0 (m - 1) * d m (m + 1)
              set Z := d 0 m * d (m - 1) (m + 1)
              have hX_def : X = (sqDist (A ⟨0, by omega⟩) (A ⟨m + 1, hm_lt⟩)).natAbs *
                                (sqDist (A ⟨m - 1, by omega⟩) (A ⟨m, by omega⟩)).natAbs := by
                simp only [X, d, show 0 < k by omega, hm_lt, show m - 1 < k by omega,
                  show m < k by omega, ↓reduceDIte]
              have hY_def : Y = (sqDist (A ⟨0, by omega⟩) (A ⟨m - 1, by omega⟩)).natAbs *
                                (sqDist (A ⟨m, by omega⟩) (A ⟨m + 1, hm_lt⟩)).natAbs := by
                simp only [Y, d, show 0 < k by omega, show m - 1 < k by omega,
                  show m < k by omega, hm_lt, ↓reduceDIte]
              have hZ_def : Z = (sqDist (A ⟨0, by omega⟩) (A ⟨m, by omega⟩)).natAbs *
                                (sqDist (A ⟨m - 1, by omega⟩) (A ⟨m + 1, hm_lt⟩)).natAbs := by
                simp only [Z, d, show 0 < k by omega, show m < k by omega,
                  show m - 1 < k by omega, hm_lt, ↓reduceDIte]
              rw [← hX_def, ← hY_def, ← hZ_def] at hpt
              have hXpos : 0 < X := Nat.mul_pos (hd_pos 0 (m + 1) (by omega) hm_lt (by omega))
                (hd_pos (m - 1) m (by omega) (by omega) (by omega))
              have hYpos : 0 < Y := Nat.mul_pos (hd_pos 0 (m - 1) (by omega) (by omega) (by omega))
                (hd_pos m (m + 1) (by omega) hm_lt (by omega))
              have hZpos : 0 < Z := Nat.mul_pos (hd_pos 0 m (by omega) (by omega) (by omega))
                (hd_pos (m - 1) (m + 1) (by omega) hm_lt (by omega))
              have hYZ : Z.factorization p < Y.factorization p := by
                dsimp [Y, Z]
                rw [Nat.factorization_mul (hd_pos 0 (m - 1) (by omega) (by omega) (by omega)).ne'
                      (hd_pos m (m + 1) (by omega) hm_lt (by omega)).ne',
                    Nat.factorization_mul (hd_pos 0 m (by omega) (by omega) (by omega)).ne'
                      (hd_pos (m - 1) (m + 1) (by omega) hm_lt (by omega)).ne',
                    Finsupp.add_apply, Finsupp.add_apply]
                omega
              have hXZ := valuation_step hp hXpos hYpos hZpos hpt hYZ
              dsimp [X, Z] at hXZ
              rw [Nat.factorization_mul (hd_pos 0 (m + 1) (by omega) hm_lt (by omega)).ne'
                    (hd_pos (m - 1) m (by omega) (by omega) (by omega)).ne',
                  Nat.factorization_mul (hd_pos 0 m (by omega) (by omega) (by omega)).ne'
                    (hd_pos (m - 1) (m + 1) (by omega) hm_lt (by omega)).ne',
                  Finsupp.add_apply, Finsupp.add_apply] at hXZ
              have hside' : t ≤ (d (m - 1) m).factorization p := by
                simpa [show m - 1 + 1 = m by omega] using hd_side (m - 1) (by omega)
              simp only [Nat.add_sub_cancel]
              omega
        -- Decreasing chain gives (d 0 (k - 1)).factorization p < t
        have hlt_t : ∀ m : ℕ, 2 ≤ m → m < k → (d 0 m).factorization p < t := by
          intro m hm2 hm_lt
          induction m with
          | zero => omega
          | succ m ihm =>
            by_cases hm_eq : m = 1
            · subst hm_eq
              apply hd_diag 0 2 (by omega) (by omega) (by omega)
              · simp [Fin.ext_iff, nextIdx, Nat.mod_eq_of_lt (by omega : 1 < k)]
              · intro h
                have hval := congrArg Fin.val h
                simp [nextIdx] at hval
                rw [Nat.mod_eq_of_lt (by omega : 3 < k)] at hval
                omega
            · have h1 := hchain (m + 1) hm2 hm_lt
              simp only [Nat.add_sub_cancel] at h1
              have h2 := ihm (by omega) (by omega)
              omega
        have hcontra := hlt_t (k - 1) (by omega) (by omega)
        omega

public theorem imo_2016_p3 : statement := by
  intro k hk n hn hodd A hc hcyc hdvd
  by_cases hsh : shoelace A = 0
  · rw [hsh]; exact dvd_zero _
  -- Reduce to strictConvexPos
  have hpos : ∀ (A' : Fin k → Point), strictConvexPos A' → cyclic A' →
      (∀ i : Fin k, (n : ℤ) ∣ sqDist (A' i) (A' (nextIdx i))) →
      shoelace A' ≠ 0 → (n : ℤ) ∣ shoelace A' := by
    intro A' hc' hcyc' hdvd' hsh'
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rw [← Nat.factorization_le_iff_dvd hn.ne' (Int.natAbs_ne_zero.mpr hsh')]
    intro p
    by_cases hp0 : n.factorization p = 0
    · rw [hp0]; exact Nat.zero_le _
    · have hp_mem : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hp0
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
      have hp2 : p ≠ 2 := by
        intro h2; subst h2
        rw [Nat.odd_iff] at hodd
        rcases hp_dvd with ⟨m, hm⟩
        omega
      have ht : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hp0
      have hpow_dvd : ((p ^ n.factorization p : ℕ) : ℤ) ∣ (n : ℤ) := by
        exact_mod_cast Nat.ordProj_dvd n p
      have hdvd_pow : ((p ^ n.factorization p : ℕ) : ℤ) ∣ shoelace A' :=
        main_prime_pow k hk p (n.factorization p) hp hp2 ht A' hc' hcyc'
          (fun i => dvd_trans hpow_dvd (hdvd' i))
      have hdvd_nat : p ^ n.factorization p ∣ (shoelace A').natAbs := by
        rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast] at hdvd_pow
      exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hsh')).mp hdvd_nat
  rcases hc with hc_pos | hc_neg
  · exact hpos A hc_pos hcyc hdvd hsh
  · let A' : Fin k → Point := fun i => reflectY (A i)
    have hc' : strictConvexPos A' := by
      intro i j hji hjni
      dsimp [A']
      rw [cross_reflectY]
      have := hc_neg i j hji hjni
      linarith
    have hcyc' : cyclic A' := cyclic_reflectY A hcyc
    have hdvd' : ∀ i : Fin k, (n : ℤ) ∣ sqDist (A' i) (A' (nextIdx i)) := by
      intro i; dsimp [A']; rw [sqDist_reflectY]; exact hdvd i
    have hsh' : shoelace A' ≠ 0 := by
      dsimp [A']; rw [shoelace_reflectY]; omega
    have res := hpos A' hc' hcyc' hdvd' hsh'
    dsimp [A'] at res
    rw [shoelace_reflectY, dvd_neg] at res
    exact res

end Imo2016P3
