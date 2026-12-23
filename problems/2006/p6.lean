/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2006/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2006P6` -> `Imo2006P6`; `public theorem main`
-> `public theorem imo_2006_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

namespace Imo2006P6

open scoped BigOperators

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The `i`-th vertex of an `n`-gon represented by a function
`V : Fin (n+1) → Plane` with `V (last n) = V 0`. -/
@[expose] public def vertex (n : ℕ) (V : Fin (n + 1) → Plane)
    (i : Fin n) : Plane :=
  V (Fin.castLE (Nat.le_succ n) i)

/-- The vertex following `i` in the cyclic order. For `i = n-1` this is
`V (last n)`, which equals `V 0` for a polygon. -/
@[expose] public def nextVertex (n : ℕ) (V : Fin (n + 1) → Plane)
    (i : Fin n) : Plane :=
  V (Fin.succ i)

/-- A strictly convex polygon with `n ≥ 3` vertices in counterclockwise order:
the last listed vertex repeats the first, and every vertex lies strictly to the
left of every directed side not containing it. -/
@[expose] public def isConvexPolygon (n : ℕ) (V : Fin (n + 1) → Plane) : Prop :=
  3 ≤ n ∧
    V (Fin.last n) = V 0 ∧
    (∀ i j : Fin n,
      vertex n V j ≠ vertex n V i →
      vertex n V j ≠ nextVertex n V i →
      cross (nextVertex n V i - vertex n V i)
        (vertex n V j - vertex n V i) > 0)

/-- The area of the polygon, via the shoelace formula. -/
@[expose] public noncomputable def polygonArea (n : ℕ)
    (V : Fin (n + 1) → Plane) : ℝ :=
  (1 / 2) * |∑ i : Fin n, cross (vertex n V i) (nextVertex n V i)|

/-- A point lies in the polygon when it is a convex combination of the
vertices, i.e. it lies in the convex hull of the vertices. -/
@[expose] public noncomputable def inside (n : ℕ)
    (V : Fin (n + 1) → Plane) (X : Plane) : Prop :=
  ∃ w : Fin n → ℝ,
    (∀ i : Fin n, 0 ≤ w i) ∧
       (∑ i : Fin n, w i = 1) ∧
       X = ∑ i : Fin n, w i • vertex n V i

/-- The area of a triangle with base `A B` and apex `X`. -/
@[expose] public noncomputable def triangleArea (A B X : Plane) : ℝ :=
  (1 / 2) * |cross (B - A) (X - A)|

/-- `a` is the maximum area of a triangle with side `A B` contained in the
polygon: some contained triangle with base `AB` has area `a`, and no contained
triangle with base `AB` has larger area. -/
@[expose] public noncomputable def assigned (n : ℕ)
    (V : Fin (n + 1) → Plane) (i : Fin n) (a : ℝ) : Prop :=
  (∃ X : Plane,
      inside n V X ∧
        a = triangleArea (vertex n V i) (nextVertex n V i) X) ∧
    (∀ X : Plane,
      inside n V X →
        triangleArea (vertex n V i) (nextVertex n V i) X ≤ a)

/-- Complete statement of IMO 2006 Problem 6. For every strictly convex
`n`-gon `V` and every assignment `A i` of the maximum triangle area with base
on side `i` and apex in the polygon, the sum of the assigned areas is at least
twice the area of the polygon. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (n : ℕ) (V : Fin (n + 1) → Plane) (A : Fin n → ℝ),
    isConvexPolygon n V →
    (∀ i : Fin n, assigned n V i (A i)) →
      2 * polygonArea n V ≤ ∑ i : Fin n, A i

/-! ### Basic cross-product and area helpers -/

private lemma cross_antisymm (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private lemma cross_add_left (u v w : Plane) :
    cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

private lemma cross_add_right (u v w : Plane) :
    cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

private lemma cross_sub_left (u v w : Plane) :
    cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) :
    cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_neg_left (u v : Plane) : cross (-u) v = -cross u v := by
  simp [cross]; ring

private lemma cross_neg_right (u v : Plane) : cross u (-v) = -cross u v := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) :
    cross (c • u) v = c * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) :
    cross u (c • v) = c * cross u v := by
  simp [cross]; ring

private lemma cross_triangle (A B C : Plane) :
    cross (B - A) (C - A) = cross A B + cross B C + cross C A := by
  simp [cross]; ring

private lemma cross_sub_both (P A B : Plane) :
    cross (A - P) (B - P) = cross A B - cross P (B - A) := by
  simp [cross]; ring

private lemma cross_collinear_eq {Q₁ Q₂ P : Plane}
    (h : cross (Q₁ - Q₂) (P - Q₂) = 0) :
    cross (Q₁ - Q₂) P = cross Q₁ Q₂ := by
  have h1 : cross (Q₁ - Q₂) (P - Q₂) = cross (Q₁ - Q₂) P - cross Q₁ Q₂ := by
    simp [cross]; ring
  linarith

private lemma triangleArea_nonneg (A B X : Plane) : 0 ≤ triangleArea A B X := by
  unfold triangleArea
  positivity

private lemma triangleArea_eq_of_cross_nonneg {A B X : Plane}
    (h : 0 ≤ cross (B - A) (X - A)) :
    2 * triangleArea A B X = cross (B - A) (X - A) := by
  unfold triangleArea
  rw [abs_of_nonneg h]
  ring

private lemma vertex_inside (n : ℕ) (V : Fin (n + 1) → Plane) (j : Fin n) :
    inside n V (vertex n V j) := by
  refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> norm_num
  · simp
  · simp

private lemma triangleArea_le_of_assigned {n : ℕ} {V : Fin (n + 1) → Plane}
    {i : Fin n} {a : ℝ} (ha : assigned n V i a) (j : Fin n) :
    triangleArea (vertex n V i) (nextVertex n V i) (vertex n V j) ≤ a :=
  ha.2 (vertex n V j) (vertex_inside n V j)

private lemma assigned_nonneg {n : ℕ} {V : Fin (n + 1) → Plane}
    {i : Fin n} {a : ℝ} (ha : assigned n V i a) : 0 ≤ a := by
  rcases ha.1 with ⟨X, _, rfl⟩
  exact triangleArea_nonneg _ _ _

private lemma nextVertex_eq_vertex_add_one {n : ℕ} {V : Fin (n + 1) → Plane}
    (hlast : V (Fin.last n) = V 0) (i : Fin n) [NeZero n] :
    nextVertex n V i = vertex n V (i + 1) := by
  unfold nextVertex vertex
  by_cases h : i.val + 1 < n
  · have h1 : (i + 1).val = i.val + 1 := by
      rw [Fin.val_add]
      simp [Nat.mod_eq_of_lt h]
    congr 1
    ext
    simp [h1]
  · have hn : i.val + 1 = n := by omega
    have h1 : (i + 1).val = 0 := by
      rw [Fin.val_add]
      simp [hn]
    have hsucc : Fin.succ i = Fin.last n := by
      ext; simp [hn]
    have hcast : Fin.castLE (Nat.le_succ n) (i + 1) = 0 := by
      ext; simp [h1]
    rw [hsucc, hcast, hlast]

/-! ### Line intersections and the `2N`-gon main-diagonal lemma -/

private lemma eq_zero_of_cross_eq_zero {u₁ u₂ v : Plane}
    (h12 : cross u₁ u₂ ≠ 0) (h1 : cross u₁ v = 0) (h2 : cross u₂ v = 0) :
    v = 0 := by
  ext k
  fin_cases k
  · have hx : cross u₁ u₂ * v 0 = 0 := by
      have : cross u₁ u₂ * v 0 = u₂ 0 * cross u₁ v - u₁ 0 * cross u₂ v := by
        simp [cross]; ring
      rw [this, h1, h2]; ring
    exact (mul_eq_zero.mp hx).resolve_left h12
  · have hy : cross u₁ u₂ * v 1 = 0 := by
      have : cross u₁ u₂ * v 1 = u₂ 1 * cross u₁ v - u₁ 1 * cross u₂ v := by
        simp [cross]; ring
      rw [this, h1, h2]; ring
    exact (mul_eq_zero.mp hy).resolve_left h12

private lemma exists_smul_of_cross_eq_zero {u v : Plane} (hu : u ≠ 0)
    (h : cross u v = 0) : ∃ α : ℝ, v = α • u := by
  by_cases h0 : u 0 ≠ 0
  · refine ⟨v 0 / u 0, ?_⟩
    ext k; fin_cases k
    · simp [div_mul_cancel₀ _ h0]
    · simp [cross] at h
      simp only [PiLp.smul_apply, smul_eq_mul]
      change v 1 = v 0 / u 0 * u 1
      field_simp [h0]
      linarith
  · have h1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext k; fin_cases k <;> simp_all
    refine ⟨v 1 / u 1, ?_⟩
    ext k; fin_cases k
    · simp [cross] at h
      simp only [PiLp.smul_apply, smul_eq_mul]
      change v 0 = v 1 / u 1 * u 0
      field_simp [h1]
      linarith
    · simp [div_mul_cancel₀ _ h1]

private noncomputable def lineIntersect (l₁ l₂ : Plane × Plane) : Plane :=
  l₁.1 + (cross l₂.2 (l₁.1 - l₂.1) / cross l₁.2 l₂.2) • l₁.2

private lemma lineIntersect_on_left (l₁ l₂ : Plane × Plane) :
    cross l₁.2 (lineIntersect l₁ l₂ - l₁.1) = 0 := by
  unfold lineIntersect
  rw [add_sub_cancel_left, cross_smul_right, cross_self, mul_zero]

private lemma lineIntersect_on_right {l₁ l₂ : Plane × Plane}
    (h : cross l₁.2 l₂.2 ≠ 0) :
    cross l₂.2 (lineIntersect l₁ l₂ - l₂.1) = 0 := by
  unfold lineIntersect
  have hsub : l₁.1 + (cross l₂.2 (l₁.1 - l₂.1) / cross l₁.2 l₂.2) • l₁.2 - l₂.1 =
      (l₁.1 - l₂.1) + (cross l₂.2 (l₁.1 - l₂.1) / cross l₁.2 l₂.2) • l₁.2 := by
    abel
  rw [hsub, cross_add_right, cross_smul_right, cross_antisymm l₂.2 l₁.2]
  field_simp [h]
  ring

private lemma eq_lineIntersect {l₁ l₂ : Plane × Plane} {Q : Plane}
    (h : cross l₁.2 l₂.2 ≠ 0)
    (h1 : cross l₁.2 (Q - l₁.1) = 0)
    (h2 : cross l₂.2 (Q - l₂.1) = 0) :
    Q = lineIntersect l₁ l₂ := by
  have d1 : cross l₁.2 (Q - lineIntersect l₁ l₂) = 0 := by
    have : Q - lineIntersect l₁ l₂ = (Q - l₁.1) - (lineIntersect l₁ l₂ - l₁.1) := by abel
    rw [this, cross_sub_right, h1, lineIntersect_on_left, sub_zero]
  have d2 : cross l₂.2 (Q - lineIntersect l₁ l₂) = 0 := by
    have : Q - lineIntersect l₁ l₂ = (Q - l₂.1) - (lineIntersect l₁ l₂ - l₂.1) := by abel
    rw [this, cross_sub_right, h2, lineIntersect_on_right h, sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero h d1 d2)

private lemma lineIntersect_symm {l₁ l₂ : Plane × Plane}
    (h : cross l₁.2 l₂.2 ≠ 0) :
    lineIntersect l₁ l₂ = lineIntersect l₂ l₁ := by
  symm
  apply eq_lineIntersect h
  · rw [cross_antisymm] at h
    exact lineIntersect_on_right (neg_ne_zero.mp h)
  · exact lineIntersect_on_left l₂ l₁

private lemma three_lines_cross_nonpos {l₁ l₂ l₃ : Plane × Plane}
    (h12 : 0 < cross l₁.2 l₂.2)
    (h23 : 0 < cross l₂.2 l₃.2)
    (h13 : 0 < cross l₁.2 l₃.2) :
    cross (lineIntersect l₁ l₂ - lineIntersect l₁ l₃)
          (lineIntersect l₂ l₃ - lineIntersect l₁ l₃) ≤ 0 := by
  set Q₁ := lineIntersect l₁ l₂
  set Q₂ := lineIntersect l₂ l₃
  set Q' := lineIntersect l₁ l₃
  have hQ1_1 : cross l₁.2 (Q₁ - l₁.1) = 0 := lineIntersect_on_left l₁ l₂
  have hQ'_1 : cross l₁.2 (Q' - l₁.1) = 0 := lineIntersect_on_left l₁ l₃
  have hv : cross l₁.2 (Q₁ - Q') = 0 := by
    have : Q₁ - Q' = (Q₁ - l₁.1) - (Q' - l₁.1) := by abel
    rw [this, cross_sub_right, hQ1_1, hQ'_1, sub_zero]
  have hQ2_3 : cross l₃.2 (Q₂ - l₃.1) = 0 := lineIntersect_on_right h23.ne'
  have hQ'_3 : cross l₃.2 (Q' - l₃.1) = 0 := lineIntersect_on_right h13.ne'
  have hw : cross l₃.2 (Q₂ - Q') = 0 := by
    have : Q₂ - Q' = (Q₂ - l₃.1) - (Q' - l₃.1) := by abel
    rw [this, cross_sub_right, hQ2_3, hQ'_3, sub_zero]
  have hQ1_2 : cross l₂.2 (Q₁ - l₂.1) = 0 := lineIntersect_on_right h12.ne'
  have hQ2_2 : cross l₂.2 (Q₂ - l₂.1) = 0 := lineIntersect_on_left l₂ l₃
  have hvw : cross l₂.2 ((Q₂ - Q') - (Q₁ - Q')) = 0 := by
    have : (Q₂ - Q') - (Q₁ - Q') = (Q₂ - l₂.1) - (Q₁ - l₂.1) := by abel
    rw [this, cross_sub_right, hQ2_2, hQ1_2, sub_zero]
  have hu1 : l₁.2 ≠ 0 := by
    intro h0; rw [h0, cross] at h12
    simp only [PiLp.zero_apply, zero_mul, sub_self] at h12; exact lt_irrefl 0 h12
  have hu3 : l₃.2 ≠ 0 := by
    intro h0; rw [h0, cross] at h23
    simp only [PiLp.zero_apply, mul_zero, sub_self] at h23; exact lt_irrefl 0 h23
  rcases exists_smul_of_cross_eq_zero hu1 hv with ⟨α, hα⟩
  rcases exists_smul_of_cross_eq_zero hu3 hw with ⟨β, hβ⟩
  rw [hα, hβ] at hvw ⊢
  rw [cross_sub_right, cross_smul_right, cross_smul_right] at hvw
  have hβ' : β * cross l₂.2 l₃.2 = -α * cross l₁.2 l₂.2 := by
    rw [cross_antisymm l₂.2 l₁.2] at hvw
    linarith
  rw [cross_smul_left, cross_smul_right]
  have hmul : (α * (β * cross l₁.2 l₃.2)) * cross l₂.2 l₃.2 =
      -(α ^ 2 * cross l₁.2 l₂.2 * cross l₁.2 l₃.2) := by
    calc (α * (β * cross l₁.2 l₃.2)) * cross l₂.2 l₃.2
        = α * (β * cross l₂.2 l₃.2) * cross l₁.2 l₃.2 := by ring
      _ = α * (-α * cross l₁.2 l₂.2) * cross l₁.2 l₃.2 := by rw [hβ']
      _ = -(α ^ 2 * cross l₁.2 l₂.2 * cross l₁.2 l₃.2) := by ring
  have hnonpos : (α * (β * cross l₁.2 l₃.2)) * cross l₂.2 l₃.2 ≤ 0 := by
    rw [hmul]
    have : 0 ≤ α ^ 2 * cross l₁.2 l₂.2 * cross l₁.2 l₃.2 := by positivity
    linarith
  nlinarith

private def lastElem {α : Type*} (a : α) : List α → α
  | [] => a
  | b :: bs => lastElem b bs

private lemma lastElem_mem {α : Type*} : ∀ (a : α) (l : List α), lastElem a l ∈ a :: l
  | a, [] => by simp [lastElem]
  | a, b :: bs => by
      have h := lastElem_mem b bs
      exact List.mem_cons_of_mem a h

private noncomputable def chainCrossSum (first : Plane × Plane) : List (Plane × Plane) → ℝ
  | [] => 0
  | [_] => 0
  | [x, y] => cross (lineIntersect x y) (lineIntersect y first)
  | x :: y :: z :: rest =>
      cross (lineIntersect x y) (lineIntersect y z) + chainCrossSum first (y :: z :: rest)

private noncomputable def cyclicCrossSum : List (Plane × Plane) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest =>
      cross (lineIntersect (lastElem b rest) a) (lineIntersect a b) +
        chainCrossSum a (a :: b :: rest)

private lemma list_lines_cyclicCrossSum_nonpos :
    ∀ (L : List (Plane × Plane)),
      2 ≤ L.length →
      L.Pairwise (fun l₁ l₂ => 0 < cross l₁.2 l₂.2) →
      cyclicCrossSum L ≤ 0
  | [], hlen, _ => by simp at hlen
  | [_], hlen, _ => by simp at hlen
  | [a, b], _, hpair => by
      have hab : cross a.2 b.2 ≠ 0 := by
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hpair
        exact hpair.1.ne'
      unfold cyclicCrossSum chainCrossSum lastElem
      dsimp only
      rw [lineIntersect_symm hab, cross_self]
      norm_num
  | a :: b :: c :: rest, _, hpair => by
      have hpair' : (a :: c :: rest).Pairwise (fun l₁ l₂ => 0 < cross l₁.2 l₂.2) := by
        simp only [List.pairwise_cons, List.mem_cons] at hpair ⊢
        refine ⟨fun x hx => hpair.1 x (Or.inr hx), hpair.2.2⟩
      have hih : cyclicCrossSum (a :: c :: rest) ≤ 0 :=
        list_lines_cyclicCrossSum_nonpos (a :: c :: rest) (by simp) hpair'
      have hab : 0 < cross a.2 b.2 := by
        simp only [List.pairwise_cons, List.mem_cons] at hpair
        exact hpair.1 b (Or.inl rfl)
      have hbc : 0 < cross b.2 c.2 := by
        simp only [List.pairwise_cons, List.mem_cons] at hpair
        exact hpair.2.1 c (Or.inl rfl)
      have hac : 0 < cross a.2 c.2 := by
        simp only [List.pairwise_cons, List.mem_cons] at hpair
        exact hpair.1 c (Or.inr (Or.inl rfl))
      have htri := three_lines_cross_nonpos hab hbc hac
      rw [cross_triangle] at htri
      set Q_a := lineIntersect a b
      set Q_b := lineIntersect b c
      set Q' := lineIntersect a c
      cases rest with
      | nil =>
        have hca : Q' = lineIntersect c a := lineIntersect_symm hac.ne'
        unfold cyclicCrossSum
        simp only [lastElem, chainCrossSum]
        rw [← hca]
        linarith
      | cons d r =>
        set L_last := lastElem d r
        set Q_last := lineIntersect L_last a
        set Q_c := lineIntersect c d
        have h_last_mem : L_last ∈ d :: r := lastElem_mem d r
        have ha_last : cross a.2 L_last.2 ≠ 0 := by
          simp only [List.pairwise_cons, List.mem_cons] at hpair
          rcases List.mem_cons.mp h_last_mem with h_eq | h_r
          · rw [h_eq]; exact (hpair.1 _ (Or.inr (Or.inr (Or.inl rfl)))).ne'
          · exact (hpair.1 _ (Or.inr (Or.inr (Or.inr h_r)))).ne'
        have h_on_a : cross (Q_a - Q') (Q_last - Q') = 0 := by
          have h1 : cross a.2 (Q_a - a.1) = 0 := lineIntersect_on_left a b
          have h2 : cross a.2 (Q' - a.1) = 0 := lineIntersect_on_left a c
          have h3 : cross a.2 (Q_last - a.1) = 0 := by
            rw [cross_antisymm] at ha_last
            exact lineIntersect_on_right (neg_ne_zero.mp ha_last)
          have hu : a.2 ≠ 0 := by
            intro h0; rw [h0, cross] at hab
            simp only [PiLp.zero_apply, zero_mul, sub_self] at hab; exact lt_irrefl 0 hab
          have hv1 : cross a.2 (Q_a - Q') = 0 := by
            have : Q_a - Q' = (Q_a - a.1) - (Q' - a.1) := by abel
            rw [this, cross_sub_right, h1, h2, sub_zero]
          have hv2 : cross a.2 (Q_last - Q') = 0 := by
            have : Q_last - Q' = (Q_last - a.1) - (Q' - a.1) := by abel
            rw [this, cross_sub_right, h3, h2, sub_zero]
          rcases exists_smul_of_cross_eq_zero hu hv1 with ⟨α, hα⟩
          rcases exists_smul_of_cross_eq_zero hu hv2 with ⟨β, hβ⟩
          rw [hα, hβ, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
        have hc_on : cross (Q_b - Q') (Q_c - Q') = 0 := by
          have h1 : cross c.2 (Q_b - c.1) = 0 := lineIntersect_on_right hbc.ne'
          have h2 : cross c.2 (Q' - c.1) = 0 := lineIntersect_on_right hac.ne'
          have h3 : cross c.2 (Q_c - c.1) = 0 := lineIntersect_on_left c d
          have hu : c.2 ≠ 0 := by
            intro h0; rw [h0, cross] at hbc
            simp only [PiLp.zero_apply, mul_zero, sub_self] at hbc; exact lt_irrefl 0 hbc
          have hv1 : cross c.2 (Q_b - Q') = 0 := by
            have : Q_b - Q' = (Q_b - c.1) - (Q' - c.1) := by abel
            rw [this, cross_sub_right, h1, h2, sub_zero]
          have hv2 : cross c.2 (Q_c - Q') = 0 := by
            have : Q_c - Q' = (Q_c - c.1) - (Q' - c.1) := by abel
            rw [this, cross_sub_right, h3, h2, sub_zero]
          rcases exists_smul_of_cross_eq_zero hu hv1 with ⟨α, hα⟩
          rcases exists_smul_of_cross_eq_zero hu hv2 with ⟨β, hβ⟩
          rw [hα, hβ, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
        rw [cross_triangle] at h_on_a hc_on
        rw [cross_antisymm Q_a Q_last] at h_on_a
        rw [cross_antisymm Q_c Q', cross_antisymm Q' Q_b] at hc_on
        unfold cyclicCrossSum lastElem at hih ⊢
        change cross Q_last Q_a + chainCrossSum a (a :: b :: c :: d :: r) ≤ 0
        change cross Q_last Q' + chainCrossSum a (a :: c :: d :: r) ≤ 0 at hih
        have hch1 : chainCrossSum a (a :: b :: c :: d :: r) =
            cross Q_a Q_b + cross Q_b Q_c + chainCrossSum a (c :: d :: r) := by
          simp only [chainCrossSum]
          ring
        have hch2 : chainCrossSum a (a :: c :: d :: r) =
            cross Q' Q_c + chainCrossSum a (c :: d :: r) := rfl
        rw [hch1]
        rw [hch2] at hih
        linarith

private lemma lastElem_ofFn {α : Type*} :
    ∀ (m : ℕ) (f : Fin (m + 1) → α),
      lastElem (f 0) (List.ofFn (fun j : Fin m => f j.succ)) = f (Fin.last m)
  | 0, f => by simp [lastElem]
  | m + 1, f => by
      simp only [List.ofFn_succ, lastElem]
      exact lastElem_ofFn m (fun j => f j.succ)

private lemma chainCrossSum_ofFn {N : ℕ} [NeZero N] (l : Fin N → Plane × Plane) :
    ∀ (m off : ℕ) (hoff : off + m + 2 = N),
      chainCrossSum (l 0) (List.ofFn (fun j : Fin (m + 2) =>
        l ⟨off + j.val, by omega⟩)) =
      ∑ j : Fin (m + 1),
        cross (lineIntersect (l ⟨off + j.val, by omega⟩)
                             (l ⟨off + j.val + 1, by omega⟩))
              (lineIntersect (l ⟨off + j.val + 1, by omega⟩)
                             (l ⟨(off + j.val + 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩))
  | 0, off, hoff => by
      rw [Fin.sum_univ_one]
      simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero,
        Fin.val_succ, add_zero]
      dsimp only [chainCrossSum]
      have h0 : (⟨(off + 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = 0 := by
        ext; simp [show off + 2 = N by omega]
      rw [h0]
  | m + 1, off, hoff => by
      rw [Fin.sum_univ_succ]
      have hih := chainCrossSum_ofFn l m (off + 1) (by omega)
      have htail : List.ofFn (fun j : Fin m => l ⟨off + (j.val + 3), by omega⟩) =
          List.ofFn (fun j : Fin m => l ⟨off + 3 + j.val, by omega⟩) := by
        congr 1; funext j; congr 1; ext; simp; omega
      have htail2 : List.ofFn (fun j : Fin m => l ⟨off + 1 + (j.val + 2), by omega⟩) =
          List.ofFn (fun j : Fin m => l ⟨off + 3 + j.val, by omega⟩) := by
        congr 1; funext j; congr 1; ext; simp; omega
      have hlist : List.ofFn (fun j : Fin (m + 3) => l ⟨off + j.val, by omega⟩) =
          l ⟨off, by omega⟩ :: l ⟨off + 1, by omega⟩ :: l ⟨off + 2, by omega⟩ ::
            List.ofFn (fun j : Fin m => l ⟨off + 3 + j.val, by omega⟩) := by
        simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, add_zero]
        rw [htail]
      have hlist_ih : List.ofFn (fun j : Fin (m + 2) => l ⟨off + 1 + j.val, by omega⟩) =
          l ⟨off + 1, by omega⟩ :: l ⟨off + 2, by omega⟩ ::
            List.ofFn (fun j : Fin m => l ⟨off + 3 + j.val, by omega⟩) := by
        simp only [List.ofFn_succ, Fin.val_zero, Fin.val_succ, add_zero]
        rw [htail2]
      rw [hlist, chainCrossSum, ← hlist_ih, hih]
      have hmod0 : (⟨(off + 0 + 2) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) =
          ⟨off + 2, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt (by omega : off + 0 + 2 < N)]
      simp only [Fin.val_zero, add_zero]
      rw [hmod0]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]
      have ha : off + (j.val + 1) = off + 1 + j.val := by omega
      simp_rw [ha]

private lemma fin_lines_cyclicCrossSum_nonpos {m : ℕ} (l : Fin (m + 2) → Plane × Plane)
    (hl : ∀ i j : Fin (m + 2), i.val < j.val → 0 < cross (l i).2 (l j).2) :
    ∑ i : Fin (m + 2),
      cross (lineIntersect (l i) (l (i + 1)))
            (lineIntersect (l (i + 1)) (l (i + 2))) ≤ 0 := by
  have hlen : 2 ≤ (List.ofFn l).length := by simp
  have hpair : (List.ofFn l).Pairwise (fun l₁ l₂ => 0 < cross l₁.2 l₂.2) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hl ⟨i, by simp only [List.length_ofFn] at hi; exact hi⟩
             ⟨j, by simp only [List.length_ofFn] at hj; exact hj⟩ hij
  have hcyc := list_lines_cyclicCrossSum_nonpos (List.ofFn l) hlen hpair
  have h_eq : cyclicCrossSum (List.ofFn l) =
      ∑ i : Fin (m + 2),
        cross (lineIntersect (l i) (l (i + 1)))
              (lineIntersect (l (i + 1)) (l (i + 2))) := by
    have hofFn : List.ofFn l = l 0 :: l 1 :: List.ofFn (fun j : Fin m => l j.succ.succ) := by
      simp only [List.ofFn_succ]
      rfl
    have hlast : lastElem (l 1) (List.ofFn (fun j : Fin m => l j.succ.succ)) =
        l (Fin.last (m + 1)) := by
      simpa using lastElem_ofFn m (fun j : Fin (m + 1) => l j.succ)
    have hchain := chainCrossSum_ofFn l m 0 (by omega)
    have hofFn0 : (List.ofFn fun j : Fin (m + 2) => l ⟨0 + j.val, by omega⟩) = List.ofFn l := by
      congr 1; funext j; congr 1; ext; simp
    rw [hofFn0] at hchain
    rw [hofFn, cyclicCrossSum, hlast, ← hofFn, hchain]
    conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · have h1 : Fin.last (m + 1) + 1 = (0 : Fin (m + 2)) := by
        ext; rw [Fin.val_add]; simp
      have h2 : Fin.last (m + 1) + 2 = (1 : Fin (m + 2)) := by
        rw [show (2 : Fin (m + 2)) = 1 + 1 from rfl, ← add_assoc, h1, zero_add]
      rw [h1, h2]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j.castSucc : Fin (m + 2)) = ⟨0 + j.val, by omega⟩ := by ext; simp
      have h2 : j.castSucc + 1 = ⟨0 + j.val + 1, by omega⟩ := by
        ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 2)]
      have h3 : j.castSucc + 2 = ⟨(0 + j.val + 2) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
        ext; rw [Fin.val_add]
        simp [Nat.add_mod]
      rw [← h2, ← h3, ← h1]
  linarith

/-! ### Main diagonal lemma for 2N-gons -/

private lemma lineIntersect_neg_left (p d : Plane) (l₂ : Plane × Plane) :
    lineIntersect (p, -d) l₂ = lineIntersect (p, d) l₂ := by
  unfold lineIntersect
  rw [cross_neg_left, div_neg, neg_smul, smul_neg, neg_neg]

private lemma lineIntersect_neg_right (l₁ : Plane × Plane) (q d : Plane) :
    lineIntersect l₁ (q, -d) = lineIntersect l₁ (q, d) := by
  unfold lineIntersect
  rw [cross_neg_left, cross_neg_right, neg_div_neg_eq]

private lemma lineIntersect_shift_left (p d : Plane) (l₂ : Plane × Plane)
    (h : cross d l₂.2 ≠ 0) :
    lineIntersect (p + d, -d) l₂ = lineIntersect (p, d) l₂ := by
  rw [lineIntersect_neg_left]
  apply eq_lineIntersect h
  · have h1 := lineIntersect_on_left (p + d, d) l₂
    have : lineIntersect (p + d, d) l₂ - p = (lineIntersect (p + d, d) l₂ - (p + d)) + d := by
      abel
    change cross d (lineIntersect (p + d, d) l₂ - p) = 0
    rw [this, cross_add_right, h1, cross_self, add_zero]
  · exact lineIntersect_on_right h

private lemma lineIntersect_shift_right (l₁ : Plane × Plane) (q d : Plane)
    (h : cross l₁.2 d ≠ 0) :
    lineIntersect l₁ (q + d, -d) = lineIntersect l₁ (q, d) := by
  rw [lineIntersect_neg_right]
  apply eq_lineIntersect h
  · exact lineIntersect_on_left l₁ (q + d, d)
  · have h2 := lineIntersect_on_right (l₁ := l₁) (l₂ := (q + d, d)) h
    have : lineIntersect l₁ (q + d, d) - q = (lineIntersect l₁ (q + d, d) - (q + d)) + d := by
      abel
    change cross d (lineIntersect l₁ (q + d, d) - q) = 0
    rw [this, cross_add_right, h2, cross_self, add_zero]

private lemma segment_split_area_max {A B A' B' P : Plane}
    {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hPA : P = (1 - t) • A + t • A')
    (hPB : P = (1 - s) • B + s • B') :
    triangleArea A B P + triangleArea A' B' P ≤
      max (triangleArea A B A') (triangleArea A' B' A) := by
  have hPA' : P - A = t • (A' - A) := by
    rw [hPA]; ext k; simp; ring
  have hPA'' : A' - P = (1 - t) • (A' - A) := by
    rw [hPA]; ext k; simp; ring
  have hPB' : P - B = s • (B' - B) := by
    rw [hPB]; ext k; simp; ring
  have hPB'' : B' - P = (1 - s) • (B' - B) := by
    rw [hPB]; ext k; simp; ring
  have h_ABA' : triangleArea A B P + triangleArea P B A' = triangleArea A B A' := by
    unfold triangleArea
    have h1 : cross (B - A) (P - A) = t * cross (B - A) (A' - A) := by
      rw [hPA', cross_smul_right]
    have h2 : cross (B - P) (A' - P) = (1 - t) * cross (B - A) (A' - A) := by
      have hBP : B - P = (B - A) - t • (A' - A) := by
        rw [← hPA']; abel
      rw [hBP, hPA'', cross_sub_left, cross_smul_right, cross_smul_left, cross_smul_right,
          cross_self, mul_zero, mul_zero, sub_zero]
    rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    ring
  have h_A'B'A : triangleArea A' B' P + triangleArea P B' A = triangleArea A' B' A := by
    unfold triangleArea
    have h1 : cross (B' - A') (P - A') = (1 - t) * cross (B' - A') (A - A') := by
      have : P - A' = (1 - t) • (A - A') := by
        rw [hPA]; ext k; simp; ring
      rw [this, cross_smul_right]
    have h2 : cross (B' - P) (A - P) = t * cross (B' - A') (A - A') := by
      have hBP : B' - P = (B' - A') - (1 - t) • (A - A') := by
        have : P - A' = (1 - t) • (A - A') := by rw [hPA]; ext k; simp; ring
        rw [← this]; abel
      have hAP : A - P = t • (A - A') := by
        rw [hPA]; ext k; simp; ring
      rw [hBP, hAP, cross_sub_left, cross_smul_right, cross_smul_left, cross_smul_right,
          cross_self, mul_zero, mul_zero, sub_zero]
    rw [h1, h2, abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    ring
  have h_PB : triangleArea P B A' = s * triangleArea B B' A' := by
    unfold triangleArea
    have : B - P = (-s) • (B' - B) := by rw [← neg_sub P B, hPB', neg_smul]
    rw [this, cross_smul_left, abs_mul, abs_neg, abs_of_nonneg hs0]
    have hcr : cross (B' - B) (A' - P) = cross (B' - B) (A' - B) := by
      have : A' - P = (A' - B) - s • (B' - B) := by rw [← hPB']; abel
      rw [this, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [hcr]
    ring
  have h_PB' : triangleArea P B' A' = (1 - s) * triangleArea B B' A' := by
    unfold triangleArea
    rw [hPB'', cross_smul_left, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    have hcr : cross (B' - B) (A' - P) = cross (B' - B) (A' - B) := by
      have : A' - P = (A' - B) - s • (B' - B) := by rw [← hPB']; abel
      rw [this, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [hcr]
    ring
  have h_PB_A : triangleArea P B A = s * triangleArea B B' A := by
    unfold triangleArea
    have : B - P = (-s) • (B' - B) := by rw [← neg_sub P B, hPB', neg_smul]
    rw [this, cross_smul_left, abs_mul, abs_neg, abs_of_nonneg hs0]
    have hcr : cross (B' - B) (A - P) = cross (B' - B) (A - B) := by
      have : A - P = (A - B) - s • (B' - B) := by rw [← hPB']; abel
      rw [this, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [hcr]
    ring
  have h_PB'_A : triangleArea P B' A = (1 - s) * triangleArea B B' A := by
    unfold triangleArea
    rw [hPB'', cross_smul_left, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
    have hcr : cross (B' - B) (A - P) = cross (B' - B) (A - B) := by
      have : A - P = (A - B) - s • (B' - B) := by rw [← hPB']; abel
      rw [this, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [hcr]
    ring
  have h_sym1 : triangleArea P B' A' = triangleArea A' B' P := by
    unfold triangleArea
    have : cross (B' - P) (A' - P) = -cross (B' - A') (P - A') := by
      simp [cross]; ring
    rw [this, abs_neg]
  have h_sym2 : triangleArea P B A = triangleArea A B P := by
    unfold triangleArea
    have : cross (B - P) (A - P) = -cross (B - A) (P - A) := by
      simp [cross]; ring
    rw [this, abs_neg]
  by_cases hs : 1 - s ≤ s
  · have h1 : triangleArea P B' A' ≤ triangleArea P B A' := by
      rw [h_PB, h_PB']
      exact mul_le_mul_of_nonneg_right hs (triangleArea_nonneg _ _ _)
    rw [h_sym1] at h1
    have h2 : triangleArea A B P + triangleArea A' B' P ≤ triangleArea A B A' := by linarith
    exact le_trans h2 (le_max_left _ _)
  · have hs' : s ≤ 1 - s := by linarith
    have h1 : triangleArea P B A ≤ triangleArea P B' A := by
      rw [h_PB_A, h_PB'_A]
      exact mul_le_mul_of_nonneg_right hs' (triangleArea_nonneg _ _ _)
    rw [h_sym2] at h1
    have h2 : triangleArea A B P + triangleArea A' B' P ≤ triangleArea A' B' A := by linarith
    exact le_trans h2 (le_max_right _ _)

private lemma fin2N_add_N (m : ℕ) (i : Fin (2 * (m + 2))) :
    (i + ⟨m + 2, by omega⟩).val =
      if i.val < m + 2 then i.val + (m + 2) else i.val - (m + 2) := by
  rw [Fin.val_add]
  dsimp only
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · have : i.val + (m + 2) = (i.val - (m + 2)) + 2 * (m + 2) := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma fin2N_add_one (m : ℕ) (i : Fin (2 * (m + 2))) :
    (i + 1).val = if i.val + 1 < 2 * (m + 2) then i.val + 1 else 0 := by
  rw [Fin.val_add]
  have h1 : (1 : Fin (2 * (m + 2))).val = 1 := by
    change 1 % (2 * (m + 2)) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = 2 * (m + 2) := by omega
    rw [this, Nat.mod_self]

private lemma fin2N_sub_one (m : ℕ) (i : Fin (2 * (m + 2))) :
    (i - 1).val = if i.val = 0 then 2 * (m + 2) - 1 else i.val - 1 := by
  rw [Fin.val_sub]
  have h1 : (1 : Fin (2 * (m + 2))).val = 1 := by
    change 1 % (2 * (m + 2)) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h
  · simp [h]
  · have : 2 * (m + 2) - 1 + i.val = (i.val - 1) + 2 * (m + 2) := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma finN_add_one (m : ℕ) (i : Fin (m + 2)) :
    (i + 1).val = if i.val + 1 < m + 2 then i.val + 1 else 0 := by
  rw [Fin.val_add]
  have h1 : (1 : Fin (m + 2)).val = 1 := by
    change 1 % (m + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have : i.val + 1 = m + 2 := by omega
    rw [this, Nat.mod_self]

private lemma finN_sub_one (m : ℕ) (i : Fin (m + 2)) :
    (i - 1).val = if i.val = 0 then m + 1 else i.val - 1 := by
  rw [Fin.val_sub]
  have h1 : (1 : Fin (m + 2)).val = 1 := by
    change 1 % (m + 2) = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split_ifs with h
  · simp [h]
  · have : m + 2 - 1 + i.val = (i.val - 1) + (m + 2) := by omega
    rw [this, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

private lemma fin2N_sum_split {α : Type*} [AddCommMonoid α] (m : ℕ)
    (f : Fin (2 * (m + 2)) → α) :
    ∑ i : Fin (2 * (m + 2)), f i =
      (∑ j : Fin (m + 2), f ⟨j.val, by omega⟩) +
      (∑ j : Fin (m + 2), f ⟨j.val + (m + 2), by omega⟩) := by
  let e : Fin (m + 2) ⊕ Fin (m + 2) ≃ Fin (2 * (m + 2)) :=
    { toFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val + (m + 2), by omega⟩)
      invFun := fun i =>
        if h : i.val < m + 2 then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - (m + 2), by omega⟩
      left_inv := fun x => by
        cases x with
        | inl j => simp [j.isLt]
        | inr j => simp [show ¬ j.val + (m + 2) < m + 2 by omega]
      right_inv := fun i => by
        dsimp only
        split_ifs with h
        · rfl
        · ext; simp; omega }
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  rfl

private lemma two_n_gon_P_sum {m : ℕ} (W : Fin (2 * (m + 2)) → Plane)
    (S : ℝ)
    (hS : 2 * S ≤ ∑ i : Fin (2 * (m + 2)), cross (W i) (W (i + 1)))
    (hdir : ∀ i j : Fin (m + 2), i.val < j.val →
      0 < cross (W ⟨i.val + (m + 2), by omega⟩ - W ⟨i.val, by omega⟩)
                (W ⟨j.val + (m + 2), by omega⟩ - W ⟨j.val, by omega⟩))
    (hne : ∀ i : Fin (2 * (m + 2)), W (i + ⟨m + 2, by omega⟩) - W i ≠ 0) :
    let l : Fin (m + 2) → Plane × Plane :=
      fun i => (W ⟨i.val, by omega⟩, W ⟨i.val + (m + 2), by omega⟩ - W ⟨i.val, by omega⟩)
    let P : Fin (m + 2) → Plane := fun i => lineIntersect (l i) (l (i + 1))
    S ≤ ∑ j : Fin (m + 2),
      (triangleArea (W ⟨j.val, by omega⟩) (W (⟨j.val, by omega⟩ + 1)) (P j) +
       triangleArea (W ⟨j.val + (m + 2), by omega⟩) (W (⟨j.val + (m + 2), by omega⟩ + 1)) (P j)) := by
  intro l P
  have hP_on_left : ∀ i : Fin (m + 2), cross (l i).2 (P i - (l i).1) = 0 :=
    fun i => lineIntersect_on_left (l i) (l (i + 1))
  have hP_on_right : ∀ i : Fin (m + 2), cross (l (i + 1)).2 (P i - (l (i + 1)).1) = 0 := by
    intro i
    apply lineIntersect_on_right
    by_cases hi : i.val + 1 < m + 2
    · exact (hdir i (i + 1) (by rw [finN_add_one]; simp [hi])).ne'
    · have hiN : i.val = m + 1 := by omega
      have hi0 : i + 1 = 0 := by
        ext; rw [finN_add_one]; simp [hi]
      rw [hi0]
      have h0 : 0 < cross (l 0).2 (l i).2 := hdir 0 i (by simp [hiN])
      rw [cross_antisymm]; exact neg_ne_zero.mpr h0.ne'
  have hcyc : ∑ i : Fin (m + 2), cross (P i) (P (i + 1)) ≤ 0 := by
    have h := fin_lines_cyclicCrossSum_nonpos l hdir
    refine le_trans ?_ h
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    dsimp [P]
    have h2 : (1 : Fin (m + 2)) + 1 = 2 := by
      ext; rw [Fin.val_add]; simp
    rw [add_assoc, h2]
  let Q : Fin (2 * (m + 2)) → Plane := fun i =>
    if h : i.val < m + 2 then P ⟨i.val, h⟩ else P ⟨i.val - (m + 2), by omega⟩
  have hQ_opp : ∀ i : Fin (m + 2), Q ⟨i.val + (m + 2), by omega⟩ = P i := by
    intro i; dsimp [Q]; split_ifs with h
    · omega
    · congr 1; ext; simp
  have hQ_orig : ∀ i : Fin (m + 2), Q ⟨i.val, by omega⟩ = P i := by
    intro i; dsimp [Q]; split_ifs with h
    · rfl
    · exact absurd i.isLt h
  have hQ_prev : ∀ i : Fin (2 * (m + 2)),
      cross (W (i + ⟨m + 2, by omega⟩) - W i) (Q (i - 1) - W i) = 0 ∧
      cross (W (i + ⟨m + 2, by omega⟩) - W i) (Q i - W i) = 0 := by
    intro i
    by_cases hi : i.val < m + 2
    · have hQi : Q i = P ⟨i.val, hi⟩ := by dsimp [Q]; split_ifs; rfl
      have hi_opp : i + ⟨m + 2, by omega⟩ = ⟨i.val + (m + 2), by omega⟩ := by
        ext; rw [fin2N_add_N]; simp [hi]
      have h_on1' : cross (W (i + ⟨m + 2, by omega⟩) - W i) (Q i - W i) = 0 := by
        rw [hi_opp, hQi]; exact hP_on_left ⟨i.val, hi⟩
      refine ⟨?_, h_on1'⟩
      have hQim1 : Q (i - 1) = P (⟨i.val, hi⟩ - 1) := by
        have hsub := fin2N_sub_one m i
        have hsubN := finN_sub_one m ⟨i.val, hi⟩
        dsimp only at hsubN
        dsimp [Q]
        by_cases hi0 : i.val = 0
        · have h1 : (i - 1).val = 2 * (m + 2) - 1 := by rw [hsub]; simp [hi0]
          have h2 : (⟨i.val, hi⟩ - 1 : Fin (m + 2)).val = m + 1 := by rw [hsubN]; simp [hi0]
          have hge : ¬ (i - 1).val < m + 2 := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
        · have h1 : (i - 1).val = i.val - 1 := by rw [hsub]; simp [hi0]
          have h2 : (⟨i.val, hi⟩ - 1 : Fin (m + 2)).val = i.val - 1 := by rw [hsubN]; simp [hi0]
          have hlt : (i - 1).val < m + 2 := by omega
          simp only [hlt, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      have heq : (⟨i.val, hi⟩ - 1) + 1 = (⟨i.val, hi⟩ : Fin (m + 2)) := sub_add_cancel _ _
      have h_on0 := hP_on_right (⟨i.val, hi⟩ - 1)
      rw [heq] at h_on0
      rw [hQim1, hi_opp]
      exact h_on0
    · have hQi : Q i = P ⟨i.val - (m + 2), by omega⟩ := by
        dsimp [Q]; split_ifs; rfl
      have hi_opp : i + ⟨m + 2, by omega⟩ = ⟨i.val - (m + 2), by omega⟩ := by
        ext; rw [fin2N_add_N]; simp [hi]
      have h_neg : W (i + ⟨m + 2, by omega⟩) - W i = -(l ⟨i.val - (m + 2), by omega⟩).2 := by
        rw [hi_opp]; dsimp [l]
        have : (⟨i.val - (m + 2) + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = i := by
          ext; simp; omega
        rw [this]; abel
      have h_on1' : cross (W (i + ⟨m + 2, by omega⟩) - W i) (Q i - W i) = 0 := by
        have h_on := hP_on_left ⟨i.val - (m + 2), by omega⟩
        have h_shift : Q i - W i = (P ⟨i.val - (m + 2), by omega⟩ - (l ⟨i.val - (m + 2), by omega⟩).1) -
            (l ⟨i.val - (m + 2), by omega⟩).2 := by
          dsimp [l]
          have : (⟨i.val - (m + 2) + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = i := by
            ext; simp; omega
          rw [hQi, this]; abel
        rw [h_neg, h_shift, cross_neg_left, cross_sub_right, h_on, cross_self, sub_zero, neg_zero]
      refine ⟨?_, h_on1'⟩
      have hQim1 : Q (i - 1) = P (⟨i.val - (m + 2), by omega⟩ - 1) := by
        have hsub := fin2N_sub_one m i
        have hsubN := finN_sub_one m ⟨i.val - (m + 2), by omega⟩
        dsimp only at hsubN
        have h1 : (i - 1).val = i.val - 1 := by rw [hsub]; simp [show i.val ≠ 0 by omega]
        dsimp [Q]
        by_cases hiN : i.val = m + 2
        · have h2 : (⟨i.val - (m + 2), by omega⟩ - 1 : Fin (m + 2)).val = m + 1 := by
            rw [hsubN]; simp [show i.val - (m + 2) = 0 by omega]
          have hlt : (i - 1).val < m + 2 := by omega
          simp only [hlt, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
        · have h2 : (⟨i.val - (m + 2), by omega⟩ - 1 : Fin (m + 2)).val = i.val - (m + 2) - 1 := by
            rw [hsubN]; simp [show i.val - (m + 2) ≠ 0 by omega]
          have hge : ¬ (i - 1).val < m + 2 := by omega
          simp only [hge, ↓reduceDIte]
          congr 1; ext; dsimp only; omega
      have heq : (⟨i.val - (m + 2), by omega⟩ - 1) + 1 = (⟨i.val - (m + 2), by omega⟩ : Fin (m + 2)) :=
        sub_add_cancel _ _
      have h_on0 := hP_on_right (⟨i.val - (m + 2), by omega⟩ - 1)
      rw [heq] at h_on0
      have h_shift : Q (i - 1) - W i =
          (P (⟨i.val - (m + 2), by omega⟩ - 1) - (l ⟨i.val - (m + 2), by omega⟩).1) -
            (l ⟨i.val - (m + 2), by omega⟩).2 := by
        dsimp [l]
        have : (⟨i.val - (m + 2) + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = i := by
          ext; simp; omega
        rw [hQim1, this]; abel
      rw [h_neg, h_shift, cross_neg_left, cross_sub_right, h_on0, cross_self, sub_zero, neg_zero]
  have h_col : ∀ i : Fin (2 * (m + 2)),
      cross (W i) (Q (i - 1) - Q i) = -cross (Q (i - 1)) (Q i) := by
    intro i
    rcases hQ_prev i with ⟨h1, h2⟩
    have hsub : cross (W (i + ⟨m + 2, by omega⟩) - W i) (Q (i - 1) - Q i) = 0 := by
      have : Q (i - 1) - Q i = (Q (i - 1) - W i) - (Q i - W i) := by abel
      rw [this, cross_sub_right, h1, h2, sub_zero]
    rcases exists_smul_of_cross_eq_zero (hne i) hsub with ⟨α, hα⟩
    have h_tri : cross (W i - Q i) (Q (i - 1) - Q i) = 0 := by
      rcases exists_smul_of_cross_eq_zero (hne i) h2 with ⟨β, hβ⟩
      have hWi : W i - Q i = (-β) • (W (i + ⟨m + 2, by omega⟩) - W i) := by
        rw [← neg_sub (Q i) (W i), hβ, neg_smul]
      rw [hWi, hα, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
    have h_exp : cross (W i - Q i) (Q (i - 1) - Q i) =
        cross (W i) (Q (i - 1) - Q i) + cross (Q (i - 1)) (Q i) := by
      simp [cross]; ring
    linarith
  have h_expand : ∀ i : Fin (2 * (m + 2)),
      cross (W (i + 1) - W i) (Q i - W i) =
      cross (W i) (W (i + 1)) + (cross (W (i + 1)) (Q i) - cross (W i) (Q i)) := by
    intro i; simp [cross]; ring
  have h_shift : ∑ i : Fin (2 * (m + 2)), cross (W (i + 1)) (Q i) =
      ∑ i : Fin (2 * (m + 2)), cross (W i) (Q (i - 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : Fin (2 * (m + 2)))) _ _ fun i => ?_
    simp
  have hQ_cyc : ∀ j : Fin (m + 2),
      Q (⟨j.val, by omega⟩ - 1) = P (j - 1) ∧
      Q (⟨j.val + (m + 2), by omega⟩ - 1) = P (j - 1) := by
    intro j
    have hsub1 := fin2N_sub_one m ⟨j.val, by omega⟩
    have hsub2 := fin2N_sub_one m ⟨j.val + (m + 2), by omega⟩
    have hsubN := finN_sub_one m j
    constructor
    · dsimp [Q]
      by_cases hj0 : j.val = 0
      · have h1 : (⟨j.val, by omega⟩ - (1 : Fin (2 * (m + 2)))).val = 2 * (m + 2) - 1 := by
          rw [hsub1]; simp [hj0]
        have h2 : (j - 1).val = m + 1 := by rw [hsubN]; simp [hj0]
        have hge : ¬ (⟨j.val, by omega⟩ - (1 : Fin (2 * (m + 2)))).val < m + 2 := by omega
        simp only [hge, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      · have h1 : (⟨j.val, by omega⟩ - (1 : Fin (2 * (m + 2)))).val = j.val - 1 := by
          rw [hsub1]; simp [hj0]
        have h2 : (j - 1).val = j.val - 1 := by rw [hsubN]; simp [hj0]
        have hlt : (⟨j.val, by omega⟩ - (1 : Fin (2 * (m + 2)))).val < m + 2 := by omega
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
    · dsimp [Q]
      have h1 : (⟨j.val + (m + 2), by omega⟩ - (1 : Fin (2 * (m + 2)))).val = j.val + (m + 2) - 1 := by
        rw [hsub2]; simp
      by_cases hj0 : j.val = 0
      · have h2 : (j - 1).val = m + 1 := by rw [hsubN]; simp [hj0]
        have hlt : (⟨j.val + (m + 2), by omega⟩ - (1 : Fin (2 * (m + 2)))).val < m + 2 := by omega
        simp only [hlt, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
      · have h2 : (j - 1).val = j.val - 1 := by rw [hsubN]; simp [hj0]
        have hge : ¬ (⟨j.val + (m + 2), by omega⟩ - (1 : Fin (2 * (m + 2)))).val < m + 2 := by omega
        simp only [hge, ↓reduceDIte]
        congr 1; ext; dsimp only; omega
  have h_half : ∑ i : Fin (2 * (m + 2)), cross (Q (i - 1)) (Q i) =
      2 * ∑ j : Fin (m + 2), cross (P j) (P (j + 1)) := by
    rw [fin2N_sum_split m (fun i => cross (Q (i - 1)) (Q i))]
    have h1 : ∑ j : Fin (m + 2), cross (Q (⟨j.val, by omega⟩ - 1)) (Q ⟨j.val, by omega⟩) =
        ∑ j : Fin (m + 2), cross (P (j - 1)) (P j) :=
      Finset.sum_congr rfl fun j _ => by rw [(hQ_cyc j).1, hQ_orig j]
    have h2 : ∑ j : Fin (m + 2), cross (Q (⟨j.val + (m + 2), by omega⟩ - 1)) (Q ⟨j.val + (m + 2), by omega⟩) =
        ∑ j : Fin (m + 2), cross (P (j - 1)) (P j) :=
      Finset.sum_congr rfl fun j _ => by rw [(hQ_cyc j).2, hQ_opp j]
    have h_shiftP : ∑ j : Fin (m + 2), cross (P (j - 1)) (P j) =
        ∑ j : Fin (m + 2), cross (P j) (P (j + 1)) := by
      refine Fintype.sum_equiv (Equiv.addRight (-1 : Fin (m + 2))) _ _ fun j => ?_
      simp [sub_eq_add_neg]
    rw [h1, h2, h_shiftP, two_mul]
  have hP_sum : 2 * S ≤ ∑ i : Fin (2 * (m + 2)), cross (W (i + 1) - W i) (Q i - W i) := by
    simp_rw [h_expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h_shift, ← Finset.sum_sub_distrib]
    have h_diff : ∀ i : Fin (2 * (m + 2)),
        cross (W i) (Q (i - 1)) - cross (W i) (Q i) = cross (W i) (Q (i - 1) - Q i) :=
      fun i => by rw [cross_sub_right]
    simp_rw [h_diff, h_col, Finset.sum_neg_distrib, h_half]
    linarith
  have h_abs : 2 * S ≤ ∑ i : Fin (2 * (m + 2)), 2 * triangleArea (W i) (W (i + 1)) (Q i) := by
    refine le_trans hP_sum (Finset.sum_le_sum fun i _ => ?_)
    unfold triangleArea
    have : 2 * ((1 / 2 : ℝ) * |cross (W (i + 1) - W i) (Q i - W i)|) =
        |cross (W (i + 1) - W i) (Q i - W i)| := by ring
    rw [this]
    exact le_abs_self _
  rw [← Finset.mul_sum, fin2N_sum_split m (fun i => triangleArea (W i) (W (i + 1)) (Q i))] at h_abs
  have h_split : (∑ j : Fin (m + 2), triangleArea (W ⟨j.val, by omega⟩) (W (⟨j.val, by omega⟩ + 1)) (Q ⟨j.val, by omega⟩)) +
      (∑ j : Fin (m + 2), triangleArea (W ⟨j.val + (m + 2), by omega⟩) (W (⟨j.val + (m + 2), by omega⟩ + 1)) (Q ⟨j.val + (m + 2), by omega⟩)) =
      ∑ j : Fin (m + 2),
        (triangleArea (W ⟨j.val, by omega⟩) (W (⟨j.val, by omega⟩ + 1)) (P j) +
         triangleArea (W ⟨j.val + (m + 2), by omega⟩) (W (⟨j.val + (m + 2), by omega⟩ + 1)) (P j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by rw [hQ_orig j, hQ_opp j]
  rw [h_split] at h_abs
  linarith

private lemma two_n_gon_main_diagonal_lemma {m : ℕ} (W : Fin (2 * (m + 2)) → Plane)
    (S : ℝ)
    (hS : 2 * S ≤ ∑ i : Fin (2 * (m + 2)), cross (W i) (W (i + 1)))
    (hdir : ∀ i j : Fin (m + 2), i.val < j.val →
      0 < cross (W ⟨i.val + (m + 2), by omega⟩ - W ⟨i.val, by omega⟩)
                (W ⟨j.val + (m + 2), by omega⟩ - W ⟨j.val, by omega⟩))
    (hside : ∀ i : Fin (2 * (m + 2)),
      cross (W (i + ⟨m + 2, by omega⟩) - W i) (W (i + 1) - W i) < 0 ∧
      cross (W (i + ⟨m + 2, by omega⟩) - W i) (W (i - 1) - W i) > 0) :
    ∃ i j : Fin (2 * (m + 2)), S / ((m + 2 : ℕ) : ℝ) ≤ triangleArea (W i) (W (i + 1)) (W j) := by
  have hne : ∀ i : Fin (2 * (m + 2)), W (i + ⟨m + 2, by omega⟩) - W i ≠ 0 := by
    intro i h0
    have := (hside i).1
    rw [h0, cross] at this
    simp only [PiLp.zero_apply, zero_mul, sub_self] at this
    exact lt_irrefl 0 this
  let l : Fin (m + 2) → Plane × Plane :=
    fun i => (W ⟨i.val, by omega⟩, W ⟨i.val + (m + 2), by omega⟩ - W ⟨i.val, by omega⟩)
  let P : Fin (m + 2) → Plane := fun i => lineIntersect (l i) (l (i + 1))
  have hP_area_sum := two_n_gon_P_sum W S hS hdir hne
  have h_exists : ∃ j : Fin (m + 2),
      S / ((m + 2 : ℕ) : ℝ) ≤
        triangleArea (W ⟨j.val, by omega⟩) (W (⟨j.val, by omega⟩ + 1)) (P j) +
        triangleArea (W ⟨j.val + (m + 2), by omega⟩) (W (⟨j.val + (m + 2), by omega⟩ + 1)) (P j) := by
    by_contra! h_all
    have h_sum_lt : ∑ j : Fin (m + 2),
        (triangleArea (W ⟨j.val, by omega⟩) (W (⟨j.val, by omega⟩ + 1)) (P j) +
         triangleArea (W ⟨j.val + (m + 2), by omega⟩) (W (⟨j.val + (m + 2), by omega⟩ + 1)) (P j)) <
        ∑ _j : Fin (m + 2), S / ((m + 2 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h_all j
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h_sum_lt
    have hNpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    rw [mul_div_cancel₀ _ hNpos.ne'] at h_sum_lt
    linarith
  rcases h_exists with ⟨j, hj⟩
  let A := W ⟨j.val, by omega⟩
  let B := W (⟨j.val, by omega⟩ + 1)
  let A' := W ⟨j.val + (m + 2), by omega⟩
  let B' := W (⟨j.val + (m + 2), by omega⟩ + 1)
  have hB'_idx : (⟨j.val + (m + 2), by omega⟩ + 1 : Fin (2 * (m + 2))) =
      ⟨j.val, by omega⟩ + 1 + ⟨m + 2, by omega⟩ := by
    ext; rw [fin2N_add_N, fin2N_add_one, fin2N_add_one]; dsimp only
    split_ifs <;> omega
  have h_cross_uv : 0 < cross (A' - A) (B' - B) := by
    dsimp [A, B, A', B']; rw [hB'_idx]
    by_cases hj1 : j.val + 1 < m + 2
    · have hj1' : (j + 1).val = j.val + 1 := by rw [finN_add_one]; simp [hj1]
      have h1 : (⟨j.val, by omega⟩ + 1 : Fin (2 * (m + 2))) = ⟨(j + 1).val, by omega⟩ := by
        ext; dsimp only; rw [fin2N_add_one, hj1']; dsimp only; split_ifs <;> omega
      have h2 : (⟨j.val, by omega⟩ + 1 + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) =
          ⟨(j + 1).val + (m + 2), by omega⟩ := by
        ext; dsimp only; rw [fin2N_add_N, fin2N_add_one, hj1']; dsimp only; split_ifs <;> omega
      rw [h2, h1]
      exact hdir j (j + 1) (by rw [hj1']; omega)
    · have hjN : j.val = m + 1 := by omega
      have h1 : (⟨j.val, by omega⟩ + 1 : Fin (2 * (m + 2))) = ⟨m + 2, by omega⟩ := by
        ext; rw [fin2N_add_one]; dsimp only; split_ifs <;> omega
      have h2 : (⟨j.val, by omega⟩ + 1 + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) = 0 := by
        ext; rw [fin2N_add_N, fin2N_add_one]; dsimp only; split_ifs <;> simp <;> omega
      rw [h2, h1]
      have h0 := hdir 0 j (by simp [hjN])
      have h0_eq : (⟨0 + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = ⟨m + 2, by omega⟩ := by ext; simp
      have h00_eq : (⟨0, by omega⟩ : Fin (2 * (m + 2))) = 0 := rfl
      dsimp only [Fin.val_zero] at h0
      rw [h0_eq, h00_eq] at h0
      have hneg : W 0 - W ⟨m + 2, by omega⟩ = -(W ⟨m + 2, by omega⟩ - W 0) := by abel
      rw [hneg, cross_antisymm, cross_neg_left, neg_neg]
      exact h0
  have h_P_line : P j = lineIntersect (A, A' - A) (B, B' - B) := by
    by_cases hj1 : j.val + 1 < m + 2
    · have hj1' : (j + 1).val = j.val + 1 := by rw [finN_add_one]; simp [hj1]
      have h1 : (⟨(j + 1).val, by omega⟩ : Fin (2 * (m + 2))) = ⟨j.val, by omega⟩ + 1 := by
        ext; dsimp only; rw [fin2N_add_one, hj1']; dsimp only; split_ifs <;> omega
      have h2 : (⟨(j + 1).val + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = ⟨j.val + (m + 2), by omega⟩ + 1 := by
        ext; dsimp only; rw [fin2N_add_one, hj1']; dsimp only; split_ifs <;> omega
      dsimp [P, l, A, B, A', B']; rw [h1, h2]
    · have hjN : j.val = m + 1 := by omega
      have hj0 : j + 1 = 0 := by
        ext; rw [finN_add_one]; simp [hj1]
      have hB_eq : (⟨j.val, by omega⟩ + 1 : Fin (2 * (m + 2))) = ⟨m + 2, by omega⟩ := by
        ext; rw [fin2N_add_one]; dsimp only; split_ifs <;> omega
      have hB'_eq0 : (⟨j.val + (m + 2), by omega⟩ + 1 : Fin (2 * (m + 2))) = 0 := by
        ext; rw [fin2N_add_one]; dsimp only; split_ifs with h; omega; simp
      have h_neg : W 0 - W ⟨m + 2, by omega⟩ = -(W ⟨m + 2, by omega⟩ - W 0) := by abel
      dsimp [P, l, A, B, A', B']
      rw [hj0, hB_eq, hB'_eq0, h_neg]
      have h0j : 0 < cross (W ⟨m + 2, by omega⟩ - W 0) (W ⟨j.val + (m + 2), by omega⟩ - W ⟨j.val, by omega⟩) := by
        have h0 := hdir 0 j (by simp [hjN])
        have h00 : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (2 * (m + 2))) = 0 := rfl
        have h0N : (⟨(0 : Fin (m + 2)).val + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = ⟨m + 2, by omega⟩ := by ext; simp
        rw [h00, h0N] at h0
        exact h0
      have hne0 : cross (W ⟨j.val + (m + 2), by omega⟩ - W ⟨j.val, by omega⟩) (W ⟨m + 2, by omega⟩ - W 0) ≠ 0 := by
        rw [cross_antisymm]; exact neg_ne_zero.mpr h0j.ne'
      have h_rhs := lineIntersect_shift_right
        (W ⟨j.val, by omega⟩, W ⟨j.val + (m + 2), by omega⟩ - W ⟨j.val, by omega⟩)
        (W 0) (W ⟨m + 2, by omega⟩ - W 0) hne0
      rw [add_sub_cancel] at h_rhs
      have h00 : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (2 * (m + 2))) = 0 := rfl
      have h0N : (⟨(0 : Fin (m + 2)).val + (m + 2), by omega⟩ : Fin (2 * (m + 2))) = ⟨m + 2, by omega⟩ := by ext; simp
      rw [h00, h0N]
      exact h_rhs.symm
  let t := cross (B' - B) (A - B) / cross (A' - A) (B' - B)
  have hPA : P j = (1 - t) • A + t • A' := by
    rw [h_P_line]; unfold lineIntersect; dsimp only [t]
    ext k; simp; ring
  have ht_pos : 0 < t := by
    apply div_pos _ h_cross_uv
    have hsideB := (hside (⟨j.val, by omega⟩ + 1)).2
    have h1 : (⟨j.val, by omega⟩ + 1 + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) =
        ⟨j.val + (m + 2), by omega⟩ + 1 := hB'_idx.symm
    have h2 : (⟨j.val, by omega⟩ + 1 - 1 : Fin (2 * (m + 2))) = ⟨j.val, by omega⟩ :=
      add_sub_cancel_right _ _
    rw [h1, h2] at hsideB
    exact hsideB
  have ht_lt1 : t < 1 := by
    rw [div_lt_one h_cross_uv]
    have hsideB' := (hside (⟨j.val + (m + 2), by omega⟩ + 1)).2
    have h1 : (⟨j.val + (m + 2), by omega⟩ + 1 + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) =
        ⟨j.val, by omega⟩ + 1 := by
      ext; rw [fin2N_add_N, fin2N_add_one, fin2N_add_one]; dsimp only; split_ifs <;> omega
    have h2 : (⟨j.val + (m + 2), by omega⟩ + 1 - 1 : Fin (2 * (m + 2))) =
        ⟨j.val + (m + 2), by omega⟩ := add_sub_cancel_right _ _
    rw [h1, h2] at hsideB'
    have hcr : cross (B - B') (A' - B') = cross (A' - A) (B' - B) - cross (B' - B) (A - B) := by
      simp [cross]; ring
    linarith
  let s := cross (A' - A) (B - A) / cross (B' - B) (A' - A)
  have h_cross_vu : cross (B' - B) (A' - A) < 0 := by
    rw [cross_antisymm]; exact neg_lt_zero.mpr h_cross_uv
  have hPB : P j = (1 - s) • B + s • B' := by
    rw [h_P_line, lineIntersect_symm h_cross_uv.ne']
    unfold lineIntersect; dsimp only [s]
    ext k; simp; ring
  have hs_pos : 0 < s := by
    apply div_pos_of_neg_of_neg _ h_cross_vu
    have hsideA := (hside ⟨j.val, by omega⟩).1
    have h_opp : (⟨j.val, by omega⟩ + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) =
        ⟨j.val + (m + 2), by omega⟩ := by
      ext; rw [fin2N_add_N]; simp [j.isLt]
    rw [h_opp] at hsideA
    exact hsideA
  have hs_lt1 : s < 1 := by
    rw [div_lt_one_of_neg h_cross_vu]
    have h_opp : (⟨j.val + (m + 2), by omega⟩ + ⟨m + 2, by omega⟩ : Fin (2 * (m + 2))) =
        ⟨j.val, by omega⟩ := by
      ext; rw [fin2N_add_N]; simp [show ¬ j.val + (m + 2) < m + 2 by omega]
    have hsideA_next := (hside ⟨j.val + (m + 2), by omega⟩).1
    rw [h_opp] at hsideA_next
    have hcr : cross (A - A') (B' - A') = cross (B' - B) (A' - A) - cross (A' - A) (B - A) := by
      simp [cross]; ring
    linarith
  have hmax := segment_split_area_max ht_pos.le ht_lt1.le hs_pos.le hs_lt1.le hPA hPB
  have hle : S / ((m + 2 : ℕ) : ℝ) ≤ max (triangleArea A B A') (triangleArea A' B' A) :=
    le_trans hj hmax
  rcases le_max_iff.mp hle with h1 | h2
  · exact ⟨⟨j.val, by omega⟩, ⟨j.val + (m + 2), by omega⟩, h1⟩
  · exact ⟨⟨j.val + (m + 2), by omega⟩, ⟨j.val, by omega⟩, h2⟩

/-! ### Convex polygon area, periodicity reduction, and triangle area bounds -/

private lemma sum_edge_vectors_zero (n : ℕ) [NeZero n] (V : Fin (n + 1) → Plane)
    (hlast : V (Fin.last n) = V 0) :
    ∑ i : Fin n, (nextVertex n V i - vertex n V i) = 0 := by
  simp_rw [nextVertex_eq_vertex_add_one hlast]
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ i : Fin n, vertex n V (i + 1) = ∑ i : Fin n, vertex n V i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun _ => rfl
  rw [hshift, sub_self]

private lemma sum_cross_shift (n : ℕ) [NeZero n] (V : Fin (n + 1) → Plane)
    (hlast : V (Fin.last n) = V 0) (O : Plane) :
    ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) =
      ∑ i : Fin n, cross (vertex n V i - O) (nextVertex n V i - O) := by
  have h_eq : ∀ i : Fin n,
      cross (vertex n V i - O) (nextVertex n V i - O) =
      cross (vertex n V i) (nextVertex n V i) - cross O (nextVertex n V i - vertex n V i) := by
    intro i; simp [cross]; ring
  simp_rw [h_eq, Finset.sum_sub_distrib]
  have h_lin : ∑ i : Fin n, cross O (nextVertex n V i - vertex n V i) =
      cross O (∑ i : Fin n, (nextVertex n V i - vertex n V i)) := by
    have h0 : ∀ s : Finset (Fin n), ∀ f : Fin n → Plane,
        ∑ i ∈ s, cross O (f i) = cross O (∑ i ∈ s, f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [cross]
      | insert a s ha ih => simp [ha, ih, cross_add_right]
    exact h0 Finset.univ _
  rw [h_lin, sum_edge_vectors_zero n V hlast, cross]
  simp only [PiLp.zero_apply, mul_zero, sub_self, sub_zero]

private lemma cross_shift_eq (A B O : Plane) :
    cross (A - O) (B - O) = cross (B - A) (O - A) := by
  simp [cross]; ring

private lemma assigned_unique {n : ℕ} {V : Fin (n + 1) → Plane} {i : Fin n}
    {a b : ℝ} (ha : assigned n V i a) (hb : assigned n V i b) : a = b := by
  rcases ha.1 with ⟨X, hX, rfl⟩
  rcases hb.1 with ⟨Y, hY, rfl⟩
  exact le_antisymm (hb.2 X hX) (ha.2 Y hY)

private lemma all_eq_of_nextVertex_eq {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V) {i : Fin n}
    (hi : nextVertex n V i = vertex n V i) :
    ∀ j : Fin n, vertex n V j = vertex n V i := by
  intro j
  by_contra hne
  have hlt := hconv.2.2 i j hne (by rw [hi]; exact hne)
  rw [hi, sub_self, cross] at hlt
  simp only [PiLp.zero_apply, zero_mul, sub_self] at hlt
  exact lt_irrefl 0 hlt

private lemma nextVertex_eq_of_vertex_eq {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V) {i j : Fin n}
    (hij : vertex n V i = vertex n V j) :
    nextVertex n V i = nextVertex n V j := by
  have : NeZero n := ⟨by have := hconv.1; omega⟩
  by_cases hi : nextVertex n V i = vertex n V i
  · have h_all := all_eq_of_nextVertex_eq hconv hi
    rw [hi, nextVertex_eq_vertex_add_one hconv.2.1 j, h_all (j + 1), hij]
  · by_cases hj : nextVertex n V j = vertex n V j
    · have h_all := all_eq_of_nextVertex_eq hconv hj
      rw [hj, nextVertex_eq_vertex_add_one hconv.2.1 i, h_all (i + 1)]
    · by_contra hne
      have h1 : cross (nextVertex n V i - vertex n V i) (nextVertex n V j - vertex n V i) > 0 := by
        rw [nextVertex_eq_vertex_add_one hconv.2.1 j]
        apply hconv.2.2 i (j + 1)
        · rw [← nextVertex_eq_vertex_add_one hconv.2.1 j, hij]; exact hj
        · rw [← nextVertex_eq_vertex_add_one hconv.2.1 j]; exact Ne.symm hne
      have h2 : cross (nextVertex n V j - vertex n V j) (nextVertex n V i - vertex n V j) > 0 := by
        rw [nextVertex_eq_vertex_add_one hconv.2.1 i]
        apply hconv.2.2 j (i + 1)
        · rw [← nextVertex_eq_vertex_add_one hconv.2.1 i, ← hij]; exact hi
        · rw [← nextVertex_eq_vertex_add_one hconv.2.1 i]; exact hne
      rw [hij, cross_antisymm] at h1
      linarith

private lemma vertex_add_of_vertex_eq {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V) :
    ∀ (k : ℕ) {i j : Fin n},
      vertex n V i = vertex n V j →
      vertex n V (i + ⟨k % n, Nat.mod_lt _ (by have := hconv.1; omega)⟩) =
        vertex n V (j + ⟨k % n, Nat.mod_lt _ (by have := hconv.1; omega)⟩)
  | 0, i, j, hij => by
      have : NeZero n := ⟨by have := hconv.1; omega⟩
      simpa using hij
  | k + 1, i, j, hij => by
      have hn3 : 3 ≤ n := hconv.1
      have hn : 0 < n := by omega
      have : NeZero n := ⟨by omega⟩
      have hih := vertex_add_of_vertex_eq hconv k hij
      have hnext := nextVertex_eq_of_vertex_eq hconv hih
      rw [nextVertex_eq_vertex_add_one hconv.2.1, nextVertex_eq_vertex_add_one hconv.2.1] at hnext
      have h1 : (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) + 1 = ⟨(k + 1) % n, Nat.mod_lt _ hn⟩ := by
        ext; rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.add_mod]
      rw [add_assoc, add_assoc, h1] at hnext
      exact hnext

private lemma polygon_period_reduction {n : ℕ} {V : Fin (n + 1) → Plane} {A : Fin n → ℝ}
    (hconv : isConvexPolygon n V) (hA : ∀ i : Fin n, assigned n V i (A i)) :
    polygonArea n V = 0 ∨
      ∃ (m : ℕ) (V' : Fin (m + 1) → Plane) (A' : Fin m → ℝ) (c : ℝ),
        0 < c ∧
        isConvexPolygon m V' ∧
        (∀ i j : Fin m, i ≠ j → vertex m V' i ≠ vertex m V' j) ∧
        (∀ i : Fin m, assigned m V' i (A' i)) ∧
        polygonArea n V = c * polygonArea m V' ∧
        ∑ i : Fin n, A i = c * ∑ i : Fin m, A' i := by
  by_cases hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j
  · exact Or.inr ⟨n, V, A, 1, one_pos, hconv, hdist, hA, (one_mul _).symm, (one_mul _).symm⟩
  · push Not at hdist
    rcases hdist with ⟨i₀, j₀, hne, heq⟩
    have hn3 : 3 ≤ n := hconv.1
    have hn : 0 < n := by omega
    have : NeZero n := ⟨by omega⟩
    have hex_d : ∃ d : ℕ, ∃ hd : d < n, 0 < d ∧ vertex n V ⟨d, hd⟩ = vertex n V 0 := by
      have h_wlog : ∀ i j : Fin n, i.val < j.val → vertex n V i = vertex n V j →
          ∃ d : ℕ, ∃ hd : d < n, 0 < d ∧ vertex n V ⟨d, hd⟩ = vertex n V 0 := by
        intro i j hlt hij
        refine ⟨j.val - i.val, by omega, by omega, ?_⟩
        have hk := vertex_add_of_vertex_eq hconv (n - i.val) hij
        have h1 : i + ⟨(n - i.val) % n, Nat.mod_lt _ hn⟩ = 0 := by
          ext; rw [Fin.val_add]; simp only [Fin.val_zero]
          by_cases hi0 : i.val = 0
          · simp [hi0]
          · rw [Nat.mod_eq_of_lt (by omega : n - i.val < n),
              show i.val + (n - i.val) = n by omega, Nat.mod_self]
        have h2 : j + ⟨(n - i.val) % n, Nat.mod_lt _ hn⟩ = ⟨j.val - i.val, by omega⟩ := by
          ext; rw [Fin.val_add]; simp only
          by_cases hi0 : i.val = 0
          · simp [hi0, Nat.mod_eq_of_lt j.isLt]
          · rw [Nat.mod_eq_of_lt (by omega : n - i.val < n)]
            have : j.val + (n - i.val) = (j.val - i.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at hk
        exact hk.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h_wlog i₀ j₀ hlt heq
      · exact h_wlog j₀ i₀ hgt heq.symm
    classical
    let P : ℕ → Prop := fun d => 0 < d ∧ vertex n V ⟨d % n, Nat.mod_lt _ hn⟩ = vertex n V 0
    have hex_P : ∃ d, P d := by
      rcases hex_d with ⟨d, hdn, hd0, hd⟩
      exact ⟨d, hd0, by simpa [Nat.mod_eq_of_lt hdn] using hd⟩
    let m := Nat.find hex_P
    have hm_spec : P m := Nat.find_spec hex_P
    have hm_pos : 0 < m := hm_spec.1
    have hm_lt : m < n := by
      rcases hex_d with ⟨d, hdn, hd0, hd⟩
      exact lt_of_le_of_lt (Nat.find_min' hex_P ⟨hd0, by simpa [Nat.mod_eq_of_lt hdn] using hd⟩) hdn
    have hm_v : vertex n V ⟨m, hm_lt⟩ = vertex n V 0 := by
      simpa [Nat.mod_eq_of_lt hm_lt] using hm_spec.2
    have h_per : ∀ k : ℕ, vertex n V ⟨(k + m) % n, Nat.mod_lt _ hn⟩ =
        vertex n V ⟨k % n, Nat.mod_lt _ hn⟩ := by
      intro k
      have hk := vertex_add_of_vertex_eq hconv k hm_v
      have h1 : (⟨m, hm_lt⟩ : Fin n) + ⟨k % n, Nat.mod_lt _ hn⟩ = ⟨(k + m) % n, Nat.mod_lt _ hn⟩ := by
        ext; rw [Fin.val_add]; simp [Nat.add_comm, Nat.add_mod]
      have h2 : (0 : Fin n) + ⟨k % n, Nat.mod_lt _ hn⟩ = ⟨k % n, Nat.mod_lt _ hn⟩ := zero_add _
      rw [h1, h2] at hk
      exact hk
    have h_per_q : ∀ q k : ℕ, vertex n V ⟨(k + q * m) % n, Nat.mod_lt _ hn⟩ =
        vertex n V ⟨k % n, Nat.mod_lt _ hn⟩ := by
      intro q
      induction q with
      | zero => intro k; simp
      | succ q ih =>
          intro k
          rw [Nat.add_mul, one_mul, ← Nat.add_assoc, h_per, ih]
    have hm_dvd : m ∣ n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra hr0
      have hr_lt : n % m < m := Nat.mod_lt n hm_pos
      have hr_pos : 0 < n % m := Nat.pos_of_ne_zero hr0
      have h_eq : vertex n V ⟨(n % m) % n, Nat.mod_lt _ hn⟩ = vertex n V 0 := by
        have hdiv := Nat.div_add_mod n m
        have hq := h_per_q (n / m) (n % m)
        have hidx1 : (⟨(n % m + n / m * m) % n, Nat.mod_lt _ hn⟩ : Fin n) = 0 := by
          ext; simp only [Fin.val_zero]
          have hsum : n % m + n / m * m = n := by linarith [hdiv, Nat.mul_comm m (n / m)]
          rw [hsum, Nat.mod_self]
        rw [hidx1] at hq
        exact hq.symm
      exact absurd ⟨hr_pos, h_eq⟩ (Nat.find_min hex_P hr_lt)
    have h_per_fin : ∀ i : Fin n, vertex n V i =
        vertex n V ⟨i.val % m, lt_trans (Nat.mod_lt _ hm_pos) hm_lt⟩ := by
      intro i
      have hq := h_per_q (i.val / m) (i.val % m)
      have hidx1 : (⟨(i.val % m + i.val / m * m) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
        ext; simp only
        have hsum : i.val % m + i.val / m * m = i.val := by
          linarith [Nat.div_add_mod i.val m, Nat.mul_comm m (i.val / m)]
        rw [hsum, Nat.mod_eq_of_lt i.isLt]
      have hidx2 : (⟨i.val % m % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨i.val % m, lt_trans (Nat.mod_lt _ hm_pos) hm_lt⟩ := by
        ext; simp [Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hm_pos) hm_lt)]
      rw [hidx1, hidx2] at hq
      exact hq
    by_cases hm1 : m = 1
    · left
      have h01 : nextVertex n V 0 = vertex n V 0 := by
        rw [nextVertex_eq_vertex_add_one hconv.2.1 0]
        have h1 : (0 : Fin n) + 1 = ⟨m, hm_lt⟩ := by ext; simp [hm1, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [h1, hm_v]
      have h_all := all_eq_of_nextVertex_eq hconv h01
      unfold polygonArea
      have hsum : ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) = 0 := by
        have hterm : ∀ i : Fin n, cross (vertex n V i) (nextVertex n V i) = 0 := by
          intro i
          rw [nextVertex_eq_vertex_add_one hconv.2.1 i, h_all i, h_all (i + 1), cross_self]
        simp [hterm]
      rw [hsum, abs_zero, mul_zero]
    · by_cases hm2 : m = 2
      · left
        have hm2_dvd : 2 ∣ n := hm2 ▸ hm_dvd
        obtain ⟨q, hq⟩ := hm2_dvd
        have h_next_even : ∀ j : Fin n, j.val % 2 = 0 →
            nextVertex n V j = vertex n V ⟨1, by omega⟩ := by
          intro j hj
          rw [nextVertex_eq_vertex_add_one hconv.2.1 j, h_per_fin (j + 1)]
          have hmod : (j + 1).val % m = 1 := by
            rw [hm2, Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
            rw [Nat.mod_mod_of_dvd _ (by use q)]
            rw [Nat.add_mod, hj]
          congr 1; ext; simp [hmod]
        have h_next_odd : ∀ j : Fin n, j.val % 2 = 1 →
            nextVertex n V j = vertex n V 0 := by
          intro j hj
          rw [nextVertex_eq_vertex_add_one hconv.2.1 j, h_per_fin (j + 1)]
          have hmod : (j + 1).val % m = 0 := by
            rw [hm2, Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
            rw [Nat.mod_mod_of_dvd _ (by use q)]
            rw [Nat.add_mod, hj]
          congr 1; ext; simp [hmod]
        have h_sum0 : ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) = 0 := by
          let e : Fin q × Fin 2 ≃ Fin n :=
            { toFun := fun ⟨a, b⟩ => ⟨2 * a.val + b.val, by omega⟩
              invFun := fun i => ⟨⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩⟩
              left_inv := fun ⟨a, b⟩ => by ext <;> simp [Nat.add_mod] <;> omega
              right_inv := fun i => by ext; simp; omega }
          rw [← Fintype.sum_equiv e (fun x => cross (vertex n V (e x)) (nextVertex n V (e x)))
            (fun i => cross (vertex n V i) (nextVertex n V i)) (fun _ => rfl)]
          rw [Fintype.sum_prod_type]
          have hpair : ∀ a : Fin q,
              ∑ b : Fin 2, cross (vertex n V (e ⟨a, b⟩)) (nextVertex n V (e ⟨a, b⟩)) = 0 := by
            intro a
            rw [Fin.sum_univ_two]
            have h0v : vertex n V (e ⟨a, 0⟩) = vertex n V 0 := by
              rw [h_per_fin]; congr 1; ext; simp [e, hm2]
            have h1v : vertex n V (e ⟨a, 1⟩) = vertex n V ⟨1, by omega⟩ := by
              rw [h_per_fin]; congr 1; ext; simp [e, hm2]
            have h0n : nextVertex n V (e ⟨a, 0⟩) = vertex n V ⟨1, by omega⟩ :=
              h_next_even _ (by simp [e])
            have h1n : nextVertex n V (e ⟨a, 1⟩) = vertex n V 0 :=
              h_next_odd _ (by simp [e])
            rw [h0v, h1v, h0n, h1n, cross_antisymm (vertex n V ⟨1, by omega⟩) (vertex n V 0)]
            ring
          simp [hpair]
        unfold polygonArea
        rw [h_sum0, abs_zero, mul_zero]
      · right
        have hm3 : 3 ≤ m := by omega
        obtain ⟨q, hq⟩ := hm_dvd
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqp
          · simp at hq; omega
          · exact hqp
        let V' : Fin (m + 1) → Plane := fun i =>
          if h : i.val < m then V ⟨i.val, by omega⟩ else V 0
        let A' : Fin m → ℝ := fun i => A ⟨i.val, by omega⟩
        have hV'_last : V' (Fin.last m) = V' 0 := by
          dsimp [V']; simp [hm_pos]
        have hV'_v : ∀ i : Fin m, vertex m V' i = vertex n V ⟨i.val, by omega⟩ := by
          intro i; unfold vertex; dsimp [V']; simp [i.isLt]
        have hV'_n : ∀ i : Fin m, nextVertex m V' i = nextVertex n V ⟨i.val, by omega⟩ := by
          intro i
          have : NeZero m := ⟨by omega⟩
          rw [nextVertex_eq_vertex_add_one hV'_last i, nextVertex_eq_vertex_add_one hconv.2.1 ⟨i.val, by omega⟩]
          rw [hV'_v, h_per_fin (⟨i.val, by omega⟩ + 1)]
          congr 1; ext; dsimp only
          rw [Fin.val_add, Fin.val_add]
          have h1m : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
          have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1m, h1n, Nat.mod_mod_of_dvd _ (by use q)]
        have hconv' : isConvexPolygon m V' := by
          refine ⟨hm3, hV'_last, fun i j h1 h2 => ?_⟩
          rw [hV'_v, hV'_v] at h1
          rw [hV'_v, hV'_n] at h2
          rw [hV'_v, hV'_v, hV'_n]
          exact hconv.2.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ h1 h2
        have hdist' : ∀ i j : Fin m, i ≠ j → vertex m V' i ≠ vertex m V' j := by
          intro i j hij heq
          rw [hV'_v, hV'_v] at heq
          have h_wlog : ∀ a b : Fin m, a.val < b.val →
              vertex n V ⟨a.val, by omega⟩ = vertex n V ⟨b.val, by omega⟩ → False := by
            intro a b hlt hab
            have hk := vertex_add_of_vertex_eq hconv (n - a.val) hab
            have h1 : (⟨a.val, by omega⟩ : Fin n) + ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩ = 0 := by
              ext; rw [Fin.val_add]; simp only [Fin.val_zero]
              by_cases ha0 : a.val = 0
              · simp [ha0]
              · rw [Nat.mod_eq_of_lt (by omega : n - a.val < n),
                  show a.val + (n - a.val) = n by omega, Nat.mod_self]
            have h2 : (⟨b.val, by omega⟩ : Fin n) + ⟨(n - a.val) % n, Nat.mod_lt _ hn⟩ =
                ⟨b.val - a.val, by omega⟩ := by
              ext; rw [Fin.val_add]; simp only
              by_cases ha0 : a.val = 0
              · simp [ha0, Nat.mod_eq_of_lt (by omega : b.val < n)]
              · rw [Nat.mod_eq_of_lt (by omega : n - a.val < n)]
                have : b.val + (n - a.val) = (b.val - a.val) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2] at hk
            have hlt_m : b.val - a.val < m := by omega
            have hpos_m : 0 < b.val - a.val := by omega
            have hP : P (b.val - a.val) := ⟨hpos_m, by simpa [Nat.mod_eq_of_lt (by omega : b.val - a.val < n)] using hk.symm⟩
            exact absurd hP (Nat.find_min hex_P hlt_m)
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact h_wlog i j hlt heq
          · exact h_wlog j i hgt heq.symm
        have h_inside_iff : ∀ X : Plane, inside n V X ↔ inside m V' X := by
          intro X
          constructor
          · rintro ⟨w, hw0, hw1, rfl⟩
            refine ⟨fun j => ∑ i : Fin n with (⟨i.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j, w i, ?_, ?_, ?_⟩
            · intro j; exact Finset.sum_nonneg fun i _ => hw0 i
            · rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) (fun i => (⟨i.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) w] at hw1
              exact hw1
            · rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) (fun i => (⟨i.val % m, Nat.mod_lt _ hm_pos⟩ : Fin m)) (fun i => w i • vertex n V i)]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_smul]
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [h_per_fin i, hV'_v j, ← hi]
          · rintro ⟨w', hw0, hw1, rfl⟩
            refine ⟨fun i => if h : i.val < m then w' ⟨i.val, h⟩ else 0, ?_, ?_, ?_⟩
            · intro i; dsimp only; split_ifs with h <;> [exact hw0 _; exact le_refl 0]
            · let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
                { toFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val + m, by omega⟩)
                  invFun := fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
                  left_inv := fun x => by cases x with | inl j => simp [j.isLt] | inr j => simp [show ¬ j.val + m < m by omega]
                  right_inv := fun i => by dsimp only; split_ifs with h; rfl; ext; simp; omega }
              rw [← Fintype.sum_equiv e (fun x => if h : (e x).val < m then w' ⟨(e x).val, h⟩ else 0)
                (fun i => if h : i.val < m then w' ⟨i.val, h⟩ else 0) (fun _ => rfl)]
              rw [Fintype.sum_sum_type]
              have h1 : ∑ j : Fin m, (if h : (e (Sum.inl j)).val < m then w' ⟨(e (Sum.inl j)).val, h⟩ else 0) =
                  ∑ j : Fin m, w' j :=
                Finset.sum_congr rfl fun j _ => by simp [e, j.isLt]
              have h2 : ∑ j : Fin (n - m), (if h : (e (Sum.inr j)).val < m then w' ⟨(e (Sum.inr j)).val, h⟩ else 0) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                simp [e, show ¬ j.val + m < m by omega]
              rw [h1, h2, add_zero, hw1]
            · let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
                { toFun := Sum.elim (fun j => ⟨j.val, by omega⟩) (fun j => ⟨j.val + m, by omega⟩)
                  invFun := fun i => if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - m, by omega⟩
                  left_inv := fun x => by cases x with | inl j => simp [j.isLt] | inr j => simp [show ¬ j.val + m < m by omega]
                  right_inv := fun i => by dsimp only; split_ifs with h; rfl; ext; simp; omega }
              rw [← Fintype.sum_equiv e (fun x => (if h : (e x).val < m then w' ⟨(e x).val, h⟩ else 0) • vertex n V (e x))
                (fun i => (if h : i.val < m then w' ⟨i.val, h⟩ else 0) • vertex n V i) (fun _ => rfl)]
              rw [Fintype.sum_sum_type]
              have h1 : ∑ j : Fin m, (if h : (e (Sum.inl j)).val < m then w' ⟨(e (Sum.inl j)).val, h⟩ else 0) • vertex n V (e (Sum.inl j)) =
                  ∑ j : Fin m, w' j • vertex m V' j :=
                Finset.sum_congr rfl fun j _ => by simp [e, j.isLt, hV'_v j]
              have h2 : ∑ j : Fin (n - m), (if h : (e (Sum.inr j)).val < m then w' ⟨(e (Sum.inr j)).val, h⟩ else 0) • vertex n V (e (Sum.inr j)) = 0 := by
                refine Finset.sum_eq_zero fun j _ => ?_
                simp [e, show ¬ j.val + m < m by omega]
              rw [h1, h2, add_zero]
        have hA' : ∀ i : Fin m, assigned m V' i (A' i) := by
          intro i
          have hAi := hA ⟨i.val, by omega⟩
          rcases hAi with ⟨⟨X, hX, hXeq⟩, hmax⟩
          refine ⟨⟨X, (h_inside_iff X).mp hX, ?_⟩, fun Y hY => ?_⟩
          · rw [hV'_v, hV'_n]; exact hXeq
          · rw [hV'_v, hV'_n]; exact hmax Y ((h_inside_iff Y).mpr hY)
        have hA_mod : ∀ i : Fin n, A i = A' ⟨i.val % m, Nat.mod_lt _ hm_pos⟩ := by
          intro i
          have : NeZero m := ⟨by omega⟩
          apply assigned_unique (hA i)
          have hAi := hA' ⟨i.val % m, Nat.mod_lt _ hm_pos⟩
          rcases hAi with ⟨⟨X, hX, hXeq⟩, hmax⟩
          have hv : vertex n V i = vertex m V' ⟨i.val % m, Nat.mod_lt _ hm_pos⟩ := by
            rw [h_per_fin i, hV'_v]
          have hn' : nextVertex n V i = nextVertex m V' ⟨i.val % m, Nat.mod_lt _ hm_pos⟩ := by
            rw [nextVertex_eq_vertex_add_one hconv.2.1 i, h_per_fin (i + 1)]
            rw [nextVertex_eq_vertex_add_one hV'_last, hV'_v]
            congr 1; ext; dsimp only
            rw [Fin.val_add, Fin.val_add]
            have h1m : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
            have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1m, h1n, Nat.mod_mod_of_dvd _ (by use q), Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
          refine ⟨⟨X, (h_inside_iff X).mpr hX, ?_⟩, fun Y hY => ?_⟩
          · rw [hv, hn']; exact hXeq
          · rw [hv, hn']; exact hmax Y ((h_inside_iff Y).mp hY)
        let e : Fin q × Fin m ≃ Fin n :=
          { toFun := fun ⟨a, b⟩ => ⟨m * a.val + b.val, by nlinarith [a.isLt, b.isLt]⟩
            invFun := fun i => ⟨⟨i.val / m, Nat.div_lt_of_lt_mul (by rw [← hq]; exact i.isLt)⟩,
              ⟨i.val % m, Nat.mod_lt _ hm_pos⟩⟩
            left_inv := fun ⟨a, b⟩ => by
              ext
              · simp only
                rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt b.isLt, add_zero]
              · simp [Nat.add_mod, Nat.mod_eq_of_lt b.isLt]
            right_inv := fun i => by ext; simp; rw [Nat.div_add_mod] }
        have hsum_A : ∑ i : Fin n, A i = (q : ℝ) * ∑ j : Fin m, A' j := by
          rw [← Fintype.sum_equiv e (fun x => A (e x)) A (fun _ => rfl), Fintype.sum_prod_type]
          have h_row : ∀ a : Fin q, ∑ b : Fin m, A (e ⟨a, b⟩) = ∑ b : Fin m, A' b := by
            intro a; refine Finset.sum_congr rfl fun b _ => ?_
            rw [hA_mod (e ⟨a, b⟩)]
            congr 1; ext; simp [e, Nat.add_mod, Nat.mod_eq_of_lt b.isLt]
          simp [h_row, nsmul_eq_mul]
        have hsum_cross : ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) =
            (q : ℝ) * ∑ j : Fin m, cross (vertex m V' j) (nextVertex m V' j) := by
          rw [← Fintype.sum_equiv e (fun x => cross (vertex n V (e x)) (nextVertex n V (e x)))
            (fun i => cross (vertex n V i) (nextVertex n V i)) (fun _ => rfl), Fintype.sum_prod_type]
          have h_row : ∀ a : Fin q,
              ∑ b : Fin m, cross (vertex n V (e ⟨a, b⟩)) (nextVertex n V (e ⟨a, b⟩)) =
              ∑ b : Fin m, cross (vertex m V' b) (nextVertex m V' b) := by
            intro a; refine Finset.sum_congr rfl fun b _ => ?_
            have hv : vertex n V (e ⟨a, b⟩) = vertex m V' b := by
              rw [h_per_fin, hV'_v]; congr 1; ext; simp [e, Nat.add_mod, Nat.mod_eq_of_lt b.isLt]
            have hn' : nextVertex n V (e ⟨a, b⟩) = nextVertex m V' b := by
              have : NeZero m := ⟨by omega⟩
              rw [nextVertex_eq_vertex_add_one hconv.2.1, h_per_fin, nextVertex_eq_vertex_add_one hV'_last, hV'_v]
              congr 1; ext; dsimp only
              rw [Fin.val_add, Fin.val_add]
              have h1m : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
              have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
              rw [h1m, h1n, Nat.mod_mod_of_dvd _ (by use q)]
              change (m * a.val + b.val + 1) % m = (b.val + 1) % m
              rw [Nat.add_assoc, Nat.mul_add_mod]
            rw [hv, hn']
          simp [h_row, nsmul_eq_mul]
        have h_area : polygonArea n V = (q : ℝ) * polygonArea m V' := by
          unfold polygonArea
          rw [hsum_cross, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
          ring
        refine ⟨m, V', A', (q : ℝ), Nat.cast_pos.mpr hq_pos, hconv', hdist', hA', h_area, hsum_A⟩

private lemma cross_sum_pos_of_distinct {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j) :
    0 < ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) := by
  have hn3 : 3 ≤ n := hconv.1
  have : NeZero n := ⟨by omega⟩
  rw [sum_cross_shift n V hconv.2.1 (vertex n V 0)]
  have hnonneg : ∀ i : Fin n, 0 ≤ cross (vertex n V i - vertex n V 0) (nextVertex n V i - vertex n V 0) := by
    intro i
    by_cases hi0 : i.val = 0
    · have hi0' : i = 0 := by ext; exact hi0
      rw [hi0', sub_self, cross_antisymm, cross]; simp only [PiLp.zero_apply, mul_zero, sub_self, neg_zero, le_refl]
    · by_cases hi_last : i.val = n - 1
      · have hnext0 : nextVertex n V i = vertex n V 0 := by
          rw [nextVertex_eq_vertex_add_one hconv.2.1 i]
          congr 1; ext; rw [Fin.val_add]; simp [hi_last]
          have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          simp [show n - 1 + 1 = n by omega]
        rw [hnext0, sub_self, cross]; simp only [PiLp.zero_apply, mul_zero, sub_self, le_refl]
      · rw [cross_shift_eq]
        refine le_of_lt (hconv.2.2 i 0 ?_ ?_)
        · exact hdist 0 i (by intro h; apply hi0; rw [← h]; rfl)
        · rw [nextVertex_eq_vertex_add_one hconv.2.1 i]
          apply hdist 0 (i + 1)
          intro h
          have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          have hval : (0 : Fin n).val = (i + 1).val := congrArg Fin.val h
          rw [Fin.val_zero, Fin.val_add, h1] at hval
          by_cases hlt : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · omega
  have h1pos : 0 < cross (vertex n V ⟨1, by omega⟩ - vertex n V 0) (nextVertex n V ⟨1, by omega⟩ - vertex n V 0) := by
    rw [cross_shift_eq]
    refine hconv.2.2 ⟨1, by omega⟩ 0 ?_ ?_
    · apply hdist 0 ⟨1, by omega⟩
      intro h; have := congrArg Fin.val h; simp at this
    · rw [nextVertex_eq_vertex_add_one hconv.2.1 ⟨1, by omega⟩]
      apply hdist 0 (⟨1, by omega⟩ + 1)
      intro h
      have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
      have hval : (0 : Fin n).val = (⟨1, by omega⟩ + 1 : Fin n).val := congrArg Fin.val h
      rw [Fin.val_zero, Fin.val_add, h1] at hval
      simp [Nat.mod_eq_of_lt (by omega : 1 + 1 < n)] at hval
  exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨⟨1, by omega⟩, Finset.mem_univ _, h1pos⟩

private lemma two_mul_polygonArea_eq_of_distinct {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j) :
    2 * polygonArea n V = ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) := by
  unfold polygonArea
  rw [abs_of_pos (cross_sum_pos_of_distinct hconv hdist)]
  ring

private lemma statement_of_distinct_three {V : Fin 4 → Plane} {A : Fin 3 → ℝ}
    (hconv : isConvexPolygon 3 V)
    (hdist : ∀ i j : Fin 3, i ≠ j → vertex 3 V i ≠ vertex 3 V j)
    (hA : ∀ i : Fin 3, assigned 3 V i (A i)) :
    2 * polygonArea 3 V ≤ ∑ i : Fin 3, A i := by
  have hS : 2 * polygonArea 3 V =
      cross (vertex 3 V 0) (vertex 3 V 1) + cross (vertex 3 V 1) (vertex 3 V 2) + cross (vertex 3 V 2) (vertex 3 V 0) := by
    rw [two_mul_polygonArea_eq_of_distinct hconv hdist, Fin.sum_univ_three]
    rw [nextVertex_eq_vertex_add_one hconv.2.1 0, nextVertex_eq_vertex_add_one hconv.2.1 1,
        nextVertex_eq_vertex_add_one hconv.2.1 2]
    rfl
  have h0 : polygonArea 3 V ≤ A 0 := by
    have hle := triangleArea_le_of_assigned (hA 0) 2
    rw [nextVertex_eq_vertex_add_one hconv.2.1 0] at hle
    have hcr : cross (vertex 3 V 1 - vertex 3 V 0) (vertex 3 V 2 - vertex 3 V 0) = 2 * polygonArea 3 V := by
      rw [hS, cross_triangle]
    have hpos : 0 ≤ 2 * polygonArea 3 V := by unfold polygonArea; positivity
    unfold triangleArea at hle
    change (1 / 2) * |cross (vertex 3 V 1 - vertex 3 V 0) (vertex 3 V 2 - vertex 3 V 0)| ≤ A 0 at hle
    rw [hcr, abs_of_nonneg hpos] at hle
    linarith
  have h1 : polygonArea 3 V ≤ A 1 := by
    have hle := triangleArea_le_of_assigned (hA 1) 0
    rw [nextVertex_eq_vertex_add_one hconv.2.1 1] at hle
    have hcr : cross (vertex 3 V 2 - vertex 3 V 1) (vertex 3 V 0 - vertex 3 V 1) = 2 * polygonArea 3 V := by
      rw [hS, cross_triangle]; ring
    have hpos : 0 ≤ 2 * polygonArea 3 V := by unfold polygonArea; positivity
    unfold triangleArea at hle
    change (1 / 2) * |cross (vertex 3 V 2 - vertex 3 V 1) (vertex 3 V 0 - vertex 3 V 1)| ≤ A 1 at hle
    rw [hcr, abs_of_nonneg hpos] at hle
    linarith
  have h2 : polygonArea 3 V ≤ A 2 := by
    have hle := triangleArea_le_of_assigned (hA 2) 1
    rw [nextVertex_eq_vertex_add_one hconv.2.1 2] at hle
    have hcr : cross (vertex 3 V 0 - vertex 3 V 2) (vertex 3 V 1 - vertex 3 V 2) = 2 * polygonArea 3 V := by
      rw [hS, cross_triangle]; ring
    have hpos : 0 ≤ 2 * polygonArea 3 V := by unfold polygonArea; positivity
    unfold triangleArea at hle
    change (1 / 2) * |cross (vertex 3 V 0 - vertex 3 V 2) (vertex 3 V 1 - vertex 3 V 2)| ≤ A 2 at hle
    rw [hcr, abs_of_nonneg hpos] at hle
    linarith
  rw [Fin.sum_univ_three]
  have hS0 : 0 ≤ polygonArea 3 V := by unfold polygonArea; positivity
  linarith

private lemma triangleArea_vertex_lt_polygonArea {n : ℕ} {V : Fin (n + 1) → Plane}
    (hn4 : 4 ≤ n) (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    (i j : Fin n) :
    triangleArea (vertex n V i) (nextVertex n V i) (vertex n V j) < polygonArea n V := by
  have : NeZero n := ⟨by omega⟩
  have hSpos : 0 < polygonArea n V := by
    have := cross_sum_pos_of_distinct hconv hdist
    have := two_mul_polygonArea_eq_of_distinct hconv hdist
    linarith
  by_cases hji : j = i
  · rw [hji]
    unfold triangleArea
    rw [sub_self, cross]
    simp only [PiLp.zero_apply, mul_zero, sub_self, abs_zero, mul_zero]
    exact hSpos
  · by_cases hjnext : j = i + 1
    · rw [hjnext, nextVertex_eq_vertex_add_one hconv.2.1 i]
      unfold triangleArea
      rw [cross_self, abs_zero, mul_zero]
      exact hSpos
    · have h2S : 2 * polygonArea n V =
          ∑ m : Fin n, cross (vertex n V m - vertex n V j) (nextVertex n V m - vertex n V j) := by
        rw [two_mul_polygonArea_eq_of_distinct hconv hdist, sum_cross_shift n V hconv.2.1 (vertex n V j)]
      have hterm_nonneg : ∀ m : Fin n,
          0 ≤ cross (vertex n V m - vertex n V j) (nextVertex n V m - vertex n V j) := by
        intro m
        by_cases hmj : m = j
        · rw [hmj, sub_self, cross_antisymm, cross]; simp only [PiLp.zero_apply, mul_zero, sub_self, neg_zero, le_refl]
        · by_cases hm_prev : m + 1 = j
          · rw [nextVertex_eq_vertex_add_one hconv.2.1 m, hm_prev, sub_self, cross]
            simp only [PiLp.zero_apply, mul_zero, sub_self, le_refl]
          · rw [cross_shift_eq]
            refine le_of_lt (hconv.2.2 m j (hdist j m (Ne.symm hmj)) ?_)
            rw [nextVertex_eq_vertex_add_one hconv.2.1 m]
            exact hdist j (m + 1) (Ne.symm hm_prev)
      have h_exists_k : ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ k + 1 ≠ j := by
        have hcard : ({i, j, j - 1} : Finset (Fin n)).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
        have hex : ∃ k : Fin n, k ∉ ({i, j, j - 1} : Finset (Fin n)) := by
          by_contra! hall
          have hsub : (Finset.univ : Finset (Fin n)) ⊆ ({i, j, j - 1} : Finset (Fin n)) :=
            fun k _ => hall k
          have h4 := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at h4
          omega
        rcases hex with ⟨k, hk⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        refine ⟨k, hk.1, hk.2.1, ?_⟩
        intro heq
        apply hk.2.2
        rw [← heq, add_sub_cancel_right]
      rcases h_exists_k with ⟨k, hki, hkj, hkprev⟩
      have hk_pos : 0 < cross (vertex n V k - vertex n V j) (nextVertex n V k - vertex n V j) := by
        rw [cross_shift_eq]
        refine hconv.2.2 k j (hdist j k (Ne.symm hkj)) ?_
        rw [nextVertex_eq_vertex_add_one hconv.2.1 k]
        exact hdist j (k + 1) (Ne.symm hkprev)
      have hi_eq : cross (vertex n V i - vertex n V j) (nextVertex n V i - vertex n V j) =
          2 * triangleArea (vertex n V i) (nextVertex n V i) (vertex n V j) := by
        rw [cross_shift_eq]
        have hpos : 0 < cross (nextVertex n V i - vertex n V i) (vertex n V j - vertex n V i) := by
          refine hconv.2.2 i j (hdist j i hji) ?_
          rw [nextVertex_eq_vertex_add_one hconv.2.1 i]
          exact hdist j (i + 1) hjnext
        rw [triangleArea_eq_of_cross_nonneg hpos.le]
      have hsum_ge : cross (vertex n V i - vertex n V j) (nextVertex n V i - vertex n V j) +
          cross (vertex n V k - vertex n V j) (nextVertex n V k - vertex n V j) ≤
          ∑ m : Fin n, cross (vertex n V m - vertex n V j) (nextVertex n V m - vertex n V j) := by
        have hsub : ({i, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => hterm_nonneg m)
        rw [Finset.sum_pair hki.symm] at hle
        exact hle
      linarith

private lemma assigned_lt_polygonArea_of_distinct {n : ℕ} {V : Fin (n + 1) → Plane} {A : Fin n → ℝ}
    (hn4 : 4 ≤ n) (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    (hA : ∀ i : Fin n, assigned n V i (A i)) (i : Fin n) :
    A i < polygonArea n V := by
  rcases (hA i).1 with ⟨X, ⟨w, hw0, hw1, rfl⟩, hAi⟩
  rw [hAi]
  have hSpos : 0 < polygonArea n V := by
    have := cross_sum_pos_of_distinct hconv hdist
    have := two_mul_polygonArea_eq_of_distinct hconv hdist
    linarith
  have h_lin : cross (nextVertex n V i - vertex n V i) ((∑ j : Fin n, w j • vertex n V j) - vertex n V i) =
      ∑ j : Fin n, w j * cross (nextVertex n V i - vertex n V i) (vertex n V j - vertex n V i) := by
    have hsub : (∑ j : Fin n, w j • vertex n V j) - vertex n V i =
        ∑ j : Fin n, w j • (vertex n V j - vertex n V i) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
    rw [hsub]
    have h0 : ∀ s : Finset (Fin n), ∀ u : Plane, ∀ f : Fin n → Plane,
        cross u (∑ j ∈ s, f j) = ∑ j ∈ s, cross u (f j) := by
      intro s u f
      induction s using Finset.induction_on with
      | empty => simp [cross]
      | insert a s ha ih => simp [ha, ih, cross_add_right]
    rw [h0 Finset.univ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cross_smul_right]
  have h_tri_le : triangleArea (vertex n V i) (nextVertex n V i) (∑ j : Fin n, w j • vertex n V j) ≤
      ∑ j : Fin n, w j * triangleArea (vertex n V i) (nextVertex n V i) (vertex n V j) := by
    unfold triangleArea
    rw [h_lin]
    have h_mul : ∀ j : Fin n,
        w j * ((1 / 2 : ℝ) * |cross (nextVertex n V i - vertex n V i) (vertex n V j - vertex n V i)|) =
        (1 / 2 : ℝ) * (w j * |cross (nextVertex n V i - vertex n V i) (vertex n V j - vertex n V i)|) :=
      fun j => by ring
    simp_rw [h_mul]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 j)]
  have h_lt_sum : ∑ j : Fin n, w j * triangleArea (vertex n V i) (nextVertex n V i) (vertex n V j) <
      ∑ j : Fin n, w j * polygonArea n V := by
    have : ∃ j₀ : Fin n, 0 < w j₀ := by
      by_contra! hle
      have h0 : ∑ j : Fin n, w j ≤ 0 := Finset.sum_nonpos fun j _ => hle j
      linarith
    rcases this with ⟨j₀, hj₀⟩
    refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (triangleArea_vertex_lt_polygonArea hn4 hconv hdist i j).le (hw0 j)) ?_
    exact ⟨j₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (triangleArea_vertex_lt_polygonArea hn4 hconv hdist i j₀) hj₀⟩
  rw [← Finset.sum_mul, hw1, one_mul] at h_lt_sum
  linarith

/-! ### Rational subdivision and strictly convex vertex ordering -/

private lemma exists_subdiv_counts {n : ℕ} (hn4 : 4 ≤ n) (S : ℝ) (hS : 0 < S)
    (A : Fin n → ℝ) (hA0 : ∀ i, 0 ≤ A i) (hAS : ∀ i, A i < S)
    (hsum : ∑ i : Fin n, A i < 2 * S) :
    ∃ (N : ℕ) (k : Fin n → ℕ),
      3 ≤ N ∧
      (∀ i, 1 ≤ k i ∧ k i < N) ∧
      ∑ i : Fin n, k i = 2 * N ∧
      ∀ i, A i / S < (k i : ℝ) / (N : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_gap1 : 0 < 2 - ∑ i : Fin n, A i / S := by
    rw [← Finset.sum_div]
    have hdiv : (∑ i : Fin n, A i) / S < 2 := (div_lt_iff₀ hS).mpr hsum
    linarith
  have h_gap2 : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin n, δ ≤ 1 - A i / S := by
    have hex := Finset.exists_min_image Finset.univ (fun i => 1 - A i / S) Finset.univ_nonempty
    rcases hex with ⟨i₀, _, hi₀⟩
    refine ⟨1 - A i₀ / S, ?_, fun i => hi₀ i (Finset.mem_univ i)⟩
    have : A i₀ / S < 1 := (div_lt_one hS).mpr (hAS i₀)
    linarith
  rcases h_gap2 with ⟨δ, hδ_pos, hδ_le⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((n : ℝ) / (2 - ∑ i : Fin n, A i / S))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ)
  let N := max 3 (max N₁ N₂)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_gap1 : (n : ℝ) < (N : ℝ) * (2 - ∑ i : Fin n, A i / S) := by
    have h1 : (n : ℝ) / (2 - ∑ i : Fin n, A i / S) < N :=
      lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact (div_lt_iff₀ h_gap1).mp h1
  have hN_gap2 : 1 < (N : ℝ) * δ := by
    have h2 : 1 / δ < N :=
      lt_of_lt_of_le hN₂ (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact (div_lt_iff₀ hδ_pos).mp h2
  let k₀ : Fin n → ℕ := fun i => Nat.floor ((N : ℝ) * (A i / S)) + 1
  have hk₀_ge : ∀ i, 1 ≤ k₀ i := fun i => Nat.le_add_left 1 _
  have hk₀_gt : ∀ i, A i / S < (k₀ i : ℝ) / (N : ℝ) := by
    intro i
    rw [lt_div_iff₀ hN_pos, mul_comm]
    dsimp [k₀]
    push_cast
    exact Nat.lt_floor_add_one _
  have hk₀_lt : ∀ i, k₀ i < N := by
    intro i
    rw [← Nat.cast_lt (α := ℝ)]
    have hfl : (Nat.floor ((N : ℝ) * (A i / S)) : ℝ) ≤ (N : ℝ) * (A i / S) :=
      Nat.floor_le (mul_nonneg hN_pos.le (div_nonneg (hA0 i) hS.le))
    have hlt : (N : ℝ) * (A i / S) + 1 < (N : ℝ) := by
      have h1 : 1 < (N : ℝ) * (1 - A i / S) := lt_of_lt_of_le hN_gap2 (mul_le_mul_of_nonneg_left (hδ_le i) hN_pos.le)
      linarith
    dsimp [k₀]; push_cast; linarith
  have hk₀_sum : ∑ i : Fin n, k₀ i ≤ 2 * N := by
    rw [← Nat.cast_le (α := ℝ)]
    have h_le : ∑ i : Fin n, (k₀ i : ℝ) ≤ ∑ i : Fin n, ((N : ℝ) * (A i / S) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp [k₀]; push_cast
      linarith [Nat.floor_le (mul_nonneg hN_pos.le (div_nonneg (hA0 i) hS.le))]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h_le
    push_cast
    linarith
  have h_lift : ∀ (rem : ℕ) (k : Fin n → ℕ),
      (∀ i, 1 ≤ k i ∧ k i < N) →
      ∑ i : Fin n, k i + rem = 2 * N →
      ∃ k' : Fin n → ℕ, (∀ i, k i ≤ k' i ∧ k' i < N) ∧ ∑ i : Fin n, k' i = 2 * N := by
    intro rem
    induction rem with
    | zero =>
        intro k hk hsum_eq
        exact ⟨k, fun i => ⟨le_rfl, (hk i).2⟩, by omega⟩
    | succ rem ih =>
        intro k hk hsum_eq
        have hex : ∃ i₀ : Fin n, k i₀ < N - 1 := by
          by_contra! hall
          have hge : ∑ i : Fin n, (N - 1) ≤ ∑ i : Fin n, k i :=
            Finset.sum_le_sum fun i _ => hall i
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hge
          have h4N : 4 * (N - 1) ≤ n * (N - 1) := Nat.mul_le_mul_right _ hn4
          have h2N : 2 * N < n * (N - 1) := by omega
          omega
        rcases hex with ⟨i₀, hi₀⟩
        let k₁ : Fin n → ℕ := fun i => if i = i₀ then k i + 1 else k i
        have hk₁ : ∀ i, 1 ≤ k₁ i ∧ k₁ i < N := by
          intro i; dsimp [k₁]; split_ifs with h
          · subst h; exact ⟨by omega, by omega⟩
          · exact hk i
        have hsum₁ : ∑ i : Fin n, k₁ i + rem = 2 * N := by
          have : ∑ i : Fin n, k₁ i = ∑ i : Fin n, k i + 1 := by
            dsimp [k₁]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
                ← Finset.add_sum_erase _ k (Finset.mem_univ i₀)]
            simp only [↓reduceIte]
            have hrest : ∑ x ∈ Finset.univ.erase i₀, (if x = i₀ then k x + 1 else k x) =
                ∑ x ∈ Finset.univ.erase i₀, k x :=
              Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
            rw [hrest]; omega
          omega
        rcases ih k₁ hk₁ hsum₁ with ⟨k', hk', hsum'⟩
        refine ⟨k', fun i => ⟨le_trans ?_ (hk' i).1, (hk' i).2⟩, hsum'⟩
        dsimp [k₁]; split_ifs <;> omega
  rcases h_lift (2 * N - ∑ i : Fin n, k₀ i) k₀ (fun i => ⟨hk₀_ge i, hk₀_lt i⟩) (by omega) with
    ⟨k, hk_ge, hk_sum⟩
  refine ⟨N, k, hN3, fun i => ⟨le_trans (hk₀_ge i) (hk_ge i).1, (hk_ge i).2⟩, hk_sum, fun i => ?_⟩
  exact lt_of_lt_of_le (hk₀_gt i) (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hk_ge i).1) hN_pos.le)

private lemma two_basis_decomp {u v w : Plane} (huv : cross u v ≠ 0) :
    ∃ α β : ℝ, w = α • u + β • v ∧
      α = cross w v / cross u v ∧
      β = cross u w / cross u v := by
  let α := cross w v / cross u v
  let β := cross u w / cross u v
  refine ⟨α, β, ?_, rfl, rfl⟩
  have h1 : cross u (w - (α • u + β • v)) = 0 := by
    rw [cross_sub_right, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add]
    dsimp [β]; rw [div_mul_cancel₀ _ huv, sub_self]
  have h2 : cross v (w - (α • u + β • v)) = 0 := by
    rw [cross_sub_right, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero]
    dsimp [α]; rw [cross_antisymm v u, cross_antisymm v w]
    field_simp [huv]; ring
  exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero huv h1 h2)

private lemma convex_vertex_cross_pos {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j) :
    ∀ (a : Fin n) (d : ℕ) (_hd : 1 ≤ d) (c : Fin n) (hc : d < c.val),
      a.val = 0 →
      0 < cross (vertex n V ⟨d, lt_trans hc c.isLt⟩ - vertex n V a)
                (vertex n V c - vertex n V a) := by
  intro a d hd c hc ha0
  have hn3 : 3 ≤ n := hconv.1
  have hc_lt : c.val < n := c.isLt
  have : NeZero n := ⟨by omega⟩
  induction d generalizing c with
  | zero => omega
  | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        have ha_eq : a = 0 := by ext; exact ha0
        rw [ha_eq]
        have hnext0 : vertex n V ⟨1, by omega⟩ = nextVertex n V 0 := by
          rw [nextVertex_eq_vertex_add_one hconv.2.1 0]
          congr 1; ext; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hnext0]
        refine hconv.2.2 0 c ?_ ?_
        · exact hdist c 0 (by intro h; have := congrArg Fin.val h; simp at this; omega)
        · rw [nextVertex_eq_vertex_add_one hconv.2.1 0]
          exact hdist c (0 + 1) (by
            intro h; have hval := congrArg Fin.val h
            have h1' : (0 + 1 : Fin n).val = 1 := by
              rw [Fin.val_add]; simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
            rw [h1'] at hval; omega)
      · have hd1 : 1 ≤ d := by omega
        have hB'C : 0 < cross (vertex n V ⟨d, by omega⟩ - vertex n V a) (vertex n V c - vertex n V a) :=
          ih hd1 c (by omega) hc_lt
        have hB'B : 0 < cross (vertex n V ⟨d, by omega⟩ - vertex n V a) (vertex n V ⟨d + 1, by omega⟩ - vertex n V a) :=
          ih hd1 ⟨d + 1, by omega⟩ (by simp) (by omega)
        have hB'B_next : nextVertex n V ⟨d, by omega⟩ = vertex n V ⟨d + 1, by omega⟩ := by
          rw [nextVertex_eq_vertex_add_one hconv.2.1 ⟨d, by omega⟩]
          congr 1; ext; rw [Fin.val_add]
          have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
          rw [h1, Nat.mod_eq_of_lt (by omega : d + 1 < n)]
        have hB'B_C : 0 < cross (vertex n V ⟨d + 1, by omega⟩ - vertex n V ⟨d, by omega⟩)
                                (vertex n V c - vertex n V ⟨d, by omega⟩) := by
          rw [← hB'B_next]
          refine hconv.2.2 ⟨d, by omega⟩ c ?_ ?_
          · exact hdist c ⟨d, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)
          · rw [hB'B_next]
            exact hdist c ⟨d + 1, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this; omega)
        let A := vertex n V a
        let B' := vertex n V ⟨d, by omega⟩
        let B := vertex n V ⟨d + 1, by omega⟩
        let C := vertex n V c
        have huv : cross (B' - A) (B - B') ≠ 0 := by
          have : cross (B' - A) (B - B') = cross (B' - A) (B - A) := by
            have : B - B' = (B - A) - (B' - A) := by abel
            rw [this, cross_sub_right, cross_self, sub_zero]
          rw [this]; exact hB'B.ne'
        have huv_pos : 0 < cross (B' - A) (B - B') := by
          have : cross (B' - A) (B - B') = cross (B' - A) (B - A) := by
            have : B - B' = (B - A) - (B' - A) := by abel
            rw [this, cross_sub_right, cross_self, sub_zero]
          rw [this]; exact hB'B
        rcases two_basis_decomp (w := C - B') huv with ⟨α, β, hC_eq, hα, hβ⟩
        have hβ_pos : 0 < β := by
          rw [hβ]
          apply div_pos _ huv_pos
          have : cross (B' - A) (C - B') = cross (B' - A) (C - A) := by
            have : C - B' = (C - A) - (B' - A) := by abel
            rw [this, cross_sub_right, cross_self, sub_zero]
          rw [this]; exact hB'C
        have hα_neg : α < 0 := by
          rw [hα]
          apply div_neg_of_neg_of_pos _ huv_pos
          rw [cross_antisymm (C - B') (B - B')]
          exact neg_lt_zero.mpr hB'B_C
        by_contra! hle
        have hBA_C : cross (B - A) (C - A) = (β - (1 + α)) * cross (B' - A) (B - B') := by
          have hCA : C - A = (1 + α) • (B' - A) + β • (B - B') := by
            have : C - A = (C - B') + (B' - A) := by abel
            rw [this, hC_eq]; ext k; simp; ring
          have hBA : B - A = (B' - A) + (B - B') := by abel
          rw [hBA, hCA, cross_add_left, cross_add_right, cross_add_right,
              cross_smul_right, cross_smul_right, cross_smul_right, cross_smul_right,
              cross_self, cross_self, cross_antisymm (B - B') (B' - A)]
          ring
        have h_coeff : 0 ≤ 1 + α - β := by
          rw [hBA_C] at hle
          nlinarith
        have hC_conv : C = (-α) • A + (1 + α - β) • B' + β • B := by
          have : C - B' = α • (B' - A) + β • (B - B') := hC_eq
          ext k
          have hk := congrArg (fun p : Plane => p k) this
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
          linarith
        have h_cA : 0 ≤ cross (nextVertex n V c - C) (A - C) := by
          by_cases hca : nextVertex n V c = A
          · rw [hca, cross_self]
          · refine le_of_lt (hconv.2.2 c a ?_ (Ne.symm hca))
            exact hdist a c (by intro h; have := congrArg Fin.val h; simp [ha0] at this; omega)
        have h_cB' : 0 ≤ cross (nextVertex n V c - C) (B' - C) := by
          refine le_of_lt (hconv.2.2 c ⟨d, by omega⟩ ?_ ?_)
          · exact hdist ⟨d, by omega⟩ c (by intro h; have := congrArg Fin.val h; simp at this; omega)
          · rw [nextVertex_eq_vertex_add_one hconv.2.1 c]
            apply hdist ⟨d, by omega⟩ (c + 1)
            intro h; have hval := congrArg Fin.val h
            rw [Fin.val_add] at hval
            have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1] at hval
            by_cases hcn : c.val + 1 < n
            · rw [Nat.mod_eq_of_lt hcn] at hval; dsimp only at hval; omega
            · have : c.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hval; dsimp only at hval
              have ha0' : d = 0 := by omega
              exact hd0 ha0'
        have h_cB : 0 < cross (nextVertex n V c - C) (B - C) := by
          refine hconv.2.2 c ⟨d + 1, by omega⟩ ?_ ?_
          · exact hdist ⟨d + 1, by omega⟩ c (by intro h; have := congrArg Fin.val h; simp at this; omega)
          · rw [nextVertex_eq_vertex_add_one hconv.2.1 c]
            apply hdist ⟨d + 1, by omega⟩ (c + 1)
            intro h; have hval := congrArg Fin.val h
            rw [Fin.val_add] at hval
            have h1 : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1] at hval
            by_cases hcn : c.val + 1 < n
            · rw [Nat.mod_eq_of_lt hcn] at hval; dsimp only at hval; omega
            · have : c.val + 1 = n := by omega
              rw [this, Nat.mod_self] at hval; dsimp only at hval; omega
        have h_zero : cross (nextVertex n V c - C) (C - C) =
            (-α) * cross (nextVertex n V c - C) (A - C) +
            (1 + α - β) * cross (nextVertex n V c - C) (B' - C) +
            β * cross (nextVertex n V c - C) (B - C) := by
          have hCC : C - C = (-α) • (A - C) + (1 + α - β) • (B' - C) + β • (B - C) := by
            ext k
            have hk := congrArg (fun p : Plane => p k) hC_conv
            simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
            linarith
          rw [hCC, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right]
        rw [sub_self, cross_antisymm, cross] at h_zero
        simp only [PiLp.zero_apply] at h_zero
        have h_pos_sum : 0 < (-α) * cross (nextVertex n V c - C) (A - C) +
            (1 + α - β) * cross (nextVertex n V c - C) (B' - C) +
            β * cross (nextVertex n V c - C) (B - C) := by
          have t1 : 0 ≤ (-α) * cross (nextVertex n V c - C) (A - C) := mul_nonneg (by linarith) h_cA
          have t2 : 0 ≤ (1 + α - β) * cross (nextVertex n V c - C) (B' - C) := mul_nonneg h_coeff h_cB'
          have t3 : 0 < β * cross (nextVertex n V c - C) (B - C) := mul_pos hβ_pos h_cB
          linarith
        linarith

private lemma convex_vertex_cross_pos_any {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    {a b c : Fin n} (hab : a.val < b.val) (hbc : b.val < c.val) :
    0 < cross (vertex n V b - vertex n V a) (vertex n V c - vertex n V a) := by
  have hn3 : 3 ≤ n := hconv.1
  have : NeZero n := ⟨by omega⟩
  let V_rot : Fin (n + 1) → Plane := fun i =>
    if h : i.val < n then vertex n V (⟨i.val, h⟩ + a) else vertex n V a
  have hV_rot_last : V_rot (Fin.last n) = V_rot 0 := by
    dsimp [V_rot]; simp [show 0 < n by omega]
  have hV_rot_v : ∀ i : Fin n, vertex n V_rot i = vertex n V (i + a) := by
    intro i; unfold vertex; dsimp [V_rot]; simp [i.isLt]; rfl
  have hV_rot_n : ∀ i : Fin n, nextVertex n V_rot i = nextVertex n V (i + a) := by
    intro i
    rw [nextVertex_eq_vertex_add_one hV_rot_last i, nextVertex_eq_vertex_add_one hconv.2.1 (i + a)]
    rw [hV_rot_v, add_assoc, add_comm 1 a, ← add_assoc]
  have hconv_rot : isConvexPolygon n V_rot := by
    refine ⟨hn3, hV_rot_last, fun i j h1 h2 => ?_⟩
    rw [hV_rot_v, hV_rot_v] at h1
    rw [hV_rot_v, hV_rot_n] at h2
    rw [hV_rot_v, hV_rot_v, hV_rot_n]
    exact hconv.2.2 (i + a) (j + a) h1 h2
  have hdist_rot : ∀ i j : Fin n, i ≠ j → vertex n V_rot i ≠ vertex n V_rot j := by
    intro i j hij
    rw [hV_rot_v, hV_rot_v]
    exact hdist (i + a) (j + a) (fun h => hij (add_right_cancel h))
  let b' : Fin n := ⟨b.val - a.val, by omega⟩
  let c' : Fin n := ⟨c.val - a.val, by omega⟩
  have hb'_eq : b' + a = b := by
    ext; rw [Fin.val_add]; dsimp [b']
    rw [show b.val - a.val + a.val = b.val by omega, Nat.mod_eq_of_lt b.isLt]
  have hc'_eq : c' + a = c := by
    ext; rw [Fin.val_add]; dsimp [c']
    rw [show c.val - a.val + a.val = c.val by omega, Nat.mod_eq_of_lt c.isLt]
  have hpos := convex_vertex_cross_pos hconv_rot hdist_rot 0 b'.val (by dsimp [b']; omega) c'
    (by dsimp [b', c']; omega) rfl
  rw [hV_rot_v, hV_rot_v, hV_rot_v, zero_add] at hpos
  have hb'_mk : (⟨b'.val, lt_trans (by dsimp [b', c']; omega) c'.isLt⟩ : Fin n) = b' := rfl
  rw [hb'_mk, hb'_eq, hc'_eq] at hpos
  exact hpos

private lemma convex_vertex_cross_nonneg_le {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (hz : z ≤ n) :
    0 ≤ cross (V ⟨y, by omega⟩ - V ⟨x, by omega⟩) (V ⟨z, by omega⟩ - V ⟨x, by omega⟩) := by
  have hn3 : 3 ≤ n := hconv.1
  by_cases hxy_eq : x = y
  · subst hxy_eq; rw [sub_self, cross_antisymm, cross]; simp only [PiLp.zero_apply, mul_zero, sub_self, neg_zero, le_refl]
  · by_cases hyz_eq : y = z
    · subst hyz_eq; rw [cross_self]
    · have hxy_lt : x < y := by omega
      have hyz_lt : y < z := by omega
      rcases eq_or_lt_of_le hz with hzn | hzn'
      · have hVn : V ⟨z, by omega⟩ = V 0 := by
          have : (⟨z, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; exact hzn
          rw [this, hconv.2.1]
        rw [hVn]
        by_cases hx0 : x = 0
        · subst hx0
          have hV0 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
          rw [hV0, sub_self, cross]; simp only [PiLp.zero_apply, mul_zero, sub_self, le_refl]
        · have hx_pos : 0 < x := by omega
          have : NeZero n := ⟨by omega⟩
          have h1 : V ⟨x, by omega⟩ = vertex n V ⟨x, by omega⟩ := rfl
          have h2 : V ⟨y, by omega⟩ = vertex n V ⟨y, by omega⟩ := rfl
          have h3 : V 0 = vertex n V 0 := rfl
          rw [h1, h2, h3]
          have hpos := convex_vertex_cross_pos_any hconv hdist (a := 0) (b := ⟨x, by omega⟩) (c := ⟨y, by omega⟩) hx_pos hxy_lt
          have h_eq : cross (vertex n V ⟨y, by omega⟩ - vertex n V ⟨x, by omega⟩) (vertex n V 0 - vertex n V ⟨x, by omega⟩) =
              cross (vertex n V ⟨x, by omega⟩ - vertex n V 0) (vertex n V ⟨y, by omega⟩ - vertex n V 0) := by
            simp [cross]; ring
          rw [h_eq]
          exact hpos.le
      · have h1 : V ⟨x, by omega⟩ = vertex n V ⟨x, by omega⟩ := rfl
        have h2 : V ⟨y, by omega⟩ = vertex n V ⟨y, by omega⟩ := rfl
        have h3 : V ⟨z, by omega⟩ = vertex n V ⟨z, by omega⟩ := rfl
        rw [h1, h2, h3]
        exact (convex_vertex_cross_pos_any hconv hdist hxy_lt hyz_lt).le

/-! ### Polygon subdivision and main theorem -/

private def subdivPref {n : ℕ} (k : Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ j : Fin n with j.val < r, k j

private lemma subdivPref_zero {n : ℕ} (k : Fin n → ℕ) : subdivPref k 0 = 0 := by
  simp [subdivPref]

private lemma subdivPref_succ {n : ℕ} (k : Fin n → ℕ) {r : ℕ} (hr : r < n) :
    subdivPref k (r + 1) = subdivPref k r + k ⟨r, hr⟩ := by
  unfold subdivPref
  have h_eq : Finset.filter (fun j : Fin n => j.val < r + 1) Finset.univ =
      insert ⟨r, hr⟩ (Finset.filter (fun j : Fin n => j.val < r) Finset.univ) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have h_not : (⟨r, hr⟩ : Fin n) ∉ Finset.filter (fun j : Fin n => j.val < r) Finset.univ := by
    simp
  rw [h_eq, Finset.sum_insert h_not, add_comm]

private lemma subdivPref_mono {n : ℕ} (k : Fin n → ℕ) {r s : ℕ} (hrs : r ≤ s) :
    subdivPref k r ≤ subdivPref k s := by
  unfold subdivPref
  exact Finset.sum_le_sum_of_subset fun j hj => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega

private lemma subdivPref_n {n : ℕ} (k : Fin n → ℕ) :
    subdivPref k n = ∑ j : Fin n, k j := by
  unfold subdivPref
  have h_eq : Finset.filter (fun j : Fin n => j.val < n) Finset.univ = Finset.univ := by
    ext j; simp
  rw [h_eq]

private lemma subdivSide_exists {n : ℕ} (k : Fin n → ℕ) {x : ℕ}
    (hx : x < ∑ j : Fin n, k j) :
    ∃ i : ℕ, x < subdivPref k (i + 1) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    have : Finset.univ (α := Fin n) = ∅ := by ext i; have := i.isLt; omega
    rw [this, Finset.sum_empty] at hx
    exact Nat.not_lt_zero _ hx
  exact ⟨n - 1, by rw [Nat.sub_add_cancel hn0, subdivPref_n]; exact hx⟩

private noncomputable def subdivSide {n : ℕ} (k : Fin n → ℕ) {x : ℕ}
    (hx : x < ∑ j : Fin n, k j) : Fin n := by
  classical
  refine ⟨Nat.find (subdivSide_exists k hx), ?_⟩
  by_contra! hge
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by
    have : Finset.univ (α := Fin n) = ∅ := by ext i; have := i.isLt; omega
    rw [this, Finset.sum_empty] at hx
    exact Nat.not_lt_zero _ hx
  have hlt : n - 1 < Nat.find (subdivSide_exists k hx) := Nat.lt_of_lt_of_le (Nat.sub_lt hn0 zero_lt_one) hge
  have hP : x < subdivPref k (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn0, subdivPref_n]; exact hx
  exact Nat.find_min (subdivSide_exists k hx) hlt hP

private lemma subdivSide_lt {n : ℕ} (k : Fin n → ℕ) {x : ℕ} (hx : x < ∑ j : Fin n, k j) :
    x < subdivPref k ((subdivSide k hx).val + 1) := by
  classical
  unfold subdivSide
  dsimp only
  exact Nat.find_spec (subdivSide_exists k hx)

private lemma subdivPref_le_subdivSide {n : ℕ} (k : Fin n → ℕ) {x : ℕ}
    (hx : x < ∑ j : Fin n, k j) :
    subdivPref k (subdivSide k hx).val ≤ x := by
  classical
  unfold subdivSide
  dsimp only
  by_cases h0 : Nat.find (subdivSide_exists k hx) = 0
  · rw [h0, subdivPref_zero]; exact Nat.zero_le x
  · have hlt : Nat.find (subdivSide_exists k hx) - 1 < Nat.find (subdivSide_exists k hx) :=
      Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one
    have hnot : ¬ (x < subdivPref k (Nat.find (subdivSide_exists k hx) - 1 + 1)) :=
      Nat.find_min (subdivSide_exists k hx) hlt
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at hnot
    exact Nat.le_of_not_lt hnot

private lemma subdivSide_unique {n : ℕ} (k : Fin n → ℕ) {x : ℕ}
    (hx : x < ∑ j : Fin n, k j) {i : Fin n}
    (h1 : subdivPref k i.val ≤ x) (h2 : x < subdivPref k (i.val + 1)) :
    subdivSide k hx = i := by
  ext
  have ha1 := subdivPref_le_subdivSide k hx
  have ha2 := subdivSide_lt k hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : subdivPref k ((subdivSide k hx).val + 1) ≤ subdivPref k i.val :=
      subdivPref_mono k (by omega)
    omega
  · have hle : subdivPref k (i.val + 1) ≤ subdivPref k (subdivSide k hx).val :=
      subdivPref_mono k (by omega)
    omega

private noncomputable def subdivPt {n : ℕ} (V : Fin (n + 1) → Plane) (k : Fin n → ℕ)
    {M : ℕ} (hM : ∑ j : Fin n, k j = M) (idx : Fin M) : Plane :=
  let hx : idx.val < ∑ j : Fin n, k j := hM ▸ idx.isLt
  let i := subdivSide k hx
  let t : ℝ := ((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)
  (1 - t) • V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ + t • V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private lemma subdivPt_inside {n : ℕ} (V : Fin (n + 1) → Plane) (hlast : V (Fin.last n) = V 0)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) {M : ℕ} (hM : ∑ j : Fin n, k j = M) (idx : Fin M) :
    inside n V (subdivPt V k hM idx) := by
  have : NeZero n := ⟨by
    intro h0; subst h0; have := idx.isLt; simp at hM; omega⟩
  let hx : idx.val < ∑ j : Fin n, k j := hM ▸ idx.isLt
  let i := subdivSide k hx
  let t : ℝ := ((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)
  have hki_pos : (0 : ℝ) < k i := by positivity [hk i]
  have ht0 : 0 ≤ t := by positivity
  have h_step_lt : idx.val - subdivPref k i.val < k i := by
    have h1 := subdivPref_le_subdivSide k hx
    have h2 := subdivSide_lt k hx
    rw [subdivPref_succ k i.isLt] at h2
    have heta : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
    rw [heta] at h2
    change subdivPref k i.val ≤ idx.val at h1
    change idx.val < subdivPref k i.val + k i at h2
    omega
  have ht1 : t ≤ 1 := by
    dsimp [t]; rw [div_le_one hki_pos]; exact Nat.cast_le.mpr h_step_lt.le
  have hv0 : V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = vertex n V i := rfl
  have hv1 : V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = nextVertex n V i := rfl
  rw [subdivPt]
  change inside n V ((1 - t) • V ⟨i.val, _⟩ + t • V ⟨i.val + 1, _⟩)
  rw [hv0, hv1, nextVertex_eq_vertex_add_one hlast i]
  refine ⟨fun j => (if j = i then 1 - t else 0) + (if j = i + 1 then t else 0), ?_, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> linarith
  · simp [Finset.sum_add_distrib]
  · simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, (if j = i then 1 - t else 0) • vertex n V j = (1 - t) • vertex n V i := by
      simp [ite_smul]
    have h2 : ∑ j : Fin n, (if j = i + 1 then t else 0) • vertex n V j = t • vertex n V (i + 1) := by
      simp [ite_smul]
    rw [h1, h2]

private lemma subdivPt_eq_of_side {n : ℕ} (V : Fin (n + 1) → Plane) (k : Fin n → ℕ)
    {M : ℕ} (hM : ∑ i : Fin n, k i = M) (idx : Fin M) (i : Fin n)
    (h1 : subdivPref k i.val ≤ idx.val) (h2 : idx.val < subdivPref k i.val + k i) :
    subdivPt V k hM idx =
      (1 - ((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ +
      (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ := by
  unfold subdivPt
  have hi : subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm) = i := by
    apply subdivSide_unique
    · exact h1
    · rw [subdivPref_succ k i.isLt]; exact h2
  dsimp only
  simp only [hi]

private lemma subdivPt_next_diff {n : ℕ} (V : Fin (n + 1) → Plane) (hlast : V (Fin.last n) = V 0)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) {M : ℕ} [NeZero M] (hM : ∑ j : Fin n, k j = M)
    (idx : Fin M) :
    let i := subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
    subdivPt V k hM (idx + 1) - subdivPt V k hM idx =
      (1 / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
  have hM_pos : 0 < M := NeZero.pos M
  have : NeZero n := ⟨by intro h0; subst h0; simp at hM; omega⟩
  have hM1 : (1 : Fin M).val = 1 % M := rfl
  intro i
  have h1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
  have h2 := subdivSide_lt k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
  rw [subdivPref_succ k i.isLt] at h2
  have heta : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
  rw [heta] at h2
  change subdivPref k i.val ≤ idx.val at h1
  change idx.val < subdivPref k i.val + k i at h2
  have hki_pos : (0 : ℝ) < k i := by positivity [hk i]
  have h_pt_idx : subdivPt V k hM idx =
      vertex n V i + (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
    simp only [subdivPt]
    have hv0 : V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = vertex n V i := rfl
    have hv1 : V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = nextVertex n V i := rfl
    rw [hv0, hv1]
    ext c; simp; ring
  have h_pt_next : subdivPt V k hM (idx + 1) =
      vertex n V i + ((((idx.val - subdivPref k i.val : ℕ) + 1 : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
    by_cases h_same : idx.val + 1 < subdivPref k i.val + k i
    · have hM_le : subdivPref k i.val + k i ≤ M := by
        rw [← hM, ← subdivPref_n, ← heta, ← subdivPref_succ k i.isLt]
        exact subdivPref_mono k i.isLt
      have hidx1 : (idx + 1).val = idx.val + 1 := by
        rw [Fin.val_add, hM1]
        have hM_gt1 : 1 < M := by omega
        rw [Nat.mod_eq_of_lt hM_gt1, Nat.mod_eq_of_lt (by omega : idx.val + 1 < M)]
      have h_sub : (idx + 1).val - subdivPref k i.val = (idx.val - subdivPref k i.val) + 1 := by
        rw [hidx1]; omega
      rw [subdivPt_eq_of_side V k hM (idx + 1) i (by rw [hidx1]; omega) (by rw [hidx1]; exact h_same), h_sub]
      have hv0 : V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = vertex n V i := rfl
      have hv1 : V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = nextVertex n V i := rfl
      rw [hv0, hv1]
      ext c; simp; ring
    · have h_eq_end : idx.val + 1 = subdivPref k i.val + k i := by omega
      have h_coeff : ((((idx.val - subdivPref k i.val : ℕ) + 1 : ℕ) : ℝ) / (k i : ℝ)) = 1 := by
        have : idx.val - subdivPref k i.val + 1 = k i := by omega
        rw [this, div_self hki_pos.ne']
      rw [h_coeff, one_smul, add_sub_cancel]
      by_cases h_wrap : idx.val + 1 = M
      · have hi_last : i.val = n - 1 := by
          by_contra hne
          have hlt : i.val + 1 ≤ n - 1 := by omega
          have h_le : subdivPref k (i.val + 1) ≤ subdivPref k (n - 1) := subdivPref_mono k hlt
          have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
          have hn_eq : subdivPref k n = subdivPref k (n - 1) + k ⟨n - 1, by omega⟩ := by
            have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn0
            have h2 := subdivPref_succ k (by omega : n - 1 < n)
            rwa [h1] at h2
          have hn_gt : subdivPref k (n - 1) < M := by
            rw [← hM, ← subdivPref_n, hn_eq]
            have := hk ⟨n - 1, by omega⟩
            omega
          rw [subdivPref_succ k i.isLt, heta] at h_le
          omega
        have hidx1 : idx + 1 = 0 := by
          ext; rw [Fin.val_add, hM1]
          by_cases hM_eq1 : M = 1
          · subst hM_eq1; simp
          · rw [Nat.mod_eq_of_lt (by omega : 1 < M), h_wrap, Nat.mod_self]; rfl
        rw [hidx1, subdivPt_eq_of_side V k hM 0 0 (by simp [subdivPref_zero]) (by simp [subdivPref_zero]; have := hk 0; omega)]
        simp only [Fin.val_zero, subdivPref_zero, Nat.sub_zero, Nat.cast_zero, zero_div, sub_zero, one_smul,
          zero_smul, add_zero]
        rw [nextVertex_eq_vertex_add_one hlast i]
        have hi1_eq : i + 1 = 0 := by
          ext; rw [Fin.val_add]
          by_cases hn1 : n = 1
          · subst hn1; simp
          · have h1n : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt (by omega)
            rw [h1n, hi_last, show n - 1 + 1 = n by omega, Nat.mod_self]; rfl
        rw [hi1_eq]; rfl
      · have hidx1 : (idx + 1).val = idx.val + 1 := by
          rw [Fin.val_add, hM1]
          have : 1 < M := by omega
          rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega : idx.val + 1 < M)]
        have hi_lt : i.val + 1 < n := by
          by_contra hge
          have hi_last : i.val = n - 1 := by omega
          have hM' : subdivPref k (i.val + 1) = M := by
            rw [show i.val + 1 = n by omega, subdivPref_n, hM]
          rw [subdivPref_succ k i.isLt, heta] at hM'
          omega
        have h1_side : subdivPref k (⟨i.val + 1, hi_lt⟩ : Fin n).val ≤ (idx + 1).val := by
          dsimp only; rw [hidx1, h_eq_end, ← subdivPref_succ k i.isLt]
        have h2_side : (idx + 1).val < subdivPref k (⟨i.val + 1, hi_lt⟩ : Fin n).val + k ⟨i.val + 1, hi_lt⟩ := by
          dsimp only; rw [hidx1, h_eq_end, ← subdivPref_succ k i.isLt]
          have := hk ⟨i.val + 1, hi_lt⟩
          omega
        rw [subdivPt_eq_of_side V k hM (idx + 1) ⟨i.val + 1, hi_lt⟩ h1_side h2_side]
        have h_sub : (idx + 1).val - subdivPref k (⟨i.val + 1, hi_lt⟩ : Fin n).val = 0 := by
          dsimp only; rw [hidx1, h_eq_end, ← subdivPref_succ k i.isLt, Nat.sub_self]
        rw [h_sub]
        simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
        rfl
  rw [h_pt_next, h_pt_idx]
  ext c; simp; ring

private lemma subdivPt_cross_sum {n : ℕ} (V : Fin (n + 1) → Plane) (hlast : V (Fin.last n) = V 0)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) {M : ℕ} [NeZero M] (hM : ∑ j : Fin n, k j = M) :
    ∑ idx : Fin M, cross (subdivPt V k hM idx) (subdivPt V k hM (idx + 1)) =
      ∑ i : Fin n, cross (vertex n V i) (nextVertex n V i) := by
  have hM_pos : 0 < M := NeZero.pos M
  have : NeZero n := ⟨by intro h0; subst h0; simp at hM; omega⟩
  have hterm : ∀ idx : Fin M,
      cross (subdivPt V k hM idx) (subdivPt V k hM (idx + 1)) =
      (1 / (k (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)) : ℝ)) *
        cross (vertex n V (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))) (nextVertex n V (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))) := by
    intro idx
    let i := subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
    have hdiff := subdivPt_next_diff V hlast k hk hM idx
    have h_next : subdivPt V k hM (idx + 1) =
        subdivPt V k hM idx + (1 / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
      rw [← hdiff]; abel
    have h_pt : subdivPt V k hM idx =
        vertex n V i + (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
      simp only [subdivPt]
      have hv0 : V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = vertex n V i := rfl
      have hv1 : V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = nextVertex n V i := rfl
      rw [hv0, hv1]
      ext c; simp; ring
    rw [h_next, cross_add_right, cross_smul_right, h_pt]
    simp only [cross_add_left, cross_smul_left, cross_sub_left, cross_sub_right, cross_self,
        sub_zero, cross_antisymm (nextVertex n V i) (vertex n V i)]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin M)) (fun idx => subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcard : (Finset.filter (fun idx : Fin M => subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm) = i) Finset.univ).card = k i := by
    have h_eq : Finset.filter (fun idx : Fin M => subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm) = i) Finset.univ =
        Finset.image (fun r : Fin (k i) => ⟨subdivPref k i.val + r.val, by
          have h1 : subdivPref k i.val + k i = subdivPref k (i.val + 1) := by
            rw [subdivPref_succ k i.isLt]
          have h2 : subdivPref k (i.val + 1) ≤ M := by
            rw [← hM, ← subdivPref_n]; exact subdivPref_mono k i.isLt
          omega⟩) Finset.univ := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      constructor
      · intro hi
        have h1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
        have h2 := subdivSide_lt k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)
        rw [hi, subdivPref_succ k i.isLt] at h2
        have heta : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.eta i i.isLt
        rw [heta] at h2
        rw [hi] at h1
        refine ⟨⟨idx.val - subdivPref k i.val, by omega⟩, ?_⟩
        dsimp only; omega
      · rintro ⟨r, hr⟩
        refine congrArg Fin.val (subdivSide_unique k (Nat.lt_of_lt_of_eq idx.isLt hM.symm) ?_ ?_)
        · rw [← hr]; exact Nat.le_add_right _ _
        · rw [← hr, subdivPref_succ k i.isLt]; exact Nat.add_lt_add_left r.isLt _
    rw [h_eq, Finset.card_image_of_injective _ (fun a b h => by ext; have := congrArg Fin.val h; dsimp only at this; omega),
        Finset.card_univ, Fintype.card_fin]
  have hconst : ∀ idx ∈ Finset.filter (fun idx : Fin M => subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm) = i) Finset.univ,
      (1 / (k (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm)) : ℝ)) *
        cross (vertex n V (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))) (nextVertex n V (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))) =
      (1 / (k i : ℝ)) * cross (vertex n V i) (nextVertex n V i) := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rw [hidx]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
  have hki_pos : (0 : ℝ) < k i := by positivity [hk i]
  field_simp [hki_pos.ne']

private lemma cross_cyclic_1 (P Q R : Plane) :
    cross (Q - P) (R - P) = cross (R - Q) (P - Q) := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma cross_cyclic_2 (P Q R : Plane) :
    cross (Q - P) (R - P) = cross (P - R) (Q - R) := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma subdivPt_cross_nonneg_and_pos {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i) {M : ℕ} (hM : ∑ j : Fin n, k j = M)
    {a b c : Fin M} (hab : a.val < b.val) (hbc : b.val < c.val) :
    0 ≤ cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) ∧
    ((c.val - a.val > k (subdivSide k (Nat.lt_of_lt_of_eq a.isLt hM.symm)) ∧
      ¬(a.val = 0 ∧ (subdivSide k (Nat.lt_of_lt_of_eq b.isLt hM.symm)).val = n - 1)) →
      0 < cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a)) := by
  have hn3 : 3 ≤ n := hconv.1
  have : NeZero n := ⟨by omega⟩
  let ia := subdivSide k (Nat.lt_of_lt_of_eq a.isLt hM.symm)
  let ib := subdivSide k (Nat.lt_of_lt_of_eq b.isLt hM.symm)
  let ic := subdivSide k (Nat.lt_of_lt_of_eq c.isLt hM.symm)
  have ha1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq a.isLt hM.symm)
  have ha2 := subdivSide_lt k (Nat.lt_of_lt_of_eq a.isLt hM.symm)
  have hb1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq b.isLt hM.symm)
  have hb2 := subdivSide_lt k (Nat.lt_of_lt_of_eq b.isLt hM.symm)
  have hc1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq c.isLt hM.symm)
  have hc2 := subdivSide_lt k (Nat.lt_of_lt_of_eq c.isLt hM.symm)
  change subdivPref k ia.val ≤ a.val at ha1
  change a.val < subdivPref k (ia.val + 1) at ha2
  rw [subdivPref_succ k ia.isLt, Fin.eta] at ha2
  change subdivPref k ib.val ≤ b.val at hb1
  change b.val < subdivPref k (ib.val + 1) at hb2
  rw [subdivPref_succ k ib.isLt, Fin.eta] at hb2
  change subdivPref k ic.val ≤ c.val at hc1
  change c.val < subdivPref k (ic.val + 1) at hc2
  rw [subdivPref_succ k ic.isLt, Fin.eta] at hc2
  have hia_ib : ia.val ≤ ib.val := by
    by_contra hlt
    have h1 : ib.val + 1 ≤ ia.val := by omega
    have := subdivPref_mono k h1
    rw [subdivPref_succ k ib.isLt, Fin.eta] at this
    omega
  have hib_ic : ib.val ≤ ic.val := by
    by_contra hlt
    have h1 : ic.val + 1 ≤ ib.val := by omega
    have := subdivPref_mono k h1
    rw [subdivPref_succ k ic.isLt, Fin.eta] at this
    omega
  have hWa := subdivPt_eq_of_side V k hM a ia ha1 ha2
  have hWb := subdivPt_eq_of_side V k hM b ib hb1 hb2
  have hWc := subdivPt_eq_of_side V k hM c ic hc1 hc2
  set ta : ℝ := ((a.val - subdivPref k ia.val : ℕ) : ℝ) / (k ia : ℝ)
  set tb : ℝ := ((b.val - subdivPref k ib.val : ℕ) : ℝ) / (k ib : ℝ)
  set tc : ℝ := ((c.val - subdivPref k ic.val : ℕ) : ℝ) / (k ic : ℝ)
  have hka : (0 : ℝ) < k ia := by positivity [hk ia]
  have hkb : (0 : ℝ) < k ib := by positivity [hk ib]
  have hkc : (0 : ℝ) < k ic := by positivity [hk ic]
  have hta0 : 0 ≤ ta := by positivity
  have hta1 : ta < 1 := by
    dsimp [ta]; rw [div_lt_one hka]; exact_mod_cast (by omega : a.val - subdivPref k ia.val < k ia)
  have htb0 : 0 ≤ tb := by positivity
  have htb1 : tb < 1 := by
    dsimp [tb]; rw [div_lt_one hkb]; exact_mod_cast (by omega : b.val - subdivPref k ib.val < k ib)
  have htc0 : 0 ≤ tc := by positivity
  have htc1 : tc < 1 := by
    dsimp [tc]; rw [div_lt_one hkc]; exact_mod_cast (by omega : c.val - subdivPref k ic.val < k ic)
  by_cases hiab : ia.val = ib.val
  · have hib_eq : ib = ia := Fin.ext hiab.symm
    have hWb' : subdivPt V k hM b = (1 - tb) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + tb • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ := by
      rw [hWb, hib_eq]
    have htb_eq : tb = ((b.val - subdivPref k ia.val : ℕ) : ℝ) / (k ia : ℝ) := by
      dsimp [tb]; rw [hib_eq]
    by_cases hibc : ia.val = ic.val
    · have hic_eq : ic = ia := Fin.ext hibc.symm
      have hWc' : subdivPt V k hM c = (1 - tc) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + tc • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ := by
        rw [hWc, hic_eq]
      have hcol : cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) = 0 := by
        rw [hWa, hWb', hWc']
        have hba : (1 - tb) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + tb • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ -
            ((1 - ta) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + ta • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) =
            (tb - ta) • (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by
          ext d; simp; ring
        have hca : (1 - tc) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + tc • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ -
            ((1 - ta) • V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ + ta • V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) =
            (tc - ta) • (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by
          ext d; simp; ring
        rw [hba, hca, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
      refine ⟨hcol.ge, fun ⟨hca_gt, _⟩ => ?_⟩
      change c.val - a.val > k ia at hca_gt
      rw [hic_eq] at hc2
      exfalso; omega
    · have hia_ic : ia.val < ic.val := by omega
      have htb_ta : 0 < tb - ta := by
        dsimp [tb, ta]
        rw [hib_eq, sub_pos, div_lt_div_iff_of_pos_right hka]
        exact_mod_cast (by omega : a.val - subdivPref k ia.val < b.val - subdivPref k ia.val)
      have h_eq : cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) =
          (tb - ta) * ((1 - tc) * cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          tc * cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)) := by
        rw [hWa, hWb', hWc]
        simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hc0 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ia.val + 1) (z := ic.val)
        (Nat.le_succ _) hia_ic (Nat.le_of_lt ic.isLt)
      have hc1' := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ia.val + 1) (z := ic.val + 1)
        (Nat.le_succ _) (by omega) ic.isLt
      rw [h_eq]
      refine ⟨mul_nonneg htb_ta.le (add_nonneg (mul_nonneg (by linarith) hc0) (mul_nonneg htc0 hc1')), ?_⟩
      intro ⟨hca_gt, _⟩
      apply mul_pos htb_ta
      by_cases hic1 : ia.val + 1 < ic.val
      · have hpos0 : 0 < cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by
          exact convex_vertex_cross_pos_any hconv hdist (a := ia) (b := ⟨ia.val + 1, hic1.trans ic.isLt⟩) (c := ic)
            (Nat.lt_succ_self _) hic1
        have h1 : 0 < (1 - tc) * cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) :=
          mul_pos (by linarith) hpos0
        linarith [mul_nonneg htc0 hc1']
      · have hic_eq : ic.val = ia.val + 1 := by omega
        have htc_pos : 0 < tc := by
          have hpref : subdivPref k ic.val = subdivPref k ia.val + k ia := by
            rw [hic_eq, subdivPref_succ k ia.isLt, Fin.eta]
          change c.val - a.val > k ia at hca_gt
          dsimp [tc]; positivity [show 0 < c.val - subdivPref k ic.val by omega]
        have hpos1 : 0 < cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by
          by_cases hcn : ic.val + 1 = n
          · have hVn : V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ = V 0 := by
              have : (⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ : Fin (n + 1)) = Fin.last n := by ext; exact hcn
              rw [this, hconv.2.1]
            rw [hVn]
            have hia_pos : (0 : Fin n).val < ia.val := by rw [Fin.val_zero]; omega
            have h_eq' : cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
                (V 0 - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) =
                cross (vertex n V ia - vertex n V 0) (vertex n V ⟨ia.val + 1, by omega⟩ - vertex n V 0) := by
              have hV0 : vertex n V 0 = V 0 := rfl
              have hVa : vertex n V ia = V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ := rfl
              have hVa1 : vertex n V ⟨ia.val + 1, by omega⟩ = V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ := rfl
              rw [hV0, hVa, hVa1]; simp only [cross, PiLp.sub_apply]; ring
            rw [h_eq']
            exact convex_vertex_cross_pos_any hconv hdist (a := 0) (b := ia) (c := ⟨ia.val + 1, by omega⟩) hia_pos (Nat.lt_succ_self _)
          · exact convex_vertex_cross_pos_any hconv hdist (a := ia) (b := ⟨ia.val + 1, by omega⟩)
              (c := ⟨ic.val + 1, by omega⟩) (Nat.lt_succ_self _) (by dsimp; omega)
        have h2 : 0 < tc * cross (V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) :=
          mul_pos htc_pos hpos1
        linarith [mul_nonneg (by linarith : 0 ≤ 1 - tc) hc0]
  · have hia_ib_lt : ia.val < ib.val := by omega
    by_cases hibc : ib.val = ic.val
    · have hic_eq : ic = ib := Fin.ext hibc.symm
      have hWc' : subdivPt V k hM c = (1 - tc) • V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ + tc • V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ := by
        rw [hWc, hic_eq]
      have htc_tb : 0 < tc - tb := by
        dsimp [tc, tb]
        rw [hic_eq, sub_pos, div_lt_div_iff_of_pos_right hkb]
        exact_mod_cast (by omega : b.val - subdivPref k ib.val < c.val - subdivPref k ib.val)
      have h_eq : cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) =
          (tc - tb) * ((1 - ta) * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          ta * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩)
            (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩)) := by
        rw [hWa, hWb, hWc']
        simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hc0 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ib.val) (z := ib.val + 1)
        hia_ib_lt.le (Nat.le_succ _) ib.isLt
      have hc1' := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val + 1) (y := ib.val) (z := ib.val + 1)
        hia_ib_lt (Nat.le_succ _) ib.isLt
      rw [h_eq]
      refine ⟨mul_nonneg htc_tb.le (add_nonneg (mul_nonneg (by linarith) hc0) (mul_nonneg hta0 hc1')), ?_⟩
      intro ⟨_, hnot⟩
      apply mul_pos htc_tb
      by_cases h_end : ib.val + 1 = n
      · by_cases hia0 : ia.val = 0
        · have ha_pos : 0 < a.val := by
            by_contra ha0
            apply hnot
            exact ⟨by omega, by omega⟩
          have hta_pos : 0 < ta := by
            have hpref0 : subdivPref k ia.val = 0 := by rw [hia0, subdivPref_zero]
            dsimp [ta]; rw [hpref0, Nat.sub_zero]
            exact div_pos (by exact_mod_cast ha_pos) hka
          have hpos1 : 0 < cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩)
              (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by
            have hVn : V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ = V 0 := by
              have : (⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ : Fin (n + 1)) = Fin.last n := by ext; exact h_end
              rw [this, hconv.2.1]
            rw [hVn]
            have h_eq' : cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩)
                (V 0 - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) =
                cross (vertex n V ⟨ia.val + 1, by omega⟩ - vertex n V 0) (vertex n V ib - vertex n V 0) := by
              have hV0 : vertex n V 0 = V 0 := rfl
              have hVa1 : vertex n V ⟨ia.val + 1, by omega⟩ = V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩ := rfl
              have hVb : vertex n V ib = V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ := rfl
              rw [hV0, hVa1, hVb]; simp only [cross, PiLp.sub_apply]; ring
            rw [h_eq']
            exact convex_vertex_cross_pos_any hconv hdist (a := 0) (b := ⟨ia.val + 1, by omega⟩) (c := ib)
              (by rw [Fin.val_zero]; dsimp; omega) (by dsimp; omega)
          linarith [mul_nonneg (by linarith : 0 ≤ 1 - ta) hc0, mul_pos hta_pos hpos1]
        · have hpos0 : 0 < cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
              (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by
            have hVn : V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ = V 0 := by
              have : (⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ : Fin (n + 1)) = Fin.last n := by ext; exact h_end
              rw [this, hconv.2.1]
            rw [hVn]
            have h_eq' : cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
                (V 0 - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) =
                cross (vertex n V ia - vertex n V 0) (vertex n V ib - vertex n V 0) := by
              have hV0 : vertex n V 0 = V 0 := rfl
              have hVa : vertex n V ia = V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩ := rfl
              have hVb : vertex n V ib = V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ := rfl
              rw [hV0, hVa, hVb]; simp only [cross, PiLp.sub_apply]; ring
            rw [h_eq']
            exact convex_vertex_cross_pos_any hconv hdist (a := 0) (b := ia) (c := ib) (by rw [Fin.val_zero]; omega) hia_ib_lt
          linarith [mul_pos (by linarith : 0 < 1 - ta) hpos0, mul_nonneg hta0 hc1']
      · have hpos0 : 0 < cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩)
            (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) :=
          convex_vertex_cross_pos_any hconv hdist (a := ia) (b := ib) (c := ⟨ib.val + 1, by omega⟩)
            hia_ib_lt (Nat.lt_succ_self _)
        linarith [mul_pos (by linarith : 0 < 1 - ta) hpos0, mul_nonneg hta0 hc1']
    · have hib_ic_lt : ib.val < ic.val := by omega
      have h_expand : cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) =
          (1 - ta) * (1 - tb) * (1 - tc) * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          (1 - ta) * (1 - tb) * tc * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          (1 - ta) * tb * (1 - tc) * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          (1 - ta) * tb * tc * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) +
          ta * (1 - tb) * (1 - tc) * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) +
          ta * (1 - tb) * tc * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) +
          ta * tb * (1 - tc) * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) +
          ta * tb * tc * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by
        rw [hWa, hWb, hWc]
        simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have h000 := convex_vertex_cross_pos_any hconv hdist hia_ib_lt hib_ic_lt
      have h001 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ib.val) (z := ic.val + 1) hia_ib_lt.le (by omega) ic.isLt
      have h010 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ib.val + 1) (z := ic.val) (by omega) (by omega) ic.isLt.le
      have h011 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val) (y := ib.val + 1) (z := ic.val + 1) (by omega) (by omega) ic.isLt
      have h100 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val + 1) (y := ib.val) (z := ic.val) hia_ib_lt hib_ic_lt.le ic.isLt.le
      have h101 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val + 1) (y := ib.val) (z := ic.val + 1) hia_ib_lt (by omega) ic.isLt
      have h110 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val + 1) (y := ib.val + 1) (z := ic.val) (by omega) hib_ic_lt ic.isLt.le
      have h111 := convex_vertex_cross_nonneg_le hconv hdist (x := ia.val + 1) (y := ib.val + 1) (z := ic.val + 1) (by omega) (by omega) ic.isLt
      have ht_pos : 0 < (1 - ta) * (1 - tb) * (1 - tc) * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) :=
        mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) h000
      have hsum_pos : 0 < cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) := by
        rw [h_expand]
        have w1 : 0 ≤ (1 - ta) * (1 - tb) * tc * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by positivity
        have w2 : 0 ≤ (1 - ta) * tb * (1 - tc) * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by positivity
        have w3 : 0 ≤ (1 - ta) * tb * tc * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val, Nat.lt_succ_of_lt ia.isLt⟩) := by positivity
        have w4 : 0 ≤ ta * (1 - tb) * (1 - tc) * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by positivity
        have w5 : 0 ≤ ta * (1 - tb) * tc * cross (V ⟨ib.val, Nat.lt_succ_of_lt ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by positivity
        have w6 : 0 ≤ ta * tb * (1 - tc) * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val, Nat.lt_succ_of_lt ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by positivity
        have w7 : 0 ≤ ta * tb * tc * cross (V ⟨ib.val + 1, Nat.succ_lt_succ ib.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) (V ⟨ic.val + 1, Nat.succ_lt_succ ic.isLt⟩ - V ⟨ia.val + 1, Nat.succ_lt_succ ia.isLt⟩) := by positivity
        linarith
      exact ⟨hsum_pos.le, fun _ => hsum_pos⟩

private lemma subdivSide_lt_last_of_le_N {n : ℕ} (hn3 : 3 ≤ n) (k : Fin n → ℕ)
    {N : ℕ} (hsum : ∑ j : Fin n, k j = 2 * N) (hkN : ∀ i, k i < N)
    {x : Fin (2 * N)} (hx : x.val ≤ N) :
    (subdivSide k (Nat.lt_of_lt_of_eq x.isLt hsum.symm)).val ≠ n - 1 := by
  intro heq
  have h1 := subdivPref_le_subdivSide k (Nat.lt_of_lt_of_eq x.isLt hsum.symm)
  change subdivPref k (subdivSide k _).val ≤ x.val at h1
  rw [heq] at h1
  have hn0 : 0 < n := by omega
  have hpref_n : subdivPref k n = subdivPref k (n - 1) + k ⟨n - 1, by omega⟩ := by
    have h_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn0
    have h2 := subdivPref_succ k (by omega : n - 1 < n)
    rwa [h_eq] at h2
  rw [subdivPref_n, hsum] at hpref_n
  have := hkN ⟨n - 1, by omega⟩
  omega

private lemma subdivPt_hdir {n : ℕ} {m : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i < m + 2)
    (hM : ∑ j : Fin n, k j = 2 * (m + 2)) :
    ∀ i j : Fin (m + 2), i.val < j.val →
      0 < cross (subdivPt V k hM ⟨i.val + (m + 2), by omega⟩ - subdivPt V k hM ⟨i.val, by omega⟩)
                (subdivPt V k hM ⟨j.val + (m + 2), by omega⟩ - subdivPt V k hM ⟨j.val, by omega⟩) := by
  intro i j hij
  let a : Fin (2 * (m + 2)) := ⟨i.val, by omega⟩
  let b : Fin (2 * (m + 2)) := ⟨j.val, by omega⟩
  let c : Fin (2 * (m + 2)) := ⟨i.val + (m + 2), by omega⟩
  let d : Fin (2 * (m + 2)) := ⟨j.val + (m + 2), by omega⟩
  have heq : cross (subdivPt V k hM c - subdivPt V k hM a) (subdivPt V k hM d - subdivPt V k hM b) =
      cross (subdivPt V k hM c - subdivPt V k hM a) (subdivPt V k hM d - subdivPt V k hM a) +
      cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) := by
    simp only [cross, PiLp.sub_apply]; ring
  rw [heq]
  have h1 := (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
    (a := a) (b := c) (c := d) (by dsimp [a, c]; omega) (by dsimp [c, d]; omega)).1
  have h2_full := (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
    (a := a) (b := b) (c := c) (by dsimp [a, b]; omega) (by dsimp [b, c]; omega)).2
  have h2 : 0 < cross (subdivPt V k hM b - subdivPt V k hM a) (subdivPt V k hM c - subdivPt V k hM a) := by
    apply h2_full
    refine ⟨?_, ?_⟩
    · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq a.isLt hM.symm))).2
      dsimp [a, c]; omega
    · intro ⟨_, hbad⟩
      exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by dsimp [b]; omega) hbad
  linarith

private lemma subdivPt_hside {n : ℕ} {V : Fin (n + 1) → Plane}
    (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    {m : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 1 ≤ k i ∧ k i < m + 2)
    (hM : ∑ j : Fin n, k j = 2 * (m + 2)) :
    ∀ idx : Fin (2 * (m + 2)),
      cross (subdivPt V k hM (idx + ⟨m + 2, by omega⟩) - subdivPt V k hM idx)
            (subdivPt V k hM (idx + 1) - subdivPt V k hM idx) < 0 ∧
      cross (subdivPt V k hM (idx + ⟨m + 2, by omega⟩) - subdivPt V k hM idx)
            (subdivPt V k hM (idx - 1) - subdivPt V k hM idx) > 0 := by
  intro idx
  let N := m + 2
  let M := 2 * (m + 2)
  have hN_pos : 0 < N := by omega
  have hM_pos : 0 < M := by omega
  have hM1 : (1 : Fin M).val = 1 % M := rfl
  have h1_lt : 1 < M := by omega
  have h1_val : (1 : Fin M).val = 1 := by rw [hM1, Nat.mod_eq_of_lt h1_lt]
  have hN_val : (⟨N, by omega⟩ : Fin M).val = N := rfl
  constructor
  · rw [← neg_pos, cross_antisymm, neg_neg]
    by_cases h_lt : idx.val < N
    · have hidx1 : (idx + 1).val = idx.val + 1 := by
        rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
      have hidxN : (idx + ⟨N, by omega⟩).val = idx.val + N := by
        rw [Fin.val_add, hN_val, Nat.mod_eq_of_lt (by omega)]
      apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
        (a := idx) (b := idx + 1) (c := idx + ⟨N, by omega⟩) (by omega) (by omega)).2
      refine ⟨?_, ?_⟩
      · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))).2
        omega
      · intro ⟨_, hbad⟩
        exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad
    · have hidxN : (idx + ⟨N, by omega⟩).val = idx.val - N := by
        rw [Fin.val_add, hN_val]
        have : idx.val + N = (idx.val - N) + 2 * (m + 2) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h_top : idx.val + 1 < M
      · have hidx1 : (idx + 1).val = idx.val + 1 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt h_top]
        rw [cross_cyclic_2]
        apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
          (a := idx + ⟨N, by omega⟩) (b := idx) (c := idx + 1) (by omega) (by omega)).2
        refine ⟨?_, ?_⟩
        · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq (idx + ⟨N, by omega⟩).isLt hM.symm))).2
          omega
        · intro ⟨_, hbad⟩
          exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad
      · have hidx_eq : idx.val = M - 1 := by omega
        have hidx1 : (idx + 1).val = 0 := by
          rw [Fin.val_add, h1_val, show idx.val + 1 = M by omega, Nat.mod_self]
        rw [cross_cyclic_1]
        apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
          (a := idx + 1) (b := idx + ⟨N, by omega⟩) (c := idx) (by omega) (by omega)).2
        refine ⟨?_, ?_⟩
        · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq (idx + 1).isLt hM.symm))).2
          omega
        · intro ⟨_, hbad⟩
          exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad
  · by_cases h0 : idx.val = 0
    · have hidx_m1 : (idx - 1).val = M - 1 := by
        rw [Fin.val_sub, h0, h1_val, add_zero, Nat.mod_eq_of_lt (by omega)]
      have hidxN : (idx + ⟨N, by omega⟩).val = N := by
        rw [Fin.val_add, h0, hN_val, zero_add, Nat.mod_eq_of_lt (by omega)]
      apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
        (a := idx) (b := idx + ⟨N, by omega⟩) (c := idx - 1) (by omega) (by omega)).2
      refine ⟨?_, ?_⟩
      · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hM.symm))).2
        omega
      · intro ⟨_, hbad⟩
        exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad
    · have hidx_m1 : (idx - 1).val = idx.val - 1 := by
        rw [Fin.val_sub, h1_val]
        have : M - 1 + idx.val = (idx.val - 1) + 2 * (m + 2) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases h_lt : idx.val < N
      · have hidxN : (idx + ⟨N, by omega⟩).val = idx.val + N := by
          rw [Fin.val_add, hN_val, Nat.mod_eq_of_lt (by omega)]
        rw [cross_cyclic_2]
        apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
          (a := idx - 1) (b := idx) (c := idx + ⟨N, by omega⟩) (by omega) (by omega)).2
        refine ⟨?_, ?_⟩
        · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq (idx - 1).isLt hM.symm))).2
          omega
        · intro ⟨_, hbad⟩
          exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad
      · have hidxN : (idx + ⟨N, by omega⟩).val = idx.val - N := by
          rw [Fin.val_add, hN_val]
          have : idx.val + N = (idx.val - N) + 2 * (m + 2) := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [cross_cyclic_1]
        apply (subdivPt_cross_nonneg_and_pos hconv hdist k (fun r => (hk r).1) hM
          (a := idx + ⟨N, by omega⟩) (b := idx - 1) (c := idx) (by omega) (by omega)).2
        refine ⟨?_, ?_⟩
        · have := (hk (subdivSide k (Nat.lt_of_lt_of_eq (idx + ⟨N, by omega⟩).isLt hM.symm))).2
          omega
        · intro ⟨_, hbad⟩
          exact subdivSide_lt_last_of_le_N hconv.1 k hM (fun r => (hk r).2) (by omega) hbad

private lemma statement_of_distinct_ge_four {n : ℕ} {V : Fin (n + 1) → Plane} {A : Fin n → ℝ}
    (hn4 : 4 ≤ n) (hconv : isConvexPolygon n V)
    (hdist : ∀ i j : Fin n, i ≠ j → vertex n V i ≠ vertex n V j)
    (hA : ∀ i : Fin n, assigned n V i (A i)) :
    2 * polygonArea n V ≤ ∑ i : Fin n, A i := by
  by_contra hlt
  push Not at hlt
  have hS : 0 < polygonArea n V := by
    have h1 := cross_sum_pos_of_distinct hconv hdist
    have h2 := two_mul_polygonArea_eq_of_distinct hconv hdist
    linarith
  have hA0 : ∀ i, 0 ≤ A i := fun i => assigned_nonneg (hA i)
  have hAS : ∀ i, A i < polygonArea n V := fun i =>
    assigned_lt_polygonArea_of_distinct hn4 hconv hdist hA i
  obtain ⟨N, k, hN3, hk, hsumk, hk_bound⟩ :=
    exists_subdiv_counts hn4 (polygonArea n V) hS A hA0 hAS hlt
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  let W := subdivPt V k hsumk
  have hS_cross : 2 * polygonArea n V ≤ ∑ idx : Fin (2 * (m + 2)), cross (W idx) (W (idx + 1)) := by
    rw [two_mul_polygonArea_eq_of_distinct hconv hdist,
      subdivPt_cross_sum V hconv.2.1 k (fun i => (hk i).1) hsumk]
  obtain ⟨idx, jdx, h_tri⟩ := two_n_gon_main_diagonal_lemma W (polygonArea n V) hS_cross
    (subdivPt_hdir hconv hdist k hk hsumk) (subdivPt_hside hconv hdist k hk hsumk)
  let i := subdivSide k (Nat.lt_of_lt_of_eq idx.isLt hsumk.symm)
  have hki_pos : (0 : ℝ) < k i := by positivity [(hk i).1]
  have h_diff := subdivPt_next_diff V hconv.2.1 k (fun r => (hk r).1) hsumk idx
  change W (idx + 1) - W idx = (1 / (k i : ℝ)) • (nextVertex n V i - vertex n V i) at h_diff
  have h_pt : W idx = vertex n V i +
      (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
    dsimp [W]
    simp only [subdivPt]
    have hv0 : V ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = vertex n V i := rfl
    have hv1 : V ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = nextVertex n V i := rfl
    rw [hv0, hv1]
    ext c; simp; ring
  have h_area_eq : triangleArea (W idx) (W (idx + 1)) (W jdx) =
      (1 / (k i : ℝ)) * triangleArea (vertex n V i) (nextVertex n V i) (W jdx) := by
    unfold triangleArea
    rw [h_diff]
    have h_cross_eq : cross ((1 / (k i : ℝ)) • (nextVertex n V i - vertex n V i)) (W jdx - W idx) =
        (1 / (k i : ℝ)) * cross (nextVertex n V i - vertex n V i) (W jdx - vertex n V i) := by
      rw [cross_smul_left, h_pt]
      have h_sub : W jdx - (vertex n V i + (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i)) =
          (W jdx - vertex n V i) - (((idx.val - subdivPref k i.val : ℕ) : ℝ) / (k i : ℝ)) • (nextVertex n V i - vertex n V i) := by
        abel
      rw [h_sub, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
    rw [h_cross_eq, abs_mul, abs_of_pos (by positivity)]
    ring
  have h_le_Ai : triangleArea (vertex n V i) (nextVertex n V i) (W jdx) ≤ A i :=
    (hA i).2 (W jdx) (subdivPt_inside V hconv.2.1 k (fun r => (hk r).1) hsumk jdx)
  have h_bound1 : polygonArea n V / ((m + 2 : ℕ) : ℝ) ≤ (1 / (k i : ℝ)) * A i := by
    calc polygonArea n V / ((m + 2 : ℕ) : ℝ)
        ≤ triangleArea (W idx) (W (idx + 1)) (W jdx) := h_tri
      _ = (1 / (k i : ℝ)) * triangleArea (vertex n V i) (nextVertex n V i) (W jdx) := h_area_eq
      _ ≤ (1 / (k i : ℝ)) * A i := mul_le_mul_of_nonneg_left h_le_Ai (by positivity)
  have hm_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h_contra : (k i : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ A i / polygonArea n V := by
    rw [div_le_div_iff₀ hm_pos hS]
    have h1 : polygonArea n V * (k i : ℝ) ≤ A i * ((m + 2 : ℕ) : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left h_bound1 (mul_pos hki_pos hm_pos).le
      have h3 : (k i : ℝ) * ((m + 2 : ℕ) : ℝ) * (polygonArea n V / ((m + 2 : ℕ) : ℝ)) =
          polygonArea n V * (k i : ℝ) := by
        field_simp [hm_pos.ne']
      have h4 : (k i : ℝ) * ((m + 2 : ℕ) : ℝ) * ((1 / (k i : ℝ)) * A i) =
          A i * ((m + 2 : ℕ) : ℝ) := by
        field_simp [hki_pos.ne']
      linarith
    linarith
  exact not_lt_of_ge h_contra (hk_bound i)

public theorem imo_2006_p6 : statement := by
  intro n V A hconv hA
  rcases polygon_period_reduction hconv hA with h0 | ⟨m, V', A', c, hc, hconv', hdist', hA', harea, hsum⟩
  · rw [h0, mul_zero]
    exact Finset.sum_nonneg fun i _ => assigned_nonneg (hA i)
  · rw [harea, hsum]
    have hm3 : 3 ≤ m := hconv'.1
    have hmain' : 2 * polygonArea m V' ≤ ∑ i : Fin m, A' i := by
      by_cases hm_eq : m = 3
      · subst hm_eq
        exact statement_of_distinct_three hconv' hdist' hA'
      · exact statement_of_distinct_ge_four (by omega) hconv' hdist' hA'
    calc 2 * (c * polygonArea m V') = c * (2 * polygonArea m V') := by ring
      _ ≤ c * ∑ i : Fin m, A' i := mul_le_mul_of_nonneg_left hmain' hc.le

end Imo2006P6
