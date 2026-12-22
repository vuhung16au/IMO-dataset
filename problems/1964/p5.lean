/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1964/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1964P5` -> `Imo1964P5`; `public theorem main`
-> `public theorem imo_1964_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace Imo1964P5

/-- The Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The signed area determinant of two planar vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The standard inner product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The point with Cartesian coordinates `(x, y)`. -/
@[expose] public noncomputable def point (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

/-- The configuration condition of the problem on the five points
`P 0, …, P 4`. The points are distinct, and for any two distinct unordered
pairs `{i,j}` (`i < j`) and `{k,l}` (`k < l`), the joining lines are neither
parallel nor perpendicular; the coincidence case is excluded automatically
since coincident lines are parallel. -/
@[expose] public def config (P : Fin 5 → Plane) : Prop :=
  (∀ i j : Fin 5, i ≠ j → P i ≠ P j) ∧
    ∀ i j k l : Fin 5,
      i < j → k < l → (i ≠ k ∨ j ≠ l) →
        cross (P j - P i) (P l - P k) ≠ 0 ∧
          dot (P j - P i) (P l - P k) ≠ 0

/-- A triple `(i, j, k)` indexes the perpendicular from `P i` to the joining
line `P j P k`: `i` is the point the perpendicular passes through, and
`j < k` is the unordered pair defining the joining line. -/
@[expose] public def isPerpIndex (t : Fin 5 × Fin 5 × Fin 5) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2

/-- The vector `P k - P j` (with `t = (i, j, k)`) is a direction vector of
the joining line `P j P k`. It is therefore a normal vector of the
perpendicular through `P i` to that line, whose equation is
`⟨X, normal P t⟩ = lineConst P t`. -/
@[expose] public def normal
    (P : Fin 5 → Plane) (t : Fin 5 × Fin 5 × Fin 5) : Plane :=
  P t.2.2 - P t.2.1

/-- The constant term of the perpendicular line
`⟨X, normal P t⟩ = lineConst P t`, i.e. the equation of the line through
`P i` perpendicular to `P j P k`. -/
@[expose] public def lineConst
    (P : Fin 5 → Plane) (t : Fin 5 × Fin 5 × Fin 5) : ℝ :=
  dot (P t.1) (normal P t)

/-- Two perpendicular lines indexed by `a, b` intersect (are not parallel)
exactly when the cross product of their normal vectors is nonzero. -/
@[expose] public def intersects
    (P : Fin 5 → Plane)
    (a b : Fin 5 × Fin 5 × Fin 5) : Prop :=
  cross (normal P a) (normal P b) ≠ 0

/-- The intersection point of the perpendicular lines indexed by `a` and `b`,
solving the two linear equations. The formula is used only when
`intersects P a b` holds; if the lines are parallel it returns a junk point
which is filtered out of `intersectionFinset`. -/
@[expose] public noncomputable def intersect
    (P : Fin 5 → Plane)
    (a b : Fin 5 × Fin 5 × Fin 5) : Plane :=
  let u := normal P a
  let v := normal P b
  let c := lineConst P a
  let d := lineConst P b
  let det := u 0 * v 1 - u 1 * v 0
  point ((c * v 1 - u 1 * d) / det) ((u 0 * d - c * v 0) / det)

/-- The set of distinct intersection points of the 30 perpendicular lines:
the image of all ordered pairs of distinct perpendiculars that are not
parallel. Because `a ≠ b` and the lines are nonparallel, each image point is
the genuine intersection of the two lines, and `Finset.image` collapses
repeated occurrences of the same point. -/
@[expose] public noncomputable def intersectionFinset
    (P : Fin 5 → Plane) : Finset Plane := by
  classical
  let S : Finset (Fin 5 × Fin 5 × Fin 5) :=
    Finset.univ.filter isPerpIndex
  let pairs :
      Finset ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
    Finset.univ.filter (fun ab =>
      ab.1 ∈ S ∧ ab.2 ∈ S ∧ ab.1 ≠ ab.2 ∧ intersects P ab.1 ab.2)
  exact pairs.image (fun ab => intersect P ab.1 ab.2)

/-- Complete statement of IMO 1964 Problem 5.

`P : Fin 5 → Plane` are the five points, subject to `config P`. For each
ordered triple `(i, j, k)` with distinct entries and `j < k`, the line
through `P i` perpendicular to the line `P j P k` is drawn; there are
`5 * C(4,2) = 30` such lines. `intersectionFinset P` is the set of their
distinct intersection points. The statement characterizes the maximum as
`315`: every admissible configuration has at most `315` distinct
intersection points, and some admissible configuration attains `315`. -/
@[expose] public noncomputable def statement : Prop :=
  (∀ P : Fin 5 → Plane, config P → (intersectionFinset P).card ≤ 315) ∧
    (∃ P : Fin 5 → Plane, config P ∧ (intersectionFinset P).card = 315)

private lemma point_zero (x y : ℝ) : point x y 0 = x := by
  simp [point]

private lemma point_one (x y : ℝ) : point x y 1 = y := by
  simp [point]

private lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma intersect_symm (P : Fin 5 → Plane) (a b : Fin 5 × Fin 5 × Fin 5) :
    intersect P a b = intersect P b a := by
  apply plane_ext
  · simp only [intersect, point_zero]
    by_cases h : normal P a 0 * normal P b 1 - normal P a 1 * normal P b 0 = 0
    · have h' : normal P b 0 * normal P a 1 - normal P b 1 * normal P a 0 = 0 := by linarith
      simp [h, h']
    · have h' : normal P b 0 * normal P a 1 - normal P b 1 * normal P a 0 ≠ 0 := by
        intro heq; apply h; linarith
      rw [div_eq_div_iff h h']
      ring
  · simp only [intersect, point_one]
    by_cases h : normal P a 0 * normal P b 1 - normal P a 1 * normal P b 0 = 0
    · have h' : normal P b 0 * normal P a 1 - normal P b 1 * normal P a 0 = 0 := by linarith
      simp [h, h']
    · have h' : normal P b 0 * normal P a 1 - normal P b 1 * normal P a 0 ≠ 0 := by
        intro heq; apply h; linarith
      rw [div_eq_div_iff h h']
      ring

private lemma eq_intersect_of_dot (P : Fin 5 → Plane) (a b : Fin 5 × Fin 5 × Fin 5) (X : Plane)
    (hcross : intersects P a b)
    (ha : dot X (normal P a) = lineConst P a)
    (hb : dot X (normal P b) = lineConst P b) :
    X = intersect P a b := by
  have hdet : normal P a 0 * normal P b 1 - normal P a 1 * normal P b 0 ≠ 0 := hcross
  simp only [dot] at ha hb
  apply plane_ext
  · simp only [intersect, point_zero]
    rw [eq_div_iff hdet]
    have h1 := congr_arg (· * normal P b 1) ha
    have h2 := congr_arg (· * normal P a 1) hb
    linarith
  · simp only [intersect, point_one]
    rw [eq_div_iff hdet]
    have h1 := congr_arg (· * normal P b 0) ha
    have h2 := congr_arg (· * normal P a 0) hb
    linarith

private lemma dot_intersect_left (P : Fin 5 → Plane) (a b : Fin 5 × Fin 5 × Fin 5)
    (hcross : intersects P a b) :
    dot (intersect P a b) (normal P a) = lineConst P a := by
  have hdet : normal P a 0 * normal P b 1 - normal P a 1 * normal P b 0 ≠ 0 := hcross
  simp only [dot, intersect, point_zero, point_one]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
  ring

private lemma dot_intersect_right (P : Fin 5 → Plane) (a b : Fin 5 × Fin 5 × Fin 5)
    (hcross : intersects P a b) :
    dot (intersect P a b) (normal P b) = lineConst P b := by
  rw [intersect_symm]
  exact dot_intersect_left P b a (by
    simp only [intersects, cross] at hcross ⊢
    intro h; apply hcross; linarith)

private def isPerpBool (t : Fin 5 × Fin 5 × Fin 5) : Bool :=
  t.1 != t.2.1 && t.1 != t.2.2 && t.2.1 < t.2.2

private lemma isPerpBool_iff (t : Fin 5 × Fin 5 × Fin 5) :
    isPerpBool t = true ↔ isPerpIndex t := by
  simp only [isPerpBool, isPerpIndex, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  tauto

private def S_fin : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun t => isPerpBool t = true)

private def tripleIdx (t : Fin 5 × Fin 5 × Fin 5) : ℕ :=
  t.1.val * 25 + t.2.1.val * 5 + t.2.2.val

private lemma tripleIdx_injective : Function.Injective tripleIdx := by
  intro a b h
  simp only [tripleIdx] at h
  have ha1 := a.1.isLt; have ha2 := a.2.1.isLt; have ha3 := a.2.2.isLt
  have hb1 := b.1.isLt; have hb2 := b.2.1.isLt; have hb3 := b.2.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def unorderedPairs : Finset ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  (S_fin ×ˢ S_fin).filter (fun ab => tripleIdx ab.1 < tripleIdx ab.2 && ab.1.2 != ab.2.2)

private def sameTripleBool (a b : Fin 5 × Fin 5 × Fin 5) : Bool :=
  (a.1 == b.1 || a.1 == b.2.1 || a.1 == b.2.2) &&
  (a.2.1 == b.1 || a.2.1 == b.2.1 || a.2.1 == b.2.2) &&
  (a.2.2 == b.1 || a.2.2 == b.2.1 || a.2.2 == b.2.2)

private def specialPairs : Finset ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  unorderedPairs.filter (fun ab => (ab.1.1 == ab.2.1 || sameTripleBool ab.1 ab.2) = true)

private def otherPairs : Finset ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  unorderedPairs \ specialPairs

private def orderedTriples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  Finset.univ.filter (fun t => (t.1 < t.2.1 && t.2.1 < t.2.2) = true)

private def S_list : List (Fin 5 × Fin 5 × Fin 5) :=
  (List.finRange 5).flatMap fun i =>
    (List.finRange 5).flatMap fun j =>
      ((List.finRange 5).filter fun k => isPerpBool (i, j, k)).map fun k => (i, j, k)

private lemma mem_S_list_iff {a : Fin 5 × Fin 5 × Fin 5} :
    a ∈ S_list ↔ a ∈ S_fin := by
  simp only [S_list, S_fin, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, k, hk, rfl⟩
    exact hk
  · intro ha
    exact ⟨a.1, a.2.1, a.2.2, ha, rfl⟩

private def unorderedList : List ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  S_list.flatMap fun a =>
    (S_list.filter fun b => tripleIdx a < tripleIdx b && a.2 != b.2).map fun b => (a, b)

private def specialList : List ((Fin 5 × Fin 5 × Fin 5) × (Fin 5 × Fin 5 × Fin 5)) :=
  unorderedList.filter (fun ab => ab.1.1 == ab.2.1 || sameTripleBool ab.1 ab.2)

private lemma unorderedList_length : unorderedList.length = 405 := by
  have h1 : unorderedList.length =
      (S_list.map fun a =>
        (S_list.filter fun b => tripleIdx a < tripleIdx b && a.2 != b.2).length).sum := by
    simp only [unorderedList, List.length_flatMap, List.length_map]
  rw [h1]
  decide

private lemma unorderedList_nodup : unorderedList.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
  · exact (List.Nodup.filter _ (by decide : S_list.Nodup)).map
      (fun b1 b2 h => (congr_arg Prod.snd h))
  · refine (List.nodup_iff_pairwise_ne.mp (by decide : S_list.Nodup)).imp ?_
    intro a b hab x hx1 hx2
    simp only [List.mem_map] at hx1 hx2
    rcases hx1 with ⟨b1, _, rfl⟩
    rcases hx2 with ⟨b2, _, h⟩
    exact hab (congr_arg Prod.fst h).symm

private lemma unorderedPairs_eq_toFinset : unorderedPairs = unorderedList.toFinset := by
  ext ⟨a, b⟩
  simp only [unorderedPairs, unorderedList, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, Finset.mem_filter, Finset.mem_product, mem_S_list_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, h⟩
    exact ⟨a, ha, b, ⟨hb, h⟩, rfl⟩
  · rintro ⟨a', ha', b', ⟨hb', h⟩, h_eq⟩
    rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
    exact ⟨⟨ha', hb'⟩, h⟩

private lemma unorderedPairs_card : unorderedPairs.card = 405 := by
  rw [unorderedPairs_eq_toFinset, List.toFinset_card_of_nodup unorderedList_nodup,
    unorderedList_length]

private lemma specialPairs_eq_toFinset : specialPairs = specialList.toFinset := by
  ext ab
  simp only [specialPairs, specialList, unorderedPairs_eq_toFinset, Finset.mem_filter,
    List.mem_toFinset, List.mem_filter]

private lemma specialList_length : specialList.length = 105 := by decide

private lemma specialList_nodup : specialList.Nodup :=
  unorderedList_nodup.filter _

private lemma specialPairs_card : specialPairs.card = 105 := by
  rw [specialPairs_eq_toFinset,
    List.toFinset_card_of_nodup specialList_nodup,
    specialList_length]

private lemma otherPairs_card : otherPairs.card = 300 := by
  have hsub : specialPairs ⊆ unorderedPairs := Finset.filter_subset _ _
  rw [otherPairs, Finset.card_sdiff_of_subset hsub, unorderedPairs_card, specialPairs_card]

private lemma orderedTriples_card : orderedTriples.card = 10 := by decide

private def sortTriple (a : Fin 5 × Fin 5 × Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  let x := a.1; let y := a.2.1; let z := a.2.2
  if x < y then (x, y, z)
  else if x < z then (y, x, z)
  else (y, z, x)

private lemma sortTriple_spec_list :
    (S_list.all fun a => S_list.all fun b =>
      !(sameTripleBool a b) ||
      (let t := sortTriple a
       (t.1 < t.2.1 && t.2.1 < t.2.2) &&
       (a == (t.1, t.2.1, t.2.2) || a == (t.2.1, t.1, t.2.2) || a == (t.2.2, t.1, t.2.1)) &&
       (b == (t.1, t.2.1, t.2.2) || b == (t.2.1, t.1, t.2.2) || b == (t.2.2, t.1, t.2.1)))) = true := by
  decide

private lemma sameTriple_mem_orderedTriples {a b : Fin 5 × Fin 5 × Fin 5}
    (ha : a ∈ S_fin) (hb : b ∈ S_fin) (hs : sameTripleBool a b = true) :
    ∃ t ∈ orderedTriples,
      (a = (t.1, t.2.1, t.2.2) ∨ a = (t.2.1, t.1, t.2.2) ∨ a = (t.2.2, t.1, t.2.1)) ∧
      (b = (t.1, t.2.1, t.2.2) ∨ b = (t.2.1, t.1, t.2.2) ∨ b = (t.2.2, t.1, t.2.1)) := by
  have h1 := List.all_eq_true.mp sortTriple_spec_list a (mem_S_list_iff.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (mem_S_list_iff.mpr hb)
  simp only [hs, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true] at h2
  refine ⟨sortTriple a, ?_, ?_, ?_⟩
  · simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    simpa [decide_eq_true_eq] using h2.1.1
  · tauto
  · tauto

private lemma intersects_of_config {P : Fin 5 → Plane} (hcfg : config P)
    {a b : Fin 5 × Fin 5 × Fin 5} (ha : a ∈ S_fin) (hb : b ∈ S_fin) (hne : a.2 ≠ b.2) :
    intersects P a b := by
  simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, isPerpBool_iff,
    isPerpIndex] at ha hb
  have hne' : a.2.1 ≠ b.2.1 ∨ a.2.2 ≠ b.2.2 := by
    by_contra h
    push Not at h
    exact hne (Prod.ext h.1 h.2)
  exact (hcfg.2 a.2.1 a.2.2 b.2.1 b.2.2 ha.2.2 hb.2.2 hne').1

private noncomputable def H_pt (P : Fin 5 → Plane) (t : Fin 5 × Fin 5 × Fin 5) : Plane :=
  intersect P (t.1, t.2.1, t.2.2) (t.2.1, t.1, t.2.2)

private lemma orderedTriples_S_fin {t : Fin 5 × Fin 5 × Fin 5} (ht : t ∈ orderedTriples) :
    (t.1, t.2.1, t.2.2) ∈ S_fin ∧ (t.2.1, t.1, t.2.2) ∈ S_fin ∧ (t.2.2, t.1, t.2.1) ∈ S_fin := by
  simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq] at ht
  simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, isPerpBool_iff, isPerpIndex]
  refine ⟨⟨Fin.ne_of_lt ht.1, Fin.ne_of_lt (lt_trans ht.1 ht.2), ht.2⟩,
    ⟨(Fin.ne_of_lt ht.1).symm, Fin.ne_of_lt ht.2, lt_trans ht.1 ht.2⟩,
    ⟨(Fin.ne_of_lt (lt_trans ht.1 ht.2)).symm, (Fin.ne_of_lt ht.2).symm, ht.1⟩⟩

private lemma orthocenter_dot {P : Fin 5 → Plane} (hcfg : config P)
    {t : Fin 5 × Fin 5 × Fin 5} (ht : t ∈ orderedTriples) :
    dot (H_pt P t) (normal P (t.1, t.2.1, t.2.2)) = lineConst P (t.1, t.2.1, t.2.2) ∧
    dot (H_pt P t) (normal P (t.2.1, t.1, t.2.2)) = lineConst P (t.2.1, t.1, t.2.2) ∧
    dot (H_pt P t) (normal P (t.2.2, t.1, t.2.1)) = lineConst P (t.2.2, t.1, t.2.1) := by
  have hS := orderedTriples_S_fin ht
  have h12 : intersects P (t.1, t.2.1, t.2.2) (t.2.1, t.1, t.2.2) := by
    apply intersects_of_config hcfg hS.1 hS.2.1
    simp only [orderedTriples, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at ht
    intro h
    have := congr_arg Prod.fst h
    exact (Fin.ne_of_lt ht.1).symm this
  have h1 := dot_intersect_left P (t.1, t.2.1, t.2.2) (t.2.1, t.1, t.2.2) h12
  have h2 := dot_intersect_right P (t.1, t.2.1, t.2.2) (t.2.1, t.1, t.2.2) h12
  refine ⟨h1, h2, ?_⟩
  simp only [H_pt, dot, normal, lineConst, PiLp.sub_apply] at h1 h2 ⊢
  linarith

private lemma mem_intersectionFinset {P : Fin 5 → Plane} {X : Plane} :
    X ∈ intersectionFinset P ↔
      ∃ a b, isPerpIndex a ∧ isPerpIndex b ∧ a ≠ b ∧ intersects P a b ∧ intersect P a b = X := by
  classical
  simp only [intersectionFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, hne, hint⟩, rfl⟩
    exact ⟨a, b, ha, hb, hne, hint, rfl⟩
  · rintro ⟨a, b, ha, hb, hne, hint, rfl⟩
    exact ⟨(a, b), ⟨ha, hb, hne, hint⟩, rfl⟩

private lemma mem_unorderedPairs {a b : Fin 5 × Fin 5 × Fin 5} :
    (a, b) ∈ unorderedPairs ↔
      a ∈ S_fin ∧ b ∈ S_fin ∧ tripleIdx a < tripleIdx b ∧ a.2 ≠ b.2 := by
  simp only [unorderedPairs, Finset.mem_filter, Finset.mem_product, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, and_assoc]

private lemma mem_unordered_image {P : Fin 5 → Plane} {a b : Fin 5 × Fin 5 × Fin 5}
    (ha : a ∈ S_fin) (hb : b ∈ S_fin) (hlt : tripleIdx a < tripleIdx b) (hne : a.2 ≠ b.2) :
    intersect P a b ∈ unorderedPairs.image (fun ab => intersect P ab.1 ab.2) :=
  Finset.mem_image.mpr ⟨(a, b), mem_unorderedPairs.mpr ⟨ha, hb, hlt, hne⟩, rfl⟩

set_option linter.constructorNameAsVariable false in
private lemma intersectionFinset_sub_unordered (P : Fin 5 → Plane) :
    intersectionFinset P ⊆ unorderedPairs.image (fun ab => intersect P ab.1 ab.2) := by
  intro X hX
  rw [mem_intersectionFinset] at hX
  rcases hX with ⟨a, b, ha0, hb0, hne, hint, rfl⟩
  have hne2 : a.2 ≠ b.2 := by
    intro heq
    apply hint
    simp only [cross, normal, heq]
    ring
  have ha' : a ∈ S_fin := by
    simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, isPerpBool_iff]
    exact ha0
  have hb' : b ∈ S_fin := by
    simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, isPerpBool_iff]
    exact hb0
  rcases lt_trichotomy (tripleIdx a) (tripleIdx b) with hlt | heq | hgt
  · exact mem_unordered_image ha' hb' hlt hne2
  · exact absurd (tripleIdx_injective heq) hne
  · rw [intersect_symm P a b]
    exact mem_unordered_image hb' ha' hgt hne2.symm

private lemma orthocenter_dot_mem {P : Fin 5 → Plane} (hcfg : config P)
    {t : Fin 5 × Fin 5 × Fin 5} (ht : t ∈ orderedTriples)
    {a : Fin 5 × Fin 5 × Fin 5}
    (ha : a = (t.1, t.2.1, t.2.2) ∨ a = (t.2.1, t.1, t.2.2) ∨ a = (t.2.2, t.1, t.2.1)) :
    dot (H_pt P t) (normal P a) = lineConst P a := by
  have hdot := orthocenter_dot hcfg ht
  rcases ha with rfl | rfl | rfl
  · exact hdot.1
  · exact hdot.2.1
  · exact hdot.2.2

private lemma specialPairs_image_sub {P : Fin 5 → Plane} (hcfg : config P) :
    specialPairs.image (fun ab => intersect P ab.1 ab.2) ⊆
      Finset.univ.image P ∪ orderedTriples.image (H_pt P) := by
  intro X hX
  rcases Finset.mem_image.mp hX with ⟨⟨a, b⟩, hab, rfl⟩
  have hab_f := Finset.mem_filter.mp hab
  have hab_u : (a, b) ∈ unorderedPairs := hab_f.1
  have hab_m := Finset.mem_filter.mp hab_u
  have ha : a ∈ S_fin := (Finset.mem_product.mp hab_m.1).1
  have hb : b ∈ S_fin := (Finset.mem_product.mp hab_m.1).2
  have hne2 : a.2 ≠ b.2 := by
    have := hab_m.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
    exact this.2
  have hint : intersects P a b := intersects_of_config hcfg ha hb hne2
  have hcond : a.1 = b.1 ∨ sameTripleBool a b = true := by
    have := hab_f.2
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact this
  rcases hcond with h1 | hs
  · apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, ?_⟩
    exact eq_intersect_of_dot P a b (P a.1) hint
      (by simp [lineConst]) (by simp [lineConst, h1])
  · apply Finset.mem_union_right
    rcases sameTriple_mem_orderedTriples ha hb hs with ⟨t, ht, ha_t, hb_t⟩
    refine Finset.mem_image.mpr ⟨t, ht, ?_⟩
    exact eq_intersect_of_dot P a b (H_pt P t) hint
      (orthocenter_dot_mem hcfg ht ha_t) (orthocenter_dot_mem hcfg ht hb_t)

private lemma upper_bound (P : Fin 5 → Plane) (hcfg : config P) :
    (intersectionFinset P).card ≤ 315 := by
  have h_split : unorderedPairs = specialPairs ∪ otherPairs := by
    ext ab
    simp only [otherPairs, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro h
      by_cases hs : ab ∈ specialPairs
      · exact Or.inl hs
      · exact Or.inr ⟨h, hs⟩
    · rintro (h | ⟨h, _⟩)
      · exact (Finset.mem_filter.mp h).1
      · exact h
  have h_img_split : unorderedPairs.image (fun ab => intersect P ab.1 ab.2) =
      specialPairs.image (fun ab => intersect P ab.1 ab.2) ∪
      otherPairs.image (fun ab => intersect P ab.1 ab.2) := by
    rw [h_split, Finset.image_union]
  calc (intersectionFinset P).card
      ≤ (unorderedPairs.image (fun ab => intersect P ab.1 ab.2)).card :=
        Finset.card_le_card (intersectionFinset_sub_unordered P)
    _ ≤ (specialPairs.image (fun ab => intersect P ab.1 ab.2)).card +
        (otherPairs.image (fun ab => intersect P ab.1 ab.2)).card := by
        rw [h_img_split]; exact Finset.card_union_le _ _
    _ ≤ (Finset.univ.image P ∪ orderedTriples.image (H_pt P)).card + otherPairs.card := by
        exact Nat.add_le_add (Finset.card_le_card (specialPairs_image_sub hcfg)) Finset.card_image_le
    _ ≤ (Finset.univ.image P).card + (orderedTriples.image (H_pt P)).card + otherPairs.card := by
        exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (Finset.univ : Finset (Fin 5)).card + orderedTriples.card + otherPairs.card := by
        exact Nat.add_le_add_right
          (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
    _ = 315 := by
        rw [Finset.card_fin, orderedTriples_card, otherPairs_card]

private def witX (i : Fin 5) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 9

private noncomputable def witP (i : Fin 5) : Plane :=
  point (witX i : ℝ) ((witX i : ℝ) ^ 2)

private lemma witX_inj : ∀ i j : Fin 5, i ≠ j → witX i ≠ witX j := by decide

private def witCross (i j k l : Fin 5) : ℤ :=
  (witX j - witX i) * ((witX l) ^ 2 - (witX k) ^ 2) -
    ((witX j) ^ 2 - (witX i) ^ 2) * (witX l - witX k)

private def witDot (i j k l : Fin 5) : ℤ :=
  (witX j - witX i) * (witX l - witX k) +
    ((witX j) ^ 2 - (witX i) ^ 2) * ((witX l) ^ 2 - (witX k) ^ 2)

private lemma wit_nondeg :
    ∀ i j k l : Fin 5, i < j → k < l → (i ≠ k ∨ j ≠ l) →
      witCross i j k l ≠ 0 ∧ witDot i j k l ≠ 0 := by
  decide

private lemma witP_config : config witP := by
  constructor
  · intro i j hij heq
    have h0 : (witP i) 0 = (witP j) 0 := congr_arg (fun p => p 0) heq
    simp only [witP, point_zero] at h0
    exact witX_inj i j hij (Int.cast_inj.mp h0)
  · intro i j k l hij hkl hne
    have hc : cross (witP j - witP i) (witP l - witP k) = (witCross i j k l : ℝ) := by
      simp only [cross, witP, witCross, PiLp.sub_apply, point_zero, point_one]
      push_cast
      ring
    have hd : dot (witP j - witP i) (witP l - witP k) = (witDot i j k l : ℝ) := by
      simp only [dot, witP, witDot, PiLp.sub_apply, point_zero, point_one]
      push_cast
      ring
    rw [hc, hd]
    have hnd := wit_nondeg i j k l hij hkl hne
    exact ⟨Int.cast_ne_zero.mpr hnd.1, Int.cast_ne_zero.mpr hnd.2⟩

private def witNormal0 (t : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  witX t.2.2 - witX t.2.1

private def witNormal1 (t : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  (witX t.2.2) ^ 2 - (witX t.2.1) ^ 2

private def witLineConst (t : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  witX t.1 * witNormal0 t + (witX t.1) ^ 2 * witNormal1 t

private def witNumX (a b : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  witLineConst a * witNormal1 b - witNormal1 a * witLineConst b

private def witNumY (a b : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  witNormal0 a * witLineConst b - witLineConst a * witNormal0 b

private def witDet (a b : Fin 5 × Fin 5 × Fin 5) : ℤ :=
  witNormal0 a * witNormal1 b - witNormal1 a * witNormal0 b

private def witTriple (a b : Fin 5 × Fin 5 × Fin 5) : ℤ × ℤ × ℤ :=
  let nx := witNumX a b
  let ny := witNumY a b
  let d := witDet a b
  if d < 0 then (-nx, -ny, -d) else (nx, ny, d)

private def witTList : List (ℤ × ℤ × ℤ) :=
  S_list.flatMap fun a =>
    (S_list.filter fun b => tripleIdx a < tripleIdx b && a.2 != b.2).map fun b =>
      witTriple a b

private def eqT (x y : ℤ × ℤ × ℤ) : Bool :=
  x.1 * y.2.2 == y.1 * x.2.2 && x.2.1 * y.2.2 == y.2.1 * x.2.2

private def ltT (x y : ℤ × ℤ × ℤ) : Bool :=
  x.1 * y.2.2 < y.1 * x.2.2 || (x.1 * y.2.2 == y.1 * x.2.2 && x.2.1 * y.2.2 < y.2.1 * x.2.2)

private def leT (x y : ℤ × ℤ × ℤ) : Bool :=
  eqT x y || ltT x y

private def mergeCons (x : ℤ × ℤ × ℤ) (xs' : List (ℤ × ℤ × ℤ))
    (merge_xs' : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)) :
    List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)
  | [] => x :: xs'
  | y :: ys' =>
    if leT x y then x :: merge_xs' (y :: ys') else y :: mergeCons x xs' merge_xs' ys'

private def mergeT : List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ) → List (ℤ × ℤ × ℤ)
  | [], ys => ys
  | x :: xs', ys => mergeCons x xs' (mergeT xs') ys

private def mergePairsT : List (List (ℤ × ℤ × ℤ)) → List (List (ℤ × ℤ × ℤ))
  | a :: b :: rest => mergeT a b :: mergePairsT rest
  | l => l

private def mergeSortT (l : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  (Nat.repeat mergePairsT 8 (l.map fun x => [x])).headD []

private def dedupSortedT (l : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  l.foldl (fun acc x =>
    match acc with
    | [] => [x]
    | y :: _ => if eqT x y then acc else x :: acc) []

private def witTListFilter (p : ℤ × ℤ × ℤ → Bool) : List (ℤ × ℤ × ℤ) :=
  S_list.flatMap fun a =>
    ((S_list.filter fun b => tripleIdx a < tripleIdx b && a.2 != b.2).map fun b =>
      witTriple a b).filter p

private def res0 : List (ℤ × ℤ × ℤ) :=
  dedupSortedT (mergeSortT (witTListFilter fun t => t.1 < 0))

private def res1 : List (ℤ × ℤ × ℤ) :=
  dedupSortedT (mergeSortT (witTListFilter fun t => 0 ≤ t.1 && t.1 < 5 * t.2.2))

private def res2 : List (ℤ × ℤ × ℤ) :=
  dedupSortedT (mergeSortT (witTListFilter fun t => 5 * t.2.2 ≤ t.1 && t.1 < 20 * t.2.2))

private def res3 : List (ℤ × ℤ × ℤ) :=
  dedupSortedT (mergeSortT (witTListFilter fun t => 20 * t.2.2 ≤ t.1 && t.1 < 100 * t.2.2))

private def res4 : List (ℤ × ℤ × ℤ) :=
  dedupSortedT (mergeSortT (witTListFilter fun t => 100 * t.2.2 ≤ t.1))

private def resWitT : List (ℤ × ℤ × ℤ) :=
  res4 ++ res3 ++ res2 ++ res1 ++ res0

private lemma res0_len : res0.length = 109 := by decide
private lemma res1_len : res1.length = 8 := by decide
private lemma res2_len : res2.length = 25 := by decide
private lemma res3_len : res3.length = 63 := by decide
private lemma res4_len : res4.length = 110 := by decide

private lemma res0_chain : res0.IsChain (fun x y => ltT y x = true) := by decide
private lemma res1_chain : res1.IsChain (fun x y => ltT y x = true) := by decide
private lemma res2_chain : res2.IsChain (fun x y => ltT y x = true) := by decide
private lemma res3_chain : res3.IsChain (fun x y => ltT y x = true) := by decide
private lemma res4_chain : res4.IsChain (fun x y => ltT y x = true) := by decide

private lemma res0_pos : (res0.all fun t => decide (0 < t.2.2)) = true := by decide
private lemma res1_pos : (res1.all fun t => decide (0 < t.2.2)) = true := by decide
private lemma res2_pos : (res2.all fun t => decide (0 < t.2.2)) = true := by decide
private lemma res3_pos : (res3.all fun t => decide (0 < t.2.2)) = true := by decide
private lemma res4_pos : (res4.all fun t => decide (0 < t.2.2)) = true := by decide

private lemma res_boundary_lt :
    (match res1.getLast?, res0.head? with | some a, some b => ltT b a | _, _ => false) = true ∧
    (match res2.getLast?, res1.head? with | some a, some b => ltT b a | _, _ => false) = true ∧
    (match res3.getLast?, res2.head? with | some a, some b => ltT b a | _, _ => false) = true ∧
    (match res4.getLast?, res3.head? with | some a, some b => ltT b a | _, _ => false) = true := by
  decide

private lemma mem_mergeT (z : ℤ × ℤ × ℤ) :
    ∀ xs ys : List (ℤ × ℤ × ℤ), z ∈ mergeT xs ys → z ∈ xs ∨ z ∈ ys := by
  intro xs
  induction xs with
  | nil => intro ys h; exact Or.inr h
  | cons x xs' ih =>
    intro ys h
    simp only [mergeT] at h
    induction ys with
    | nil =>
      simp only [mergeCons, List.mem_cons] at h
      exact Or.inl (List.mem_cons.mpr h)
    | cons y ys' ihy =>
      simp only [mergeCons] at h
      split_ifs at h
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inl (List.mem_cons_self ..)
        · rcases ih (y :: ys') h with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem x h1)
          · exact Or.inr h2
      · simp only [List.mem_cons] at h
        rcases h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · rcases ihy h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem y h2)

private lemma mem_mergePairsT (z : ℤ × ℤ × ℤ) :
    ∀ ls : List (List (ℤ × ℤ × ℤ)), (∃ a ∈ mergePairsT ls, z ∈ a) → ∃ a ∈ ls, z ∈ a := by
  intro ls h
  induction ls using mergePairsT.induct with
  | case1 a b rest ih =>
    simp only [mergePairsT, List.mem_cons] at h
    rcases h with ⟨c, rfl | hc, hzc⟩
    · rcases mem_mergeT z a b hzc with ha | hb
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), hb⟩
    · rcases ih ⟨c, hc, hzc⟩ with ⟨d, hd, hzd⟩
      exact ⟨d, List.mem_cons_of_mem a (List.mem_cons_of_mem b hd), hzd⟩
  | case2 l hnot =>
    simpa [mergePairsT] using h

private lemma mem_mergeSortT {z : ℤ × ℤ × ℤ} {l : List (ℤ × ℤ × ℤ)}
    (hz : z ∈ mergeSortT l) : z ∈ l := by
  have h1 : ∃ a ∈ Nat.repeat mergePairsT 8 (l.map fun x => [x]), z ∈ a := by
    cases h : Nat.repeat mergePairsT 8 (l.map fun x => [x]) with
    | nil => simp [mergeSortT, h] at hz
    | cons a as =>
      simp only [mergeSortT, h, List.headD_cons] at hz
      exact ⟨a, List.mem_cons_self .., hz⟩
  have h2 : ∀ n (ls : List (List (ℤ × ℤ × ℤ))),
      (∃ a ∈ Nat.repeat mergePairsT n ls, z ∈ a) → ∃ a ∈ ls, z ∈ a := by
    intro n
    induction n with
    | zero => intro ls h; exact h
    | succ n ih =>
      intro ls h
      simp only [Nat.repeat] at h
      exact ih ls (mem_mergePairsT z _ h)
  rcases h2 8 (l.map fun x => [x]) h1 with ⟨a, ha, hza⟩
  simp only [List.mem_map] at ha
  rcases ha with ⟨x, hx, rfl⟩
  simp only [List.mem_singleton] at hza
  rwa [hza]

private lemma mem_dedupSortedT {z : ℤ × ℤ × ℤ} :
    ∀ l acc : List (ℤ × ℤ × ℤ),
      z ∈ l.foldl (fun acc x =>
        match acc with
        | [] => [x]
        | y :: _ => if eqT x y then acc else x :: acc) acc →
      z ∈ acc ∨ z ∈ l := by
  intro l
  induction l with
  | nil => intro acc h; exact Or.inl h
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h2
    · cases acc with
      | nil =>
        simp only [List.mem_singleton] at h1
        exact Or.inr (h1 ▸ List.mem_cons_self ..)
      | cons y ys =>
        dsimp only at h1
        split_ifs at h1
        · exact Or.inl h1
        · simp only [List.mem_cons] at h1
          rcases h1 with rfl | h1
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl (List.mem_cons.mpr h1)
    · exact Or.inr (List.mem_cons_of_mem x h2)

private lemma mem_witTListFilter {t : ℤ × ℤ × ℤ} {p : ℤ × ℤ × ℤ → Bool}
    (ht : t ∈ witTListFilter p) : t ∈ witTList := by
  simp only [witTListFilter, witTList, List.mem_flatMap, List.mem_filter, List.mem_map] at ht ⊢
  rcases ht with ⟨a, ha, ⟨b, hb, rfl⟩, hpt⟩
  exact ⟨a, ha, b, hb, rfl⟩

private lemma res_sub_witTList {t : ℤ × ℤ × ℤ} {p : ℤ × ℤ × ℤ → Bool}
    (ht : t ∈ dedupSortedT (mergeSortT (witTListFilter p))) : t ∈ witTList := by
  rcases mem_dedupSortedT _ [] ht with h1 | h2
  · simp at h1
  · exact mem_witTListFilter (mem_mergeSortT h2)

private lemma resWitT_sub_witTList {t : ℤ × ℤ × ℤ} (ht : t ∈ resWitT) : t ∈ witTList := by
  simp only [resWitT, List.mem_append] at ht
  rcases ht with (((h4 | h3) | h2) | h1) | h0
  · exact res_sub_witTList h4
  · exact res_sub_witTList h3
  · exact res_sub_witTList h2
  · exact res_sub_witTList h1
  · exact res_sub_witTList h0

private noncomputable def toPlane (t : ℤ × ℤ × ℤ) : Plane :=
  point ((t.1 : ℝ) / (t.2.2 : ℝ)) ((t.2.1 : ℝ) / (t.2.2 : ℝ))

private lemma toPlane_witTriple {a b : Fin 5 × Fin 5 × Fin 5}
    (ha : a ∈ S_fin) (hb : b ∈ S_fin) (hne : a.2 ≠ b.2) :
    toPlane (witTriple a b) = intersect witP a b := by
  have hint : intersects witP a b := intersects_of_config witP_config ha hb hne
  have hdet_eq : normal witP a 0 * normal witP b 1 - normal witP a 1 * normal witP b 0 =
      (witDet a b : ℝ) := by
    simp only [normal, witP, witDet, witNormal0, witNormal1, PiLp.sub_apply, point_zero,
      point_one]
    push_cast
    ring
  have hdet_ne : (witDet a b : ℝ) ≠ 0 := by
    rw [← hdet_eq]
    exact hint
  have hnx : lineConst witP a * normal witP b 1 - normal witP a 1 * lineConst witP b =
      (witNumX a b : ℝ) := by
    simp only [lineConst, dot, normal, witP, witNumX, witLineConst, witNormal0, witNormal1,
      PiLp.sub_apply, point_zero, point_one]
    push_cast
    ring
  have hny : normal witP a 0 * lineConst witP b - lineConst witP a * normal witP b 0 =
      (witNumY a b : ℝ) := by
    simp only [lineConst, dot, normal, witP, witNumY, witLineConst, witNormal0, witNormal1,
      PiLp.sub_apply, point_zero, point_one]
    push_cast
    ring
  apply plane_ext
  · simp only [toPlane, intersect, point_zero, hdet_eq, hnx, witTriple]
    split_ifs
    · push_cast; rw [neg_div_neg_eq]
    · rfl
  · simp only [toPlane, intersect, point_one, hdet_eq, hny, witTriple]
    split_ifs
    · push_cast; rw [neg_div_neg_eq]
    · rfl

set_option maxRecDepth 2048 in
private lemma resWitT_mem_intersectionFinset {t : ℤ × ℤ × ℤ} (ht : t ∈ resWitT) :
    toPlane t ∈ intersectionFinset witP := by
  have hmem := resWitT_sub_witTList ht
  simp only [witTList, List.mem_flatMap, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨a, ha, b, ⟨hb, hcond⟩, ht_eq⟩
  rw [← ht_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
  have ha' : a ∈ S_fin := mem_S_list_iff.mp ha
  have hb' : b ∈ S_fin := mem_S_list_iff.mp hb
  rw [toPlane_witTriple ha' hb' hcond.2]
  have ha0 : isPerpIndex a := by
    have := (Finset.mem_filter.mp ha').2
    exact (isPerpBool_iff a).mp this
  have hb0 : isPerpIndex b := by
    have := (Finset.mem_filter.mp hb').2
    exact (isPerpBool_iff b).mp this
  have hne : a ≠ b := fun h => by subst h; exact lt_irrefl _ hcond.1
  have hint : intersects witP a b := intersects_of_config witP_config ha' hb' hcond.2
  rw [mem_intersectionFinset]
  exact ⟨a, b, ha0, hb0, hne, hint, rfl⟩

private lemma isChain_append_match {α : Type} {R : α → α → Prop} {l₁ l₂ : List α}
    (h1 : l₁.IsChain R) (h2 : l₂.IsChain R)
    (hbd : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) :
    (l₁ ++ l₂).IsChain R :=
  h1.append h2 hbd

private lemma resWitT_chain : resWitT.IsChain (fun x y => ltT y x = true) := by
  have hbd := res_boundary_lt
  have mk_bd : ∀ {l₁ l₂ : List (ℤ × ℤ × ℤ)},
      (match l₁.getLast?, l₂.head? with | some a, some b => ltT b a | _, _ => false) = true →
      ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, ltT y x = true := by
    intro l₁ l₂ hm x hx y hy
    simp only [Option.mem_def] at hx hy
    rw [hx, hy] at hm
    exact hm
  have hne3 : res3 ≠ [] := by intro h; have := res3_len; simp [h] at this
  have hne2 : res2 ≠ [] := by intro h; have := res2_len; simp [h] at this
  have hne1 : res1 ≠ [] := by intro h; have := res1_len; simp [h] at this
  refine isChain_append_match (isChain_append_match (isChain_append_match
    (isChain_append_match res4_chain res3_chain (mk_bd hbd.2.2.2))
    res2_chain ?_) res1_chain ?_) res0_chain ?_
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hne3] at hx
    exact mk_bd hbd.2.2.1 x hx y hy
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hne2] at hx
    exact mk_bd hbd.2.1 x hx y hy
  · intro x hx y hy
    rw [List.getLast?_append_of_ne_nil _ hne1] at hx
    exact mk_bd hbd.1 x hx y hy

private lemma resWitT_pos {t : ℤ × ℤ × ℤ} (ht : t ∈ resWitT) : 0 < t.2.2 := by
  simp only [resWitT, List.mem_append] at ht
  rcases ht with (((h | h) | h) | h) | h
  · simpa using List.all_eq_true.mp res4_pos t h
  · simpa using List.all_eq_true.mp res3_pos t h
  · simpa using List.all_eq_true.mp res2_pos t h
  · simpa using List.all_eq_true.mp res1_pos t h
  · simpa using List.all_eq_true.mp res0_pos t h

private def ltPlane (p q : Plane) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

private lemma ltPlane_trans {a b c : Plane} : ltPlane a b → ltPlane b c → ltPlane a c := by
  rintro (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, lt_trans h1' h2'⟩

private lemma ltPlane_of_ltT {x y : ℤ × ℤ × ℤ} (hx : 0 < x.2.2) (hy : 0 < y.2.2)
    (hlt : ltT y x = true) : ltPlane (toPlane y) (toPlane x) := by
  have hx' : (0 : ℝ) < (x.2.2 : ℝ) := Int.cast_pos.mpr hx
  have hy' : (0 : ℝ) < (y.2.2 : ℝ) := Int.cast_pos.mpr hy
  simp only [ltT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlt
  simp only [ltPlane, toPlane, point_zero, point_one]
  rcases hlt with h1 | ⟨h1, h2⟩
  · left
    rw [div_lt_div_iff₀ hy' hx']
    exact_mod_cast h1
  · right
    refine ⟨?_, ?_⟩
    · rw [div_eq_div_iff hy'.ne' hx'.ne']
      exact_mod_cast h1
    · rw [div_lt_div_iff₀ hy' hx']
      exact_mod_cast h2

private lemma resWitT_map_nodup : (resWitT.map toPlane).Nodup := by
  have hchain : (resWitT.map toPlane).IsChain (fun p q => ltPlane q p) := by
    have h := resWitT_chain
    have hpos : ∀ t ∈ resWitT, 0 < t.2.2 := fun t ht => resWitT_pos ht
    clear hpos
    -- Prove by induction on resWitT using a generalized helper
    have aux : ∀ l : List (ℤ × ℤ × ℤ),
        l.IsChain (fun x y => ltT y x = true) →
        (∀ t ∈ l, 0 < t.2.2) →
        (l.map toPlane).IsChain (fun p q => ltPlane q p) := by
      intro l hl hpl
      induction hl with
      | nil => exact List.IsChain.nil
      | singleton a => exact List.IsChain.singleton _
      | @cons_cons a b l hab hbl ih =>
        refine List.IsChain.cons_cons ?_ (ih (fun t ht => hpl t (List.mem_cons_of_mem a ht)))
        exact ltPlane_of_ltT (hpl a (List.mem_cons_self ..))
          (hpl b (List.mem_cons_of_mem a (List.mem_cons_self ..))) hab
    exact aux resWitT resWitT_chain (fun t ht => resWitT_pos ht)
  have : Trans (fun p q => ltPlane q p) (fun p q => ltPlane q p) (fun p q => ltPlane q p) :=
    ⟨fun h1 h2 => ltPlane_trans h2 h1⟩
  have hpair : (resWitT.map toPlane).Pairwise (fun p q => ltPlane q p) :=
    hchain.pairwise
  refine hpair.imp ?_
  intro p q hlt heq
  subst heq
  rcases hlt with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

set_option maxRecDepth 2048 in
private lemma witP_card : (intersectionFinset witP).card = 315 := by
  apply le_antisymm (upper_bound witP witP_config)
  have hlen : (resWitT.map toPlane).length = 315 := by
    rw [List.length_map]
    simp only [resWitT, List.length_append, res4_len, res3_len, res2_len, res1_len, res0_len]
  have hsub : (resWitT.map toPlane).toFinset ⊆ intersectionFinset witP := by
    intro X hX
    simp only [List.mem_toFinset, List.mem_map] at hX
    rcases hX with ⟨t, ht, hX_eq⟩
    rw [← hX_eq]
    exact resWitT_mem_intersectionFinset ht
  calc 315 = (resWitT.map toPlane).length := hlen.symm
    _ = (resWitT.map toPlane).toFinset.card :=
      (List.toFinset_card_of_nodup resWitT_map_nodup).symm
    _ ≤ (intersectionFinset witP).card := Finset.card_le_card hsub

/-- Complete proof of IMO 1964 Problem 5. -/
public theorem imo_1964_p5 : statement :=
  ⟨upper_bound, ⟨witP, witP_config, witP_card⟩⟩

end Imo1964P5
