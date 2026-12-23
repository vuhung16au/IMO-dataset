/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2006/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2006P2` -> `Imo2006P2`; `public theorem main`
-> `public theorem imo_2006_p2`; this provenance header added.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

namespace Imo2006P2

/-- A pair of vertices is good when its endpoints have different parities.
For the regular `2006`-gon this is equivalent to the endpoints dividing the
boundary into two parts each composed of an odd number of sides. A boundary
side has endpoints of different parity, so sides are good as in the statement. -/
@[expose] public def good (u v : Fin 2006) : Prop :=
  (u.val + v.val) % 2 = 1

/-- Two chords `p = (a,b)` and `q = (c,d)`, written with `a < b` and `c < d`,
cross in the interior when their endpoints interlace strictly. -/
@[expose] public def crosses (p q : Fin 2006 × Fin 2006) : Prop :=
  (p.1.val < q.1.val ∧ q.1.val < p.2.val ∧ p.2.val < q.2.val) ∨
    (q.1.val < p.1.val ∧ p.1.val < q.2.val ∧ q.2.val < p.2.val)

/-- `p` represents a genuine diagonal of the `2006`-gon in canonical order:
its endpoints are distinct and not cyclically adjacent. -/
@[expose] public def isDiagonal (p : Fin 2006 × Fin 2006) : Prop :=
  p.1.val < p.2.val ∧
    p.2.val ≠ p.1.val + 1 ∧
    ¬ (p.1.val = 0 ∧ p.2.val = 2005)

/-- A dissection of the regular `2006`-gon into triangles by `2003` diagonals,
no two of which have a common interior point. Since the vertices are in convex
position, any `2003 = 2006 - 3` pairwise non-crossing diagonals form a
triangulation. -/
@[expose] public def triangulation
    (D : Finset (Fin 2006 × Fin 2006)) : Prop :=
  D.card = 2003 ∧
    (∀ p ∈ D, isDiagonal p) ∧
    (∀ p ∈ D, ∀ q ∈ D, p ≠ q → ¬ crosses p q)

/-- In a sorted triple `u < v < w`, the edge between two vertices is either a
boundary side or a diagonal present in `D`. -/
@[expose] public def link (D : Finset (Fin 2006 × Fin 2006))
    (u v : Fin 2006) : Prop :=
  u.val < v.val ∧
    (v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val = 2005) ∨ (u, v) ∈ D)

/-- A face of the dissection: a sorted triple all of whose three edges are
present. For a triangulation of a convex polygon these are exactly the
triangles of the dissection. -/
@[expose] public def isFace (D : Finset (Fin 2006 × Fin 2006))
    (u v w : Fin 2006) : Prop :=
  u.val < v.val ∧ v.val < w.val ∧
    link D u v ∧ link D v w ∧ link D u w

/-- In the sorted triple `u < v < w`, the triangle is isosceles iff two of the
three cyclic gaps `v-u`, `w-v`, `2006-w+u` are equal. This is equivalent to
two chord lengths being equal, because the three gaps are positive and sum to
`2006`. -/
@[expose] public def isoscelesSorted (u v w : Fin 2006) : Prop :=
  let d₁ := v.val - u.val
  let d₂ := w.val - v.val
  let d₃ := 2006 - w.val + u.val
  d₁ = d₂ ∨ d₂ = d₃ ∨ d₃ = d₁

/-- Exactly two of the three sides `uv`, `vw`, `uw` are good. -/
@[expose] public def twoGoodSides (u v w : Fin 2006) : Prop :=
  (good u v ∧ good v w ∧ ¬ good u w) ∨
    (good u v ∧ good u w ∧ ¬ good v w) ∨
    (good v w ∧ good u w ∧ ¬ good u v)

/-- A triangle of the dissection is special when it is isosceles and has two
good sides. -/
@[expose] public def special (D : Finset (Fin 2006 × Fin 2006))
    (u v w : Fin 2006) : Prop :=
  isFace D u v w ∧ isoscelesSorted u v w ∧ twoGoodSides u v w

/-- The number of special triangles in the dissection `D`. -/
@[expose] public noncomputable def specialCount
    (D : Finset (Fin 2006 × Fin 2006)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 2006 × Fin 2006 × Fin 2006)).filter
    (fun t => special D t.1 t.2.1 t.2.2)).card

/-- Complete statement of IMO 2006 Problem 2. The maximum possible number of
isosceles triangles having two good sides in a triangulation of the regular
`2006`-gon is `1003`: some triangulation attains `1003`, and every
triangulation has at most `1003` such triangles. -/
@[expose] public noncomputable def statement : Prop :=
  (∃ D : Finset (Fin 2006 × Fin 2006),
      triangulation D ∧ specialCount D = 1003) ∧
    (∀ D : Finset (Fin 2006 × Fin 2006),
      triangulation D → specialCount D ≤ 1003)

private def earDiag (k : Fin 1002) : Fin 2006 × Fin 2006 :=
  (⟨2 * k.val, by omega⟩, ⟨2 * k.val + 2, by omega⟩)

private def fanDiag (k : Fin 1001) : Fin 2006 × Fin 2006 :=
  (⟨0, by omega⟩, ⟨2 * k.val + 4, by omega⟩)

private def D0 : Finset (Fin 2006 × Fin 2006) :=
  (Finset.univ.image earDiag) ∪ (Finset.univ.image fanDiag)

private lemma earDiag_inj : Function.Injective earDiag := by
  intro a b h
  simp only [earDiag, Prod.mk.injEq, Fin.ext_iff] at h
  ext
  omega

private lemma fanDiag_inj : Function.Injective fanDiag := by
  intro a b h
  simp only [fanDiag, Prod.mk.injEq, Fin.ext_iff] at h
  ext
  omega

private lemma D0_disjoint :
    Disjoint (Finset.univ.image earDiag) (Finset.univ.image fanDiag) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
  rcases hp1 with ⟨a, rfl⟩
  rcases hp2 with ⟨b, h⟩
  simp only [earDiag, fanDiag, Prod.mk.injEq, Fin.ext_iff] at h
  omega

private lemma D0_triangulation : triangulation D0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [D0, Finset.card_union_of_disjoint D0_disjoint,
      Finset.card_image_of_injective _ earDiag_inj,
      Finset.card_image_of_injective _ fanDiag_inj,
      Finset.card_fin, Finset.card_fin]
  · intro p hp
    simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [isDiagonal, earDiag, fanDiag] <;> omega
  · intro p hp q hq hpq
    simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hq with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [crosses, earDiag, fanDiag] <;> omega

private def specTriple (k : Fin 1002) : Fin 2006 × Fin 2006 × Fin 2006 :=
  (⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩, ⟨2 * k.val + 2, by omega⟩)

private def specExtra : Fin 2006 × Fin 2006 × Fin 2006 :=
  (⟨0, by omega⟩, ⟨2004, by omega⟩, ⟨2005, by omega⟩)

private def specTriples0 : Finset (Fin 2006 × Fin 2006 × Fin 2006) :=
  insert specExtra (Finset.univ.image specTriple)

private lemma specTriple_inj : Function.Injective specTriple := by
  intro a b h
  simp only [specTriple, Prod.mk.injEq, Fin.ext_iff] at h
  ext
  omega

private lemma link_D0_odd_left {x y : Fin 2006} (h : link D0 x y) (hx : x.val % 2 = 1) :
    y.val = x.val + 1 := by
  rcases h with ⟨hxy, h1 | ⟨h0, _⟩ | hmem⟩
  · exact h1
  · omega
  · simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      simp only [earDiag, fanDiag, Prod.mk.injEq, Fin.ext_iff] at hk <;> omega

private lemma link_D0_odd_right {x y : Fin 2006} (h : link D0 x y) (hy : y.val % 2 = 1) :
    y.val = x.val + 1 ∨ (x.val = 0 ∧ y.val = 2005) := by
  rcases h with ⟨hxy, h1 | ⟨h0, h2005⟩ | hmem⟩
  · left; exact h1
  · right; exact ⟨h0, h2005⟩
  · simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
      simp only [earDiag, fanDiag, Prod.mk.injEq, Fin.ext_iff] at hk <;> omega

private lemma D0_specialCount : specialCount D0 = 1003 := by
  classical
  have hfilter :
      (Finset.univ : Finset (Fin 2006 × Fin 2006 × Fin 2006)).filter
        (fun t => special D0 t.1 t.2.1 t.2.2) = specTriples0 := by
    ext ⟨u, v, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, specTriples0,
      Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
      by_cases hu : u.val % 2 = 1
      · have h1 := link_D0_odd_left luv hu
        have h2 := link_D0_odd_left luw hu
        omega
      · by_cases hv : v.val % 2 = 1
        · have h1 := link_D0_odd_right luv hv
          have h2 := link_D0_odd_left lvw hv
          rcases h1 with h1 | ⟨_, hv2005⟩
          · right
            refine ⟨⟨u.val / 2, by omega⟩, ?_⟩
            simp only [specTriple, Prod.mk.injEq, Fin.ext_iff]
            omega
          · omega
        · by_cases hw : w.val % 2 = 1
          · have h1 := link_D0_odd_right lvw hw
            have h2 := link_D0_odd_right luw hw
            rcases h1 with h1 | ⟨hv0, _⟩
            · rcases h2 with h2 | ⟨hu0, hw2005⟩
              · omega
              · left
                simp only [specExtra, Prod.mk.injEq, Fin.ext_iff]
                omega
            · omega
          · simp only [twoGoodSides, good] at hgood
            omega
    · rintro (h | ⟨k, h⟩)
      · simp only [specExtra, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨⟨by decide, by decide, ?_, ⟨by decide, Or.inl rfl⟩, ?_⟩, ?_, ?_⟩
        · refine ⟨by decide, Or.inr (Or.inr ?_)⟩
          simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          right
          refine ⟨⟨1000, by omega⟩, ?_⟩
          simp [fanDiag]
        · refine ⟨by decide, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · simp [isoscelesSorted]
        · simp [twoGoodSides, good]
      · simp only [specTriple, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        refine ⟨⟨by dsimp; omega, by dsimp; omega, ?_, ?_, ?_⟩, ?_, ?_⟩
        · refine ⟨by dsimp; omega, Or.inl rfl⟩
        · refine ⟨by dsimp; omega, Or.inl rfl⟩
        · refine ⟨by dsimp; omega, Or.inr (Or.inr ?_)⟩
          simp only [D0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          left
          exact ⟨k, rfl⟩
        · simp [isoscelesSorted]
        · simp [twoGoodSides, good]
          omega
  rw [specialCount]
  have hcard := congrArg Finset.card hfilter
  have hspec : specTriples0.card = 1003 := by
    rw [specTriples0, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective _ specTriple_inj, Finset.card_fin]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k hk
      simp only [specTriple, specExtra, Prod.mk.injEq, Fin.ext_iff] at hk
      omega
  simpa only [hspec] using hcard

/-! ### Cyclic Shift Invariance -/

private def rot1 (x : Fin 2006) : Fin 2006 :=
  ⟨(x.val + 1) % 2006, Nat.mod_lt _ (by omega)⟩

private def rot1Inv (x : Fin 2006) : Fin 2006 :=
  ⟨(x.val + 2005) % 2006, Nat.mod_lt _ (by omega)⟩

private lemma rot1Inv_rot1 (x : Fin 2006) : rot1Inv (rot1 x) = x := by
  ext; simp only [rot1, rot1Inv]; omega

private lemma rot1_rot1Inv (x : Fin 2006) : rot1 (rot1Inv x) = x := by
  ext; simp only [rot1, rot1Inv]; omega

private lemma rot1_inj : Function.Injective rot1 := by
  intro x y h
  have := congrArg rot1Inv h
  simpa only [rot1Inv_rot1] using this

private def rot1Pair (p : Fin 2006 × Fin 2006) : Fin 2006 × Fin 2006 :=
  if p.2.val = 2005 then (⟨0, by omega⟩, rot1 p.1) else (rot1 p.1, rot1 p.2)

private lemma rot1Pair_lt {p : Fin 2006 × Fin 2006} (hp : p.1.val < p.2.val) :
    (rot1Pair p).1.val < (rot1Pair p).2.val := by
  simp only [rot1Pair, rot1]
  split_ifs <;> dsimp <;> omega

private lemma rot1Pair_injOn :
    Set.InjOn rot1Pair {p : Fin 2006 × Fin 2006 | p.1.val < p.2.val} := by
  intro p hp q hq heq
  change p.1.val < p.2.val at hp
  change q.1.val < q.2.val at hq
  simp only [rot1Pair] at heq
  split_ifs at heq with hp2 hq2
  · have h1 := rot1_inj (Prod.mk.inj heq).2
    ext <;> simp_all [Fin.ext_iff]
  · exfalso
    have h0 := congrArg Fin.val (Prod.mk.inj heq).1
    simp only [rot1] at h0; omega
  · exfalso
    have h0 := congrArg Fin.val (Prod.mk.inj heq).1
    simp only [rot1] at h0; omega
  · have ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext (rot1_inj h1) (rot1_inj h2)

private lemma rot1Pair_isDiagonal {p : Fin 2006 × Fin 2006} (hp : isDiagonal p) :
    isDiagonal (rot1Pair p) := by
  rcases hp with ⟨h1, h2, h3⟩
  simp only [isDiagonal, rot1Pair, rot1]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

private lemma rot1Pair_crosses {p q : Fin 2006 × Fin 2006}
    (hp : p.1.val < p.2.val) (hq : q.1.val < q.2.val) :
    crosses (rot1Pair p) (rot1Pair q) ↔ crosses p q := by
  simp only [crosses, rot1Pair, rot1]
  split_ifs <;> dsimp only <;> omega

private lemma rot1_good (u v : Fin 2006) : good (rot1 u) (rot1 v) ↔ good u v := by
  simp only [good, rot1]; omega

private def rot1Set (D : Finset (Fin 2006 × Fin 2006)) : Finset (Fin 2006 × Fin 2006) :=
  D.image rot1Pair

private lemma rot1Set_triangulation {D : Finset (Fin 2006 × Fin 2006)}
    (hD : triangulation D) : triangulation (rot1Set D) := by
  rcases hD with ⟨hcard, hdiag, hcross⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [rot1Set, Finset.card_image_of_injOn]
    · exact hcard
    · intro p hp q hq
      exact rot1Pair_injOn (hdiag p hp).1 (hdiag q hq).1
  · intro p' hp'
    simp only [rot1Set, Finset.mem_image] at hp'
    rcases hp' with ⟨p, hp, rfl⟩
    exact rot1Pair_isDiagonal (hdiag p hp)
  · intro p' hp' q' hq' hpq'
    simp only [rot1Set, Finset.mem_image] at hp' hq'
    rcases hp' with ⟨p, hp, rfl⟩
    rcases hq' with ⟨q, hq, rfl⟩
    have hpq : p ≠ q := fun h => hpq' (congrArg rot1Pair h)
    rw [rot1Pair_crosses (hdiag p hp).1 (hdiag q hq).1]
    exact hcross p hp q hq hpq

private lemma link_rot1Set_of_lt {D : Finset (Fin 2006 × Fin 2006)}
    {x y : Fin 2006} (h : link D x y) (hy : y.val ≠ 2005) :
    link (rot1Set D) (rot1 x) (rot1 y) := by
  rcases h with ⟨hxy, h1 | ⟨hx0, hy2005⟩ | hmem⟩
  · refine ⟨?_, Or.inl ?_⟩ <;> simp only [rot1] <;> omega
  · omega
  · refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · simp only [rot1]; omega
    · simp only [rot1Set, Finset.mem_image]
      refine ⟨(x, y), hmem, ?_⟩
      simp [rot1Pair, hy]

private lemma link_rot1Set_of_eq2005 {D : Finset (Fin 2006 × Fin 2006)}
    {x y : Fin 2006} (h : link D x y) (hy : y.val = 2005) :
    link (rot1Set D) (rot1 y) (rot1 x) := by
  rcases h with ⟨hxy, h1 | ⟨hx0, _⟩ | hmem⟩
  · refine ⟨?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [rot1] <;> omega
  · refine ⟨?_, Or.inl ?_⟩ <;> simp only [rot1] <;> omega
  · refine ⟨?_, Or.inr (Or.inr ?_)⟩
    · simp only [rot1]; omega
    · simp only [rot1Set, Finset.mem_image]
      refine ⟨(x, y), hmem, ?_⟩
      simp only [rot1Pair, hy, ↓reduceIte]
      ext <;> simp [rot1, hy]

private lemma link_of_rot1Set_of_ne0 {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) {u v : Fin 2006}
    (h : link (rot1Set D) u v) (hu : u.val ≠ 0) :
    link D (rot1Inv u) (rot1Inv v) := by
  rcases h with ⟨huv, h1 | ⟨hu0, _⟩ | hmem⟩
  · refine ⟨?_, Or.inl ?_⟩ <;> simp only [rot1Inv] <;> omega
  · omega
  · simp only [rot1Set, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
    have hlt := hD (a, b) hab
    simp only [rot1Pair] at heq
    split_ifs at heq with hb
    · exfalso; have h0 := congrArg Fin.val (Prod.mk.inj heq).1; dsimp at h0; omega
    · have ⟨h1, h2⟩ := Prod.mk.inj heq
      have ha : rot1Inv u = a := by rw [← h1, rot1Inv_rot1]
      have hb' : rot1Inv v = b := by rw [← h2, rot1Inv_rot1]
      rw [ha, hb']
      exact ⟨hlt, Or.inr (Or.inr hab)⟩

private lemma link_of_rot1Set_of_eq0 {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) {u v : Fin 2006}
    (h : link (rot1Set D) u v) (hu : u.val = 0) :
    link D (rot1Inv v) (rot1Inv u) := by
  rcases h with ⟨huv, h1 | ⟨_, hv2005⟩ | hmem⟩
  · refine ⟨?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩ <;> simp only [rot1Inv] <;> omega
  · refine ⟨?_, Or.inl ?_⟩ <;> simp only [rot1Inv] <;> omega
  · simp only [rot1Set, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨a, b⟩, hab, heq⟩
    have hlt := hD (a, b) hab
    dsimp only at hlt
    simp only [rot1Pair] at heq
    split_ifs at heq with hb
    · have h2 := (Prod.mk.inj heq).2
      have ha : rot1Inv v = a := by rw [← h2, rot1Inv_rot1]
      have hb' : rot1Inv u = b := by
        ext; simp only [rot1Inv]; omega
      rw [ha, hb']
      exact ⟨hlt, Or.inr (Or.inr hab)⟩
    · exfalso
      have h1 := congrArg Fin.val (Prod.mk.inj heq).1
      simp only [rot1] at h1; omega

private def rot1Triple (t : Fin 2006 × Fin 2006 × Fin 2006) :
    Fin 2006 × Fin 2006 × Fin 2006 :=
  if t.2.2.val = 2005 then (rot1 t.2.2, rot1 t.1, rot1 t.2.1)
  else (rot1 t.1, rot1 t.2.1, rot1 t.2.2)

private lemma special_rot1Triple {D : Finset (Fin 2006 × Fin 2006)}
    {t : Fin 2006 × Fin 2006 × Fin 2006} (ht : special D t.1 t.2.1 t.2.2) :
    special (rot1Set D) (rot1Triple t).1 (rot1Triple t).2.1 (rot1Triple t).2.2 := by
  rcases t with ⟨u, v, w⟩
  rcases ht with ⟨⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
  dsimp only at huv hvw luv lvw luw hiso hgood
  simp only [rot1Triple]
  split_ifs with hw
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [rot1]; omega
    · simp only [rot1]; omega
    · exact link_rot1Set_of_eq2005 luw hw
    · exact link_rot1Set_of_lt luv (by omega)
    · exact link_rot1Set_of_eq2005 lvw hw
    · simp only [isoscelesSorted, rot1] at hiso ⊢; omega
    · simp only [twoGoodSides, rot1_good] at hgood ⊢
      have hg1 : good w u ↔ good u w := by simp [good, Nat.add_comm]
      have hg2 : good w v ↔ good v w := by simp [good, Nat.add_comm]
      rw [hg1, hg2]; tauto
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp only [rot1]; omega
    · simp only [rot1]; omega
    · exact link_rot1Set_of_lt luv (by omega)
    · exact link_rot1Set_of_lt lvw (by omega)
    · exact link_rot1Set_of_lt luw (by omega)
    · simp only [isoscelesSorted, rot1] at hiso ⊢; omega
    · simp only [twoGoodSides, rot1_good] at hgood ⊢; exact hgood

private lemma special_rot1Set_surj {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) {u v w : Fin 2006}
    (hmem : special (rot1Set D) u v w) :
    ∃ t, special D t.1 t.2.1 t.2.2 ∧ rot1Triple t = (u, v, w) := by
  rcases hmem with ⟨⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
  by_cases hu0 : u.val = 0
  · refine ⟨(rot1Inv v, rot1Inv w, rot1Inv u), ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [rot1Inv]; omega
      · simp only [rot1Inv]; omega
      · exact link_of_rot1Set_of_ne0 hD lvw (by omega)
      · exact link_of_rot1Set_of_eq0 hD luw hu0
      · exact link_of_rot1Set_of_eq0 hD luv hu0
      · simp only [isoscelesSorted, rot1Inv] at hiso ⊢; omega
      · simp only [twoGoodSides] at hgood ⊢
        have hg1 : good (rot1Inv v) (rot1Inv w) ↔ good v w := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]
        have hg2 : good (rot1Inv w) (rot1Inv u) ↔ good u w := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]; simp [good, Nat.add_comm]
        have hg3 : good (rot1Inv v) (rot1Inv u) ↔ good u v := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]; simp [good, Nat.add_comm]
        rw [hg1, hg2, hg3]
        rcases hgood with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
        · exact Or.inr (Or.inr ⟨h2, h1, h3⟩)
        · exact Or.inl ⟨h1, h2, h3⟩
    · simp only [rot1Triple]
      have hu2005 : (rot1Inv u).val = 2005 := by simp only [rot1Inv, hu0]
      simp only [hu2005, ↓reduceIte, rot1_rot1Inv]
  · refine ⟨(rot1Inv u, rot1Inv v, rot1Inv w), ?_, ?_⟩
    · refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · simp only [rot1Inv]; omega
      · simp only [rot1Inv]; omega
      · exact link_of_rot1Set_of_ne0 hD luv hu0
      · exact link_of_rot1Set_of_ne0 hD lvw (by omega)
      · exact link_of_rot1Set_of_ne0 hD luw hu0
      · simp only [isoscelesSorted, rot1Inv] at hiso ⊢; omega
      · simp only [twoGoodSides] at hgood ⊢
        have hg1 : good (rot1Inv u) (rot1Inv v) ↔ good u v := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]
        have hg2 : good (rot1Inv v) (rot1Inv w) ↔ good v w := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]
        have hg3 : good (rot1Inv u) (rot1Inv w) ↔ good u w := by
          rw [← rot1_good, rot1_rot1Inv, rot1_rot1Inv]
        rw [hg1, hg2, hg3]; exact hgood
    · simp only [rot1Triple]
      have hne : (rot1Inv w).val ≠ 2005 := by
        simp only [rot1Inv]; omega
      simp only [hne, ↓reduceIte, rot1_rot1Inv]

private lemma special_rot1Triple_inj {a b : Fin 2006 × Fin 2006 × Fin 2006}
    (ha : a.1.val < a.2.1.val ∧ a.2.1.val < a.2.2.val)
    (hb : b.1.val < b.2.1.val ∧ b.2.1.val < b.2.2.val)
    (heq : rot1Triple a = rot1Triple b) : a = b := by
  rcases a with ⟨u1, v1, w1⟩
  rcases b with ⟨u2, v2, w2⟩
  dsimp only at ha hb
  simp only [rot1Triple] at heq
  split_ifs at heq with hw1 hw2
  · have ⟨h1, h3⟩ := Prod.mk.inj heq
    have ⟨h2, h3'⟩ := Prod.mk.inj h3
    exact Prod.ext (rot1_inj h2) (Prod.ext (rot1_inj h3') (rot1_inj h1))
  · exfalso
    have h1 := congrArg Fin.val (Prod.mk.inj heq).1
    simp only [rot1] at h1; omega
  · exfalso
    have h1 := congrArg Fin.val (Prod.mk.inj heq).1
    simp only [rot1] at h1; omega
  · have ⟨h1, h2⟩ := Prod.mk.inj heq
    have h2' := Prod.mk.inj h2
    exact Prod.ext (rot1_inj h1) (Prod.ext (rot1_inj h2'.1) (rot1_inj h2'.2))

set_option linter.constructorNameAsVariable false in
private lemma specialCount_rot1Set {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) :
    specialCount (rot1Set D) = specialCount D := by
  classical
  simp only [specialCount]
  symm
  refine Finset.card_bij (fun t _ => rot1Triple t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact special_rot1Triple ht
  · intro a ha b hb heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact special_rot1Triple_inj ⟨ha.1.1, ha.1.2.1⟩ ⟨hb.1.1, hb.1.2.1⟩ heq
  · rintro ⟨u, v, w⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    obtain ⟨t, ht, heq⟩ := special_rot1Set_surj hD hmem
    exact ⟨t, ht, heq⟩

private def rotN (c : ℕ) (x : Fin 2006) : Fin 2006 := (rot1^[c]) x
private def rotNSet (c : ℕ) (D : Finset (Fin 2006 × Fin 2006)) : Finset (Fin 2006 × Fin 2006) :=
  (rot1Set^[c]) D

private lemma rotN_inj (c : ℕ) : Function.Injective (rotN c) :=
  Function.Injective.iterate rot1_inj c

private lemma rotN_val (c : ℕ) (x : Fin 2006) : (rotN c x).val = (x.val + c) % 2006 := by
  induction c generalizing x with
  | zero => simp [rotN, Nat.mod_eq_of_lt x.isLt]
  | succ c ih =>
    rw [rotN, Function.iterate_succ_apply']
    change (rot1 (rotN c x)).val = (x.val + (c + 1)) % 2006
    simp only [rot1]; rw [ih x]; omega

private lemma rotNSet_triangulation (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    (hD : triangulation D) : triangulation (rotNSet c D) := by
  induction c with
  | zero => simpa [rotNSet] using hD
  | succ c ih =>
    rw [rotNSet, Function.iterate_succ_apply']
    exact rot1Set_triangulation ih

private lemma rotNSet_specialCount (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    (hD : triangulation D) : specialCount (rotNSet c D) = specialCount D := by
  induction c with
  | zero => simp [rotNSet]
  | succ c ih =>
    rw [rotNSet, Function.iterate_succ_apply']
    have htri : triangulation (rotNSet c D) := rotNSet_triangulation c hD
    change specialCount (rot1Set (rotNSet c D)) = specialCount D
    rw [specialCount_rot1Set (fun p hp => (htri.2.1 p hp).1), ih]

private lemma mem_rotNSet_of_mem (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) {a b : Fin 2006} (hab : (a, b) ∈ D) :
    ((if (rotN c a).val ≤ (rotN c b).val then (rotN c a, rotN c b) else (rotN c b, rotN c a))) ∈
      rotNSet c D := by
  induction c with
  | zero =>
    have hlt := hD (a, b) hab
    dsimp only at hlt
    simp only [rotNSet, rotN, Function.iterate_zero, id_eq, le_of_lt hlt, ↓reduceIte]
    exact hab
  | succ c ih =>
    rw [rotNSet, Function.iterate_succ_apply', rot1Set, Finset.mem_image]
    refine ⟨_, ih, ?_⟩
    have hne : rotN c a ≠ rotN c b := by
      intro heq
      have hlt := hD (a, b) hab
      dsimp only at hlt
      have := rotN_inj c heq
      omega
    have hne' : (rotN c a).val ≠ (rotN c b).val := fun h => hne (Fin.ext h)
    have hsucc (x : Fin 2006) : rotN (c + 1) x = rot1 (rotN c x) :=
      Function.iterate_succ_apply' rot1 c x
    rw [hsucc a, hsucc b]
    have hltA := (rotN c a).isLt
    have hltB := (rotN c b).isLt
    by_cases hle : (rotN c a).val ≤ (rotN c b).val <;>
      by_cases hle2 : (rot1 (rotN c a)).val ≤ (rot1 (rotN c b)).val
    · simp only [hle, hle2, ↓reduceIte, rot1Pair]
      simp only [rot1] at hle2 ⊢
      split_ifs <;> ext <;> dsimp only at hle2 ⊢ <;> omega
    · simp only [hle, hle2, ↓reduceIte, rot1Pair]
      simp only [rot1] at hle2 ⊢
      split_ifs <;> ext <;> dsimp only at hle2 ⊢ <;> omega
    · simp only [hle, hle2, ↓reduceIte, rot1Pair]
      simp only [rot1] at hle2 ⊢
      split_ifs <;> ext <;> dsimp only at hle2 ⊢ <;> omega
    · simp only [hle, hle2, ↓reduceIte, rot1Pair]
      simp only [rot1] at hle2 ⊢
      split_ifs <;> ext <;> dsimp only at hle2 ⊢ <;> omega

/-! ### Non-crossing Diagonals Bound and Base Triangle -/

private def crossesNat (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) ∨
    (q.1 < p.1 ∧ p.1 < q.2 ∧ q.2 < p.2)

private def isDiagNat (m : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 < p.2 ∧ p.2 < m ∧ p.2 ≠ p.1 + 1 ∧ ¬ (p.1 = 0 ∧ p.2 = m - 1)

private lemma card_noncrossing_le :
    ∀ m : ℕ, 3 ≤ m → ∀ S : Finset (ℕ × ℕ),
      (∀ p ∈ S, isDiagNat m p) →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ crossesNat p q) →
      S.card ≤ m - 3 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm S hdiag hcross
    by_cases hm3 : m = 3
    · subst hm3
      have hS : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := hdiag p hp
        simp only [isDiagNat] at this
        omega
      simp [hS]
    · have hm4 : 4 ≤ m := by omega
      by_cases hS : S = ∅
      · simp [hS]
      · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        rcases d with ⟨i, j⟩
        have hdi := hdiag (i, j) hd
        simp only [isDiagNat] at hdi
        have hm1_ge : 3 ≤ j - i + 1 := by omega
        have hm1_lt : j - i + 1 < m := by omega
        have hm2_ge : 3 ≤ m - (j - i) + 1 := by omega
        have hm2_lt : m - (j - i) + 1 < m := by omega
        let S_in_pre := S.filter (fun p => i ≤ p.1 ∧ p.2 ≤ j ∧ p ≠ (i, j))
        let S_in := S_in_pre.image (fun p => (p.1 - i, p.2 - i))
        let S_out_pre := S.filter (fun p =>
          (p.2 ≤ i ∨ j ≤ p.1 ∨ (p.1 ≤ i ∧ j ≤ p.2)) ∧ p ≠ (i, j))
        let S_out := S_out_pre.image (fun p =>
          (if p.1 ≤ i then p.1 else p.1 - (j - i - 1),
           if p.2 ≤ i then p.2 else p.2 - (j - i - 1)))
        have h_in_card : S_in.card ≤ j - i + 1 - 3 := by
          apply ih (j - i + 1) hm1_lt hm1_ge
          · intro p' hp'
            simp only [S_in, Finset.mem_image, S_in_pre, Finset.mem_filter] at hp'
            rcases hp' with ⟨⟨a, b⟩, ⟨hab, ha, hb, hne⟩, rfl⟩
            have := hdiag (a, b) hab
            simp only [isDiagNat] at this
            refine ⟨by omega, by omega, by omega, ?_⟩
            intro ⟨h0, hm1⟩
            apply hne; ext <;> omega
          · intro p' hp' q' hq' hpq'
            simp only [S_in, Finset.mem_image, S_in_pre, Finset.mem_filter] at hp' hq'
            rcases hp' with ⟨p, ⟨hpS, hp1, hp2, _⟩, rfl⟩
            rcases hq' with ⟨q, ⟨hqS, hq1, hq2, _⟩, rfl⟩
            have hpq : p ≠ q := fun h => hpq' (by rw [h])
            have hnc := hcross p hpS q hqS hpq
            simp only [crossesNat] at hnc ⊢
            omega
        have h_out_card : S_out.card ≤ m - (j - i) + 1 - 3 := by
          apply ih (m - (j - i) + 1) hm2_lt hm2_ge
          · intro p' hp'
            simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp'
            rcases hp' with ⟨⟨a, b⟩, ⟨hab, hcond, hne⟩, rfl⟩
            have h := hdiag (a, b) hab
            simp only [isDiagNat] at h
            dsimp only at h hcond
            have hnot : ¬ (i < a ∧ a < j ∧ j < b) ∧ ¬ (a < i ∧ i < b ∧ b < j) := by
              have hnc := hcross (a, b) hab (i, j) hd hne
              simp only [crossesNat] at hnc
              exact ⟨fun h1 => hnc (Or.inr h1), fun h2 => hnc (Or.inl h2)⟩
            have hne' : a ≠ i ∨ b ≠ j := by by_contra h0; apply hne; ext <;> omega
            split_ifs <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;>
              (intro ⟨h0, hm1⟩; dsimp only at h0 hm1; exfalso; omega)
          · intro p' hp' q' hq' hpq'
            simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp' hq'
            rcases hp' with ⟨p, ⟨hpS, hpcond, hpne⟩, rfl⟩
            rcases hq' with ⟨q, ⟨hqS, hqcond, hqne⟩, rfl⟩
            have hpq : p ≠ q := fun h => hpq' (by rw [h])
            have hnc := hcross p hpS q hqS hpq
            have hp_d := hdiag p hpS
            have hq_d := hdiag q hqS
            simp only [isDiagNat] at hp_d hq_d
            simp only [crossesNat] at hnc ⊢
            split_ifs at * <;> omega
        have h_in_eq : S_in.card = S_in_pre.card := by
          apply Finset.card_image_of_injOn
          intro p hp q hq heq
          simp only [S_in_pre, Finset.mem_coe, Finset.mem_filter] at hp hq
          rcases hp with ⟨hpS, hp1, hp2, _⟩
          rcases hq with ⟨hqS, hq1, hq2, _⟩
          have hp_d := (hdiag p hpS).1
          have hq_d := (hdiag q hqS).1
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          ext <;> omega
        have h_out_eq : S_out.card = S_out_pre.card := by
          apply Finset.card_image_of_injOn
          intro p hp q hq heq
          simp only [S_out_pre, Finset.mem_coe, Finset.mem_filter] at hp hq
          have hp_d := hdiag p hp.1
          have hq_d := hdiag q hq.1
          simp only [isDiagNat] at hp_d hq_d
          have hpeq := Prod.mk.inj heq
          split_ifs at hpeq <;> ext <;> omega
        have h_sub : S ⊆ insert (i, j) (S_in_pre ∪ S_out_pre) := by
          intro p hp
          by_cases hpd : p = (i, j)
          · simp [hpd]
          · simp only [Finset.mem_insert, Finset.mem_union, S_in_pre, S_out_pre,
              Finset.mem_filter]
            right
            have hp_d := hdiag p hp
            simp only [isDiagNat] at hp_d
            have hnc := hcross p hp (i, j) hd hpd
            simp only [crossesNat] at hnc
            by_cases h1 : i ≤ p.1 ∧ p.2 ≤ j
            · left; exact ⟨hp, h1.1, h1.2, hpd⟩
            · right; refine ⟨hp, ?_, hpd⟩; omega
        have hcard_le : S.card ≤ 1 + S_in_pre.card + S_out_pre.card := by
          calc S.card ≤ (insert (i, j) (S_in_pre ∪ S_out_pre)).card := Finset.card_le_card h_sub
            _ ≤ (S_in_pre ∪ S_out_pre).card + 1 := Finset.card_insert_le _ _
            _ ≤ S_in_pre.card + S_out_pre.card + 1 := by
                have := Finset.card_union_le S_in_pre S_out_pre; omega
            _ = 1 + S_in_pre.card + S_out_pre.card := by omega
        omega

private lemma exists_max_nat (P : ℕ → Prop) [DecidablePred P] (m : ℕ)
    (h : ∃ x < m, P x) : ∃ z < m, P z ∧ ∀ w < m, P w → w ≤ z := by
  induction m with
  | zero => obtain ⟨x, hx, _⟩ := h; omega
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, fun w hw _ => Nat.lt_succ_iff.mp hw⟩
    · have h' : ∃ x < m, P x := by
        obtain ⟨x, hx, hPx⟩ := h
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx' | rfl
        · exact ⟨x, hx', hPx⟩
        · exact absurd hPx hm
      obtain ⟨z, hz, hPz, hmax⟩ := ih h'
      exact ⟨z, Nat.lt_succ_of_lt hz, hPz, fun w hw hPw => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
        · exact hmax w hw' hPw
        · exact absurd hPw hm⟩

private lemma outer_triangle_of_triangulation {D : Finset (Fin 2006 × Fin 2006)}
    (hD : triangulation D) {n : ℕ} (hn2 : 2 ≤ n) (hn1003 : n ≤ 1003)
    (hmem : (⟨0, by omega⟩, ⟨n, by omega⟩) ∈ D) :
    ∃ Z : ℕ, ∃ _ : n < Z, ∃ hZ : Z < 2006,
      link D ⟨n, by omega⟩ ⟨Z, hZ⟩ ∧
      link D ⟨0, by omega⟩ ⟨Z, hZ⟩ := by
  classical
  let d0 : Fin 2006 × Fin 2006 := (⟨0, by omega⟩, ⟨n, by omega⟩)
  let S_in_pre := D.filter (fun p => p.2.val ≤ n ∧ p ≠ d0)
  let S_in := S_in_pre.image (fun p => (p.1.val, p.2.val))
  let S_out_pre := D.filter (fun p => (p.1.val = 0 ∨ n ≤ p.1.val) ∧ n ≤ p.2.val ∧ p ≠ d0)
  let S_out := S_out_pre.image (fun p =>
    (if p.1.val = 0 then 0 else p.1.val - n + 1, p.2.val - n + 1))
  have h_in_card : S_in.card ≤ n - 2 := by
    have hle := card_noncrossing_le (n + 1) (by omega) S_in ?_ ?_
    · omega
    · intro p hp
      simp only [S_in, Finset.mem_image, S_in_pre, Finset.mem_filter] at hp
      rcases hp with ⟨q, ⟨hqD, hq2, hqne⟩, rfl⟩
      have hqd := hD.2.1 q hqD
      simp only [isDiagonal] at hqd
      dsimp only [d0] at hqne
      refine ⟨hqd.1, by omega, hqd.2.1, ?_⟩
      intro ⟨h0, hm1⟩
      dsimp only at h0 hm1
      apply hqne; ext <;> dsimp only <;> omega
    · intro p hp q hq hpq
      simp only [S_in, Finset.mem_image, S_in_pre, Finset.mem_filter] at hp hq
      rcases hp with ⟨p', ⟨hp'D, _⟩, rfl⟩
      rcases hq with ⟨q', ⟨hq'D, _⟩, rfl⟩
      have hne : p' ≠ q' := fun h => hpq (by rw [h])
      have hnc := hD.2.2 p' hp'D q' hq'D hne
      simp only [crossesNat, crosses] at hnc ⊢
      exact hnc
  have h_out_card : S_out.card ≤ 2004 - n := by
    have hle := card_noncrossing_le (2007 - n) (by omega) S_out ?_ ?_
    · omega
    · intro p hp
      simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp
      rcases hp with ⟨q, ⟨hqD, hq1, hq2, hqne⟩, rfl⟩
      have hqd := hD.2.1 q hqD
      simp only [isDiagonal] at hqd
      dsimp only [d0] at hqne
      have hqne' : q.1.val ≠ 0 ∨ q.2.val ≠ n := by by_contra h; apply hqne; ext <;> dsimp only <;> omega
      split_ifs <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;>
        (intro ⟨h0, hm1⟩; dsimp only at h0 hm1; exfalso; omega)
    · intro p hp q hq hpq
      simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp hq
      rcases hp with ⟨p', ⟨hp'D, hp1, hp2, _⟩, rfl⟩
      rcases hq with ⟨q', ⟨hq'D, hq1, hq2, _⟩, rfl⟩
      have hne : p' ≠ q' := fun h => hpq (by rw [h])
      have hnc := hD.2.2 p' hp'D q' hq'D hne
      have hp'd := hD.2.1 p' hp'D
      have hq'd := hD.2.1 q' hq'D
      simp only [isDiagonal] at hp'd hq'd
      simp only [crossesNat, crosses] at hnc ⊢
      split_ifs at * <;> omega
  have h_in_eq : S_in.card = S_in_pre.card := by
    apply Finset.card_image_of_injOn
    intro p _ q _ heq
    have := Prod.mk.inj heq
    ext <;> omega
  have h_out_eq : S_out.card = S_out_pre.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    simp only [S_out_pre, Finset.mem_coe, Finset.mem_filter] at hp hq
    rcases hp with ⟨hpD, hp1, hp2, _⟩
    rcases hq with ⟨hqD, hq1, hq2, _⟩
    have hp_d := hD.2.1 p hpD
    have hq_d := hD.2.1 q hqD
    simp only [isDiagonal] at hp_d hq_d
    rcases Prod.mk.inj heq with ⟨hpeq1, hpeq2⟩
    split_ifs at hpeq1 <;> ext <;> omega
  have h_sub : D ⊆ insert d0 (S_in_pre ∪ S_out_pre) := by
    intro p hp
    by_cases hpd : p = d0
    · simp [hpd]
    · simp only [Finset.mem_insert, Finset.mem_union, S_in_pre, S_out_pre, Finset.mem_filter]
      right
      have hpd' := hD.2.1 p hp
      have hnc := hD.2.2 p hp d0 hmem hpd
      simp only [crosses, d0] at hnc
      by_cases hb : p.2.val ≤ n
      · left; exact ⟨hp, hb, hpd⟩
      · right; refine ⟨hp, ?_, by omega, hpd⟩; omega
  have h_out_exact : S_out.card = 2004 - n := by
    have hcard : D.card ≤ 1 + S_in_pre.card + S_out_pre.card := by
      calc D.card ≤ (insert d0 (S_in_pre ∪ S_out_pre)).card := Finset.card_le_card h_sub
        _ ≤ (S_in_pre ∪ S_out_pre).card + 1 := Finset.card_insert_le _ _
        _ ≤ S_in_pre.card + S_out_pre.card + 1 := by
            have := Finset.card_union_le S_in_pre S_out_pre; omega
        _ = 1 + S_in_pre.card + S_out_pre.card := by omega
    rw [hD.1, ← h_in_eq, ← h_out_eq] at hcard
    omega
  let P : ℕ → Prop := fun z => 2 ≤ z ∧ (z = 2 ∨ (1, z) ∈ S_out)
  have hex : ∃ x < 2007 - n, P x := ⟨2, by omega, le_rfl, Or.inl rfl⟩
  obtain ⟨z, hzm, ⟨hz2, hconn1⟩, hzmax⟩ := exists_max_nat P (2007 - n) hex
  have hconn0 : z = (2007 - n) - 1 ∨ (0, z) ∈ S_out := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hzm1, hnot0⟩
    have hlt_diag : isDiagNat (2007 - n) (0, z) := ⟨by omega, hzm, by omega, fun ⟨_, hz⟩ => hzm1 hz⟩
    have hnc_ins : ∀ p ∈ insert (0, z) S_out, ∀ q ∈ insert (0, z) S_out, p ≠ q → ¬ crossesNat p q := by
      have h_no_cross : ∀ p ∈ S_out, ¬ crossesNat (0, z) p := by
        intro p hp hc
        have hpd : isDiagNat (2007 - n) p := by
          simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp
          rcases hp with ⟨q, ⟨hqD, hq1, hq2, hqne⟩, rfl⟩
          have hqd := hD.2.1 q hqD
          simp only [isDiagonal] at hqd
          dsimp only [d0] at hqne
          have hqne' : q.1.val ≠ 0 ∨ q.2.val ≠ n := by by_contra h; apply hqne; ext <;> dsimp only <;> omega
          split_ifs <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;>
            (intro ⟨h0, hm1⟩; dsimp only at h0 hm1; exfalso; omega)
        simp only [crossesNat] at hc
        rcases hc with ⟨_, hp1, hp2⟩ | ⟨hp1, _⟩
        · have hp1_ge : 1 ≤ p.1 := by omega
          by_cases hp1_eq : p.1 = 1
          · have hP : P p.2 := ⟨by omega, Or.inr (by rw [← hp1_eq]; exact hp)⟩
            have := hzmax p.2 hpd.2.1 hP
            omega
          · have hz_gt2 : 2 < z := by omega
            have h1z : (1, z) ∈ S_out := by
              rcases hconn1 with rfl | h1z
              · omega
              · exact h1z
            have hnc1z : ¬ crossesNat p (1, z) := by
              have hS_nc : ∀ x ∈ S_out, ∀ y ∈ S_out, x ≠ y → ¬ crossesNat x y := by
                intro x hx y hy hxy
                simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hx hy
                rcases hx with ⟨x', ⟨hx'D, hx1, hx2, _⟩, rfl⟩
                rcases hy with ⟨y', ⟨hy'D, hy1, hy2, _⟩, rfl⟩
                have hne' : x' ≠ y' := fun h => hxy (by rw [h])
                have hnc' := hD.2.2 x' hx'D y' hy'D hne'
                have hx'd := hD.2.1 x' hx'D
                have hy'd := hD.2.1 y' hy'D
                simp only [crossesNat, crosses] at hnc' ⊢
                split_ifs at * <;> omega
              exact hS_nc p hp (1, z) h1z (by intro h; rw [h] at hp1_eq; exact hp1_eq rfl)
            simp only [crossesNat] at hnc1z
            omega
        · omega
      intro p hp q hq hpq
      simp only [Finset.mem_insert] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact absurd rfl hpq
      · exact h_no_cross q hq
      · intro hc; apply h_no_cross p hp
        simp only [crossesNat] at hc ⊢; tauto
      · simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp hq
        rcases hp with ⟨p', ⟨hp'D, hp1, hp2, _⟩, rfl⟩
        rcases hq with ⟨q', ⟨hq'D, hq1, hq2, _⟩, rfl⟩
        have hne' : p' ≠ q' := fun h => hpq (by rw [h])
        have hnc' := hD.2.2 p' hp'D q' hq'D hne'
        have hp'd := hD.2.1 p' hp'D
        have hq'd := hD.2.1 q' hq'D
        simp only [crossesNat, crosses] at hnc' ⊢
        split_ifs at * <;> omega
    have hdiag_ins : ∀ p ∈ insert (0, z) S_out, isDiagNat (2007 - n) p := by
      intro p hp
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | hp
      · exact hlt_diag
      · simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at hp
        rcases hp with ⟨q, ⟨hqD, hq1, hq2, hqne⟩, rfl⟩
        have hqd := hD.2.1 q hqD
        simp only [isDiagonal] at hqd
        dsimp only [d0] at hqne
        have hqne' : q.1.val ≠ 0 ∨ q.2.val ≠ n := by by_contra h; apply hqne; ext <;> dsimp only <;> omega
        split_ifs <;> refine ⟨by omega, by omega, by omega, ?_⟩ <;>
          (intro ⟨h0, hm1⟩; dsimp only at h0 hm1; exfalso; omega)
    have hle := card_noncrossing_le (2007 - n) (by omega) (insert (0, z) S_out) hdiag_ins hnc_ins
    rw [Finset.card_insert_of_notMem hnot0, h_out_exact] at hle
    omega
  refine ⟨z + n - 1, by omega, by omega, ?_, ?_⟩
  · refine ⟨by dsimp only; omega, ?_⟩
    rcases hconn1 with rfl | h1z
    · left; dsimp only; omega
    · right; right
      simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at h1z
      rcases h1z with ⟨⟨a, b⟩, ⟨habD, ha1, hb2, hne⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨heq1, heq2⟩
      dsimp only at ha1 hb2 heq1 heq2
      by_cases ha0 : a.val = 0
      · simp only [ha0, ↓reduceIte] at heq1; omega
      · simp only [ha0, ↓reduceIte] at heq1
        have ha_eq : a = ⟨n, by omega⟩ := by ext; dsimp only; omega
        have hb_eq : b = ⟨z + n - 1, by omega⟩ := by ext; dsimp only; omega
        rwa [← ha_eq, ← hb_eq]
  · refine ⟨by dsimp only; omega, ?_⟩
    rcases hconn0 with rfl | h0z
    · right; left; refine ⟨rfl, ?_⟩; dsimp only; omega
    · right; right
      simp only [S_out, Finset.mem_image, S_out_pre, Finset.mem_filter] at h0z
      rcases h0z with ⟨⟨a, b⟩, ⟨habD, ha1, hb2, hne⟩, heq⟩
      have heq' := Prod.mk.inj heq
      dsimp only at ha1 hb2 heq'
      split_ifs at heq' with ha0
      · have ha_eq : a = ⟨0, by omega⟩ := by ext; dsimp only; exact ha0
        have hb_eq : b = ⟨z + n - 1, by omega⟩ := by ext; dsimp only; omega
        rwa [← ha_eq, ← hb_eq]
      · exfalso; rcases heq' with ⟨heq1, _⟩; omega

/-! ### Inner Arc Bound -/

private noncomputable def specialOnSet (D : Finset (Fin 2006 × Fin 2006)) (a b : ℕ) :
    Finset (Fin 2006 × Fin 2006 × Fin 2006) := by
  classical
  exact (Finset.univ : Finset (Fin 2006 × Fin 2006 × Fin 2006)).filter
    (fun t => a ≤ t.1.val ∧ t.2.2.val ≤ b ∧ special D t.1 t.2.1 t.2.2)

private noncomputable def specialOn (D : Finset (Fin 2006 × Fin 2006)) (a b : ℕ) : ℕ :=
  (specialOnSet D a b).card

private lemma mem_specialOnSet {D : Finset (Fin 2006 × Fin 2006)} {a b : ℕ}
    {t : Fin 2006 × Fin 2006 × Fin 2006} :
    t ∈ specialOnSet D a b ↔ a ≤ t.1.val ∧ t.2.2.val ≤ b ∧ special D t.1 t.2.1 t.2.2 := by
  classical
  simp [specialOnSet]

attribute [irreducible] specialOnSet

private lemma link_mem_D_of_inner {D : Finset (Fin 2006 × Fin 2006)}
    {x y : Fin 2006} (h : link D x y) (hgap : 2 ≤ y.val - x.val) (hlt : y.val - x.val < 2005) :
    (x, y) ∈ D := by
  rcases h with ⟨hxy, h1 | ⟨hx0, hy2005⟩ | hmem⟩
  · omega
  · omega
  · exact hmem

private lemma specialOn_le (D : Finset (Fin 2006 × Fin 2006))
    (hcross : ∀ p ∈ D, ∀ q ∈ D, p ≠ q → ¬ crosses p q) :
    ∀ len : ℕ, len ≤ 1003 → ∀ a b : ℕ, b ≤ 2005 → b - a = len →
      2 * specialOn D a b ≤ len := by
  classical
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro hlen a b hb hba
    change 2 * (specialOnSet D a b).card ≤ len
    by_cases hlen2 : len < 2
    · have hF0 : specialOnSet D a b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨u, v, w⟩ ht
        rw [mem_specialOnSet] at ht
        rcases ht with ⟨ha, hwb, ⟨huv, hvw, _⟩, _⟩
        omega
      simp [hF0]
    · by_cases hF0 : specialOnSet D a b = ∅
      · simp [hF0]
      · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hF0
        let P_span : ℕ → Prop := fun k => ∃ t ∈ specialOnSet D a b, t.2.2.val - t.1.val = k
        have hex : ∃ k < len + 1, P_span k := by
          refine ⟨t0.2.2.val - t0.1.val, ?_, t0, ht0, rfl⟩
          rw [mem_specialOnSet] at ht0
          rcases ht0 with ⟨ha, hwb, ⟨huv, hvw, _⟩, _⟩
          omega
        obtain ⟨k_max, hk_lt, ⟨⟨P, S, Q⟩, hPSQ_mem, hk_eq⟩, hk_max⟩ :=
          exists_max_nat P_span (len + 1) hex
        dsimp only at hk_eq
        have hPSQ_mem' := hPSQ_mem
        rw [mem_specialOnSet] at hPSQ_mem'
        rcases hPSQ_mem' with ⟨haP, hQb, ⟨hPS, hSQ, lPS, lSQ, lPQ⟩, hiso, hgood⟩
        dsimp only at haP hQb hPS hSQ hiso hgood
        have h_summit : S.val - P.val = Q.val - S.val := by
          simp only [isoscelesSorted] at hiso
          rcases hiso with h | h | h <;> omega
        have h_odd1 : (S.val - P.val) % 2 = 1 := by
          simp only [twoGoodSides, good] at hgood
          omega
        have h_odd2 : (Q.val - S.val) % 2 = 1 := by omega
        have hPQ_mem : (P, Q) ∈ D := link_mem_D_of_inner lPQ (by omega) (by omega)
        have hF_sub : specialOnSet D a b ⊆ insert (P, S, Q)
            (specialOnSet D a P.val ∪ specialOnSet D P.val S.val ∪
             specialOnSet D S.val Q.val ∪ specialOnSet D Q.val b) := by
          intro ⟨u, v, w⟩ ht
          simp only [Finset.mem_insert, Finset.mem_union]
          by_cases h_eq : (u, v, w) = (P, S, Q)
          · left; exact h_eq
          · right
            have ht' := ht
            rw [mem_specialOnSet] at ht'
            rcases ht' with ⟨hau, hwb, ⟨huv, hvw, luv, lvw, luw⟩, hiso_t, hgood_t⟩
            dsimp only at hau hwb huv hvw hiso_t
            have hspan : w.val - u.val ≤ Q.val - P.val := by
              have hP : P_span (w.val - u.val) := ⟨(u, v, w), ht, rfl⟩
              have := hk_max (w.val - u.val) (by omega) hP
              omega
            have huw_mem : (u, w) ∈ D := link_mem_D_of_inner luw (by omega) (by omega)
            have hnc_PQ : ¬ crosses (u, w) (P, Q) := by
              by_cases heq : (u, w) = (P, Q)
              · rw [heq]; simp [crosses]
              · exact hcross (u, w) huw_mem (P, Q) hPQ_mem heq
            simp only [crosses] at hnc_PQ
            by_cases hwP : w.val ≤ P.val
            · left; left; left
              rw [mem_specialOnSet]
              exact ⟨hau, hwP, ⟨huv, hvw, luv, lvw, luw⟩, hiso_t, hgood_t⟩
            · by_cases hQu : Q.val ≤ u.val
              · right
                rw [mem_specialOnSet]
                exact ⟨hQu, hwb, ⟨huv, hvw, luv, lvw, luw⟩, hiso_t, hgood_t⟩
              · have hPu : P.val ≤ u.val := by omega
                have hwQ : w.val ≤ Q.val := by omega
                by_cases hwS : w.val ≤ S.val
                · left; left; right
                  rw [mem_specialOnSet]
                  exact ⟨hPu, hwS, ⟨huv, hvw, luv, lvw, luw⟩, hiso_t, hgood_t⟩
                · by_cases hSu : S.val ≤ u.val
                  · left; right
                    rw [mem_specialOnSet]
                    exact ⟨hSu, hwQ, ⟨huv, hvw, luv, lvw, luw⟩, hiso_t, hgood_t⟩
                  · exfalso
                    by_cases hPu_gt : P.val < u.val
                    · have hSP2 : 2 ≤ S.val - P.val := by omega
                      have hPS_mem : (P, S) ∈ D := link_mem_D_of_inner lPS hSP2 (by omega)
                      have heq : (u, w) ≠ (P, S) := by intro h; have := Prod.mk.inj h; omega
                      have hnc := hcross (u, w) huw_mem (P, S) hPS_mem heq
                      simp only [crosses] at hnc; omega
                    · have huP : u = P := by ext; omega
                      by_cases hwQ_lt : w.val < Q.val
                      · have hQS2 : 2 ≤ Q.val - S.val := by omega
                        have hSQ_mem : (S, Q) ∈ D := link_mem_D_of_inner lSQ hQS2 (by omega)
                        have heq : (u, w) ≠ (S, Q) := by intro h; have := Prod.mk.inj h; omega
                        have hnc := hcross (u, w) huw_mem (S, Q) hSQ_mem heq
                        simp only [crosses] at hnc; omega
                      · have hwQ_eq : w = Q := by ext; omega
                        have hvS : v = S := by
                          simp only [isoscelesSorted] at hiso_t
                          ext; rcases hiso_t with h | h | h <;> omega
                        apply h_eq; rw [huP, hvS, hwQ_eq]
        have h1 : 2 * (specialOnSet D a P.val).card ≤ P.val - a :=
          ih (P.val - a) (by omega) (by omega) a P.val (by omega) rfl
        have h2 : 2 * (specialOnSet D P.val S.val).card ≤ S.val - P.val :=
          ih (S.val - P.val) (by omega) (by omega) P.val S.val (by omega) rfl
        have h3 : 2 * (specialOnSet D S.val Q.val).card ≤ Q.val - S.val :=
          ih (Q.val - S.val) (by omega) (by omega) S.val Q.val (by omega) rfl
        have h4 : 2 * (specialOnSet D Q.val b).card ≤ b - Q.val :=
          ih (b - Q.val) (by omega) (by omega) Q.val b hb rfl
        have hcard : (specialOnSet D a b).card ≤ 1 + (specialOnSet D a P.val).card +
            (specialOnSet D P.val S.val).card + (specialOnSet D S.val Q.val).card +
            (specialOnSet D Q.val b).card := by
          calc (specialOnSet D a b).card ≤
                (insert (P, S, Q) (specialOnSet D a P.val ∪ specialOnSet D P.val S.val ∪
                  specialOnSet D S.val Q.val ∪ specialOnSet D Q.val b)).card :=
                Finset.card_le_card hF_sub
            _ ≤ (specialOnSet D a P.val ∪ specialOnSet D P.val S.val ∪
                  specialOnSet D S.val Q.val ∪ specialOnSet D Q.val b).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ (specialOnSet D a P.val).card + (specialOnSet D P.val S.val).card +
                  (specialOnSet D S.val Q.val).card + (specialOnSet D Q.val b).card + 1 := by
                have c1 := Finset.card_union_le
                  (specialOnSet D a P.val ∪ specialOnSet D P.val S.val ∪
                    specialOnSet D S.val Q.val) (specialOnSet D Q.val b)
                have c2 := Finset.card_union_le
                  (specialOnSet D a P.val ∪ specialOnSet D P.val S.val)
                  (specialOnSet D S.val Q.val)
                have c3 := Finset.card_union_le
                  (specialOnSet D a P.val) (specialOnSet D P.val S.val)
                omega
            _ = 1 + (specialOnSet D a P.val).card + (specialOnSet D P.val S.val).card +
                  (specialOnSet D S.val Q.val).card + (specialOnSet D Q.val b).card := by omega
        omega

/-! ### Top-Level Upper Bound and Main Theorem -/

private noncomputable def specialSet (D : Finset (Fin 2006 × Fin 2006)) :
    Finset (Fin 2006 × Fin 2006 × Fin 2006) := by
  classical
  exact (Finset.univ : Finset (Fin 2006 × Fin 2006 × Fin 2006)).filter
    (fun t => special D t.1 t.2.1 t.2.2)

private lemma specialCount_eq_card (D : Finset (Fin 2006 × Fin 2006)) :
    specialCount D = (specialSet D).card := by
  classical
  rfl

private lemma mem_specialSet {D : Finset (Fin 2006 × Fin 2006)}
    {t : Fin 2006 × Fin 2006 × Fin 2006} :
    t ∈ specialSet D ↔ special D t.1 t.2.1 t.2.2 := by
  classical
  simp [specialSet]

attribute [irreducible] specialSet

private noncomputable def specialOuterSet (D : Finset (Fin 2006 × Fin 2006)) (Z : ℕ) :
    Finset (Fin 2006 × Fin 2006 × Fin 2006) := by
  classical
  exact (Finset.univ : Finset (Fin 2006 × Fin 2006 × Fin 2006)).filter
    (fun t => (Z ≤ t.1.val ∨ (t.1.val = 0 ∧ Z ≤ t.2.1.val)) ∧ special D t.1 t.2.1 t.2.2)

private lemma mem_specialOuterSet {D : Finset (Fin 2006 × Fin 2006)} {Z : ℕ}
    {t : Fin 2006 × Fin 2006 × Fin 2006} :
    t ∈ specialOuterSet D Z ↔
      (Z ≤ t.1.val ∨ (t.1.val = 0 ∧ Z ≤ t.2.1.val)) ∧ special D t.1 t.2.1 t.2.2 := by
  classical
  simp [specialOuterSet]

attribute [irreducible] specialOuterSet

private def rotNTriple (c : ℕ) (t : Fin 2006 × Fin 2006 × Fin 2006) :
    Fin 2006 × Fin 2006 × Fin 2006 :=
  (rot1Triple^[c]) t

private lemma special_rotNTriple (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    {t : Fin 2006 × Fin 2006 × Fin 2006} (ht : special D t.1 t.2.1 t.2.2) :
    special (rotNSet c D) (rotNTriple c t).1 (rotNTriple c t).2.1 (rotNTriple c t).2.2 := by
  induction c with
  | zero => simpa [rotNTriple, rotNSet] using ht
  | succ c ih =>
    rw [rotNTriple, Function.iterate_succ_apply', rotNSet, Function.iterate_succ_apply']
    exact special_rot1Triple ih

private lemma rotNTriple_injOn (c : ℕ) :
    Set.InjOn (rotNTriple c)
      {t : Fin 2006 × Fin 2006 × Fin 2006 | t.1.val < t.2.1.val ∧ t.2.1.val < t.2.2.val} := by
  induction c with
  | zero =>
    intro a _ b _ h
    simpa [rotNTriple] using h
  | succ c ih =>
    intro a ha b hb h
    simp only [rotNTriple, Function.iterate_succ_apply'] at h
    have ha_lt : (rotNTriple c a).1.val < (rotNTriple c a).2.1.val ∧
        (rotNTriple c a).2.1.val < (rotNTriple c a).2.2.val := by
      clear ih h hb b
      induction c with
      | zero => exact ha
      | succ k ihk =>
        simp only [rotNTriple, Function.iterate_succ_apply'] at ihk ⊢
        simp only [rot1Triple]
        split_ifs <;> simp only [rot1] <;> omega
    have hb_lt : (rotNTriple c b).1.val < (rotNTriple c b).2.1.val ∧
        (rotNTriple c b).2.1.val < (rotNTriple c b).2.2.val := by
      clear ih h ha a ha_lt
      induction c with
      | zero => exact hb
      | succ k ihk =>
        simp only [rotNTriple, Function.iterate_succ_apply'] at ihk ⊢
        simp only [rot1Triple]
        split_ifs <;> simp only [rot1] <;> omega
    exact ih ha hb (special_rot1Triple_inj ha_lt hb_lt h)

private lemma rotNTriple_mem_endpoints (c : ℕ) (t : Fin 2006 × Fin 2006 × Fin 2006) :
    ((rotNTriple c t).1 = rotN c t.1 ∨
     (rotNTriple c t).1 = rotN c t.2.1 ∨
     (rotNTriple c t).1 = rotN c t.2.2) ∧
    ((rotNTriple c t).2.1 = rotN c t.1 ∨
     (rotNTriple c t).2.1 = rotN c t.2.1 ∨
     (rotNTriple c t).2.1 = rotN c t.2.2) ∧
    ((rotNTriple c t).2.2 = rotN c t.1 ∨
     (rotNTriple c t).2.2 = rotN c t.2.1 ∨
     (rotNTriple c t).2.2 = rotN c t.2.2) := by
  induction c with
  | zero => simp [rotNTriple, rotN]
  | succ c ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    simp only [rotNTriple, Function.iterate_succ_apply', rotN] at ih1 ih2 ih3 ⊢
    simp only [rot1Triple]
    split_ifs
    · refine ⟨?_, ?_, ?_⟩
      · rcases ih3 with h | h | h <;> simp [h]
      · rcases ih1 with h | h | h <;> simp [h]
      · rcases ih2 with h | h | h <;> simp [h]
    · refine ⟨?_, ?_, ?_⟩
      · rcases ih1 with h | h | h <;> simp [h]
      · rcases ih2 with h | h | h <;> simp [h]
      · rcases ih3 with h | h | h <;> simp [h]

private lemma specialOuterSet_le {D : Finset (Fin 2006 × Fin 2006)}
    (hD : triangulation D) {Z : ℕ} (hZ_le : 2006 - Z ≤ 1003) (hZ_lt : Z < 2006) :
    2 * (specialOuterSet D Z).card ≤ 2006 - Z := by
  have hcard : (specialOuterSet D Z).card ≤ specialOn (rotNSet (2006 - Z) D) 0 (2006 - Z) := by
    change (specialOuterSet D Z).card ≤ (specialOnSet (rotNSet (2006 - Z) D) 0 (2006 - Z)).card
    apply Finset.card_le_card_of_injOn (rotNTriple (2006 - Z))
    · intro t ht
      simp only [Finset.mem_coe] at ht ⊢
      rw [mem_specialOuterSet] at ht
      rw [mem_specialOnSet]
      refine ⟨Nat.zero_le _, ?_, special_rotNTriple (2006 - Z) ht.2⟩
      have hend := (rotNTriple_mem_endpoints (2006 - Z) t).2.2
      have h1 := rotN_val (2006 - Z) t.1
      have h2 := rotN_val (2006 - Z) t.2.1
      have h3 := rotN_val (2006 - Z) t.2.2
      rcases ht with ⟨hZ, ⟨⟨huv, hvw, _⟩, _⟩⟩
      rcases hend with he | he | he <;> rw [he] <;> omega
    · intro a ha b hb heq
      simp only [Finset.mem_coe] at ha hb
      rw [mem_specialOuterSet] at ha hb
      exact rotNTriple_injOn (2006 - Z)
        ⟨ha.2.1.1, ha.2.1.2.1⟩ ⟨hb.2.1.1, hb.2.1.2.1⟩ heq
  have htri := rotNSet_triangulation (2006 - Z) hD
  have hle := specialOn_le (rotNSet (2006 - Z) D) htri.2.2 (2006 - Z) hZ_le 0 (2006 - Z)
    (by omega) rfl
  omega

private def shorterLen (p : Fin 2006 × Fin 2006) : ℕ :=
  min (p.2.val - p.1.val) (2006 - (p.2.val - p.1.val))

private lemma shorterLen_rot1Pair {p : Fin 2006 × Fin 2006} (hp : p.1.val < p.2.val) :
    shorterLen (rot1Pair p) = shorterLen p := by
  simp only [shorterLen, rot1Pair, rot1]
  split_ifs <;> dsimp only <;> omega

private lemma rotNSet_lt (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) :
    ∀ p ∈ rotNSet c D, p.1.val < p.2.val := by
  induction c generalizing D with
  | zero => simpa [rotNSet] using hD
  | succ k ihk =>
    intro x hx
    rw [rotNSet, Function.iterate_succ_apply'] at hx
    change x ∈ rot1Set (rotNSet k D) at hx
    simp only [rot1Set, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact rot1Pair_lt (ihk hD y hy)

private lemma shorterLen_rotN (c : ℕ) {D : Finset (Fin 2006 × Fin 2006)}
    (hD : ∀ p ∈ D, p.1.val < p.2.val) (M : ℕ) (hM : ∀ p ∈ D, shorterLen p ≤ M) :
    ∀ p ∈ rotNSet c D, shorterLen p ≤ M := by
  induction c generalizing D with
  | zero => simpa [rotNSet] using hM
  | succ c ih =>
    intro p hp
    rw [rotNSet, Function.iterate_succ_apply'] at hp
    change p ∈ rot1Set (rotNSet c D) at hp
    simp only [rot1Set, Finset.mem_image] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [shorterLen_rot1Pair (rotNSet_lt c hD q hq)]
    exact ih hD hM q hq

private lemma specialCount_le_1003 (D : Finset (Fin 2006 × Fin 2006))
    (hD : triangulation D) : specialCount D ≤ 1003 := by
  have hDne : D.Nonempty := by
    rw [← Finset.card_pos, hD.1]
    omega
  obtain ⟨p0, hp0⟩ := hDne
  let P_len : ℕ → Prop := fun k => ∃ p ∈ D, shorterLen p = k
  have hex : ∃ k < 1004, P_len k := by
    refine ⟨shorterLen p0, ?_, p0, hp0, rfl⟩
    simp only [shorterLen]; omega
  obtain ⟨n, hn_lt, ⟨p_max, hp_max_mem, hp_max_len⟩, hn_max⟩ :=
    exists_max_nat P_len 1004 hex
  have hp_max_diag := hD.2.1 p_max hp_max_mem
  simp only [isDiagonal] at hp_max_diag
  have hn2 : 2 ≤ n := by
    simp only [shorterLen] at hp_max_len
    omega
  have hn1003 : n ≤ 1003 := by omega
  let c : ℕ := if p_max.2.val - p_max.1.val ≤ 1003 then 2006 - p_max.1.val else 2006 - p_max.2.val
  let D' := rotNSet c D
  have hD' : triangulation D' := rotNSet_triangulation c hD
  have hsc : specialCount D' = specialCount D := rotNSet_specialCount c hD
  have hmax' : ∀ p ∈ D', shorterLen p ≤ n :=
    shorterLen_rotN c (fun p hp => (hD.2.1 p hp).1) n (fun p hp => hn_max (shorterLen p)
      (by simp only [shorterLen]; omega) ⟨p, hp, rfl⟩)
  have h0n_mem : (⟨0, by omega⟩, ⟨n, by omega⟩) ∈ D' := by
    have hm := mem_rotNSet_of_mem c (fun p hp => (hD.2.1 p hp).1) hp_max_mem
    have h1 := rotN_val c p_max.1
    have h2 := rotN_val c p_max.2
    simp only [shorterLen] at hp_max_len
    by_cases hcond : p_max.2.val - p_max.1.val ≤ 1003
    · have hc : c = 2006 - p_max.1.val := by simp [c, hcond]
      have h1' : (rotN c p_max.1).val = 0 := by rw [h1, hc]; omega
      have h2' : (rotN c p_max.2).val = n := by rw [h2, hc]; omega
      have hle : (rotN c p_max.1).val ≤ (rotN c p_max.2).val := by omega
      simp only [hle, ↓reduceIte] at hm
      convert hm using 2 <;> ext <;> dsimp only <;> omega
    · have hc : c = 2006 - p_max.2.val := by simp [c, hcond]
      have h1' : (rotN c p_max.1).val = n := by rw [h1, hc]; omega
      have h2' : (rotN c p_max.2).val = 0 := by rw [h2, hc]; omega
      have hle : ¬ ((rotN c p_max.1).val ≤ (rotN c p_max.2).val) := by omega
      simp only [hle, ↓reduceIte] at hm
      convert hm using 2 <;> ext <;> dsimp only <;> omega
  obtain ⟨Z, hZn, hZ2006, lnZ, l0Z⟩ :=
    outer_triangle_of_triangulation hD' hn2 hn1003 h0n_mem
  have hZn_le : Z - n ≤ 1003 := by
    by_contra hgt
    have hnZ_mem : (⟨n, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
      link_mem_D_of_inner lnZ (by dsimp only; omega) (by dsimp only; omega)
    have hlen := hmax' _ hnZ_mem
    simp only [shorterLen] at hlen
    omega
  have hZ0_le : 2006 - Z ≤ 1003 := by
    by_contra hgt
    have h0Z_mem : (⟨0, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
      link_mem_D_of_inner l0Z (by dsimp only; omega) (by dsimp only; omega)
    have hlen := hmax' _ h0Z_mem
    simp only [shorterLen] at hlen
    omega
  have hsub : specialSet D' ⊆ insert (⟨0, by omega⟩, ⟨n, by omega⟩, ⟨Z, hZ2006⟩)
      (specialOnSet D' 0 n ∪ specialOnSet D' n Z ∪ specialOuterSet D' Z) := by
    intro ⟨u, v, w⟩ ht
    rw [mem_specialSet] at ht
    simp only [Finset.mem_insert, Finset.mem_union]
    by_cases h_eq : (u, v, w) = (⟨0, by omega⟩, ⟨n, by omega⟩, ⟨Z, hZ2006⟩)
    · left; exact h_eq
    · right
      rcases ht with ⟨⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
      dsimp only at huv hvw
      by_cases hw_le_n : w.val ≤ n
      · left; left
        rw [mem_specialOnSet]
        exact ⟨Nat.zero_le _, hw_le_n, ⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
      · by_cases hu_ge_n : n ≤ u.val
        · by_cases hw_le_Z : w.val ≤ Z
          · left; right
            rw [mem_specialOnSet]
            exact ⟨hu_ge_n, hw_le_Z, ⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
          · by_cases hu_ge_Z : Z ≤ u.val
            · right
              rw [mem_specialOuterSet]
              exact ⟨Or.inl hu_ge_Z, ⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
            · exfalso
              have h0Z_mem : (⟨0, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
                link_mem_D_of_inner l0Z (by dsimp only; omega) (by dsimp only; omega)
              have huw_mem : (u, w) ∈ D' :=
                link_mem_D_of_inner luw (by omega) (by omega)
              have hne : (u, w) ≠ (⟨0, by omega⟩, ⟨Z, hZ2006⟩) := by
                intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
              have hnc := hD'.2.2 (u, w) huw_mem _ h0Z_mem hne
              simp only [crosses] at hnc; omega
        · by_cases hu0 : u.val = 0
          · by_cases hwZ : w.val = Z
            · by_cases hv_lt_n : v.val < n
              · exfalso
                have hvw_mem : (v, w) ∈ D' := link_mem_D_of_inner lvw (by omega) (by omega)
                have hne : (v, w) ≠ (⟨0, by omega⟩, ⟨n, by omega⟩) := by
                  intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                  have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
                have hnc := hD'.2.2 (v, w) hvw_mem _ h0n_mem hne
                simp only [crosses] at hnc; omega
              · by_cases hv_gt_n : n < v.val
                · exfalso
                  have huv_mem : (u, v) ∈ D' := link_mem_D_of_inner luv (by omega) (by omega)
                  have hnZ_mem : (⟨n, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
                    link_mem_D_of_inner lnZ (by dsimp only; omega) (by dsimp only; omega)
                  have hne2 : (u, v) ≠ (⟨n, by omega⟩, ⟨Z, hZ2006⟩) := by
                    intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                    have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
                  have hnc2 := hD'.2.2 (u, v) huv_mem _ hnZ_mem hne2
                  simp only [crosses] at hnc2; omega
                · exfalso; apply h_eq; ext <;> dsimp only <;> omega
            · by_cases hw_lt_Z : w.val < Z
              · exfalso
                have huw_mem : (u, w) ∈ D' := link_mem_D_of_inner luw (by omega) (by omega)
                have hnZ_mem : (⟨n, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
                  link_mem_D_of_inner lnZ (by dsimp only; omega) (by dsimp only; omega)
                have hne : (u, w) ≠ (⟨n, by omega⟩, ⟨Z, hZ2006⟩) := by
                  intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                  have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
                have hnc := hD'.2.2 (u, w) huw_mem _ hnZ_mem hne
                simp only [crosses] at hnc; omega
              · right
                rw [mem_specialOuterSet]
                by_cases hv_ge_Z : Z ≤ v.val
                · exact ⟨Or.inr ⟨hu0, hv_ge_Z⟩, ⟨huv, hvw, luv, lvw, luw⟩, hiso, hgood⟩
                · exfalso
                  by_cases hv_lt_n : v.val < n
                  · have hvw_mem : (v, w) ∈ D' := link_mem_D_of_inner lvw (by omega) (by omega)
                    have hne : (v, w) ≠ (⟨0, by omega⟩, ⟨n, by omega⟩) := by
                      intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                      have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
                    have hnc := hD'.2.2 (v, w) hvw_mem _ h0n_mem hne
                    simp only [crosses] at hnc; omega
                  · have h0Z_mem : (⟨0, by omega⟩, ⟨Z, hZ2006⟩) ∈ D' :=
                      link_mem_D_of_inner l0Z (by dsimp only; omega) (by dsimp only; omega)
                    have hvw_mem : (v, w) ∈ D' := link_mem_D_of_inner lvw (by omega) (by omega)
                    have hne : (v, w) ≠ (⟨0, by omega⟩, ⟨Z, hZ2006⟩) := by
                      intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
                      have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
                    have hnc := hD'.2.2 (v, w) hvw_mem _ h0Z_mem hne
                    simp only [crosses] at hnc; omega
          · exfalso
            have huw_mem : (u, w) ∈ D' := link_mem_D_of_inner luw (by omega) (by omega)
            have hne : (u, w) ≠ (⟨0, by omega⟩, ⟨n, by omega⟩) := by
              intro h; have h1 := congrArg Fin.val (Prod.mk.inj h).1
              have h2 := congrArg Fin.val (Prod.mk.inj h).2; dsimp only at h1 h2; omega
            have hnc := hD'.2.2 (u, w) huw_mem _ h0n_mem hne
            simp only [crosses] at hnc; omega
  have h1 : 2 * (specialOnSet D' 0 n).card ≤ n :=
    specialOn_le D' hD'.2.2 n hn1003 0 n (by omega) rfl
  have h2 : 2 * (specialOnSet D' n Z).card ≤ Z - n :=
    specialOn_le D' hD'.2.2 (Z - n) hZn_le n Z (by omega) rfl
  have h3 : 2 * (specialOuterSet D' Z).card ≤ 2006 - Z :=
    specialOuterSet_le hD' hZ0_le hZ2006
  have h_sum_le : 2 * ((specialOnSet D' 0 n).card + (specialOnSet D' n Z).card +
      (specialOuterSet D' Z).card) ≤ 2006 := by omega
  rw [← hsc, specialCount_eq_card]
  by_cases htop : (⟨0, by omega⟩, ⟨n, by omega⟩, ⟨Z, hZ2006⟩) ∈ specialSet D'
  · rw [mem_specialSet] at htop
    rcases htop with ⟨_, _, hgood⟩
    simp only [twoGoodSides, good] at hgood
    have hcard : (specialSet D').card ≤ 1 + (specialOnSet D' 0 n).card +
        (specialOnSet D' n Z).card + (specialOuterSet D' Z).card := by
      calc (specialSet D').card ≤
            (insert (⟨0, by omega⟩, ⟨n, by omega⟩, ⟨Z, hZ2006⟩)
              (specialOnSet D' 0 n ∪ specialOnSet D' n Z ∪ specialOuterSet D' Z)).card :=
            Finset.card_le_card hsub
        _ ≤ (specialOnSet D' 0 n ∪ specialOnSet D' n Z ∪ specialOuterSet D' Z).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (specialOnSet D' 0 n).card + (specialOnSet D' n Z).card +
              (specialOuterSet D' Z).card + 1 := by
            have c1 := Finset.card_union_le
              (specialOnSet D' 0 n ∪ specialOnSet D' n Z) (specialOuterSet D' Z)
            have c2 := Finset.card_union_le (specialOnSet D' 0 n) (specialOnSet D' n Z)
            omega
        _ = 1 + (specialOnSet D' 0 n).card + (specialOnSet D' n Z).card +
              (specialOuterSet D' Z).card := by omega
    omega
  · have hsub2 : specialSet D' ⊆
        specialOnSet D' 0 n ∪ specialOnSet D' n Z ∪ specialOuterSet D' Z := by
      intro x hx
      have := hsub hx
      simp only [Finset.mem_insert] at this
      rcases this with rfl | hx'
      · exact absurd hx htop
      · exact hx'
    have hcard : (specialSet D').card ≤ (specialOnSet D' 0 n).card +
        (specialOnSet D' n Z).card + (specialOuterSet D' Z).card := by
      calc (specialSet D').card ≤
            (specialOnSet D' 0 n ∪ specialOnSet D' n Z ∪ specialOuterSet D' Z).card :=
            Finset.card_le_card hsub2
        _ ≤ (specialOnSet D' 0 n).card + (specialOnSet D' n Z).card +
              (specialOuterSet D' Z).card := by
            have c1 := Finset.card_union_le
              (specialOnSet D' 0 n ∪ specialOnSet D' n Z) (specialOuterSet D' Z)
            have c2 := Finset.card_union_le (specialOnSet D' 0 n) (specialOnSet D' n Z)
            omega
    omega

public theorem imo_2006_p2 : statement :=
  ⟨⟨D0, D0_triangulation, D0_specialCount⟩, specialCount_le_1003⟩

end Imo2006P2
