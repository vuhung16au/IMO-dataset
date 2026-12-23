/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2016/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2016P6` -> `Imo2016P6`; `public theorem main`
-> `public theorem imo_2016_p6`; this provenance header added.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# IMO 2016 Problem 6 — frogs on pairwise-crossing segments

## The problem

There are `n ≥ 2` line segments in the plane such that every two cross and no
three meet at a point. Geoff chooses one endpoint of each segment and places a
frog there, facing the other endpoint. He claps `n - 1` times; at each clap,
every frog jumps to the next intersection point on its segment. Prove:

(a) if `n` is odd, Geoff can choose the endpoints so that no two frogs ever
occupy the same intersection point at the same time;
(b) if `n` is even, no choice of endpoints avoids such a collision.

## Faithful encoding: actual intersection order

The order of intersection points along a segment is determined by the actual
positions of the segments; it is **not** determined by the cyclic order of
their boundary endpoints alone. The encoding below therefore uses explicit
line coordinates and the actual `x`-order of the intersection points.

Normalize a valid configuration as follows.

* Extend every segment to a line. Pairwise crossing forces the lines to be
  distinct and pairwise non-parallel; the no-three-concurrent hypothesis says
  no three lines pass through one point.
* Rotate the coordinate system so no line is vertical. Write the lines as
  `y = m i * x + b i`, with slopes ordered `m 0 < m 1 < ... < m (n - 1)`
  (relabelling the segments by increasing slope is harmless).
* Every pairwise intersection is in the interior of both segments. Hence, on
  each line, all intersection points lie strictly between the two endpoints of
  its segment; one endpoint is to the left of all these intersection points
  and the other is to the right. Choosing an endpoint is therefore choosing
  `false` (left) or `true` (right), exactly the data in `Placement n`.

Conversely, any `Config n` is realized by actual segments: choose `R` larger
than all `|interceptX i j|` and take, on line `i`, the segment between
`x = -R` and `x = R`. Then every two segments cross in their interiors, no
three are concurrent, and the left/right endpoints are the choices recorded by
`Placement n`. Thus `Config n` is a normal form for the original instances,
not a special case or a weakening.

For a placement `p` and distinct `i, j`, the frog on line `i` reaches the
intersection `P_ij` at the `c`-th clap, where `c - 1 = jumps C p i j` is the
number of intersection points strictly between its starting endpoint and
`P_ij`. Two frogs on distinct lines `i` and `j` can only meet at `P_ij` (two
lines meet in one point), and no three lines are concurrent, so every collision
is between exactly two frogs. They collide at `P_ij` iff they arrive at the
same clap, i.e. iff `jumps C p i j = jumps C p j i`. Thus the collision
predicate used in `statement` is the problem's collision predicate.

## Proof outline

For odd `n`, use the alternating placement `pOdd` (right endpoint for even
index, left endpoint for odd index). For distinct `i, j` and each other line
`k`, `xor_iff` decides whether `k` contributes to the jump count of exactly one
of `i, j`; this is the formal form of the shortlist's observation that a line
whose endpoint lies on the relevant boundary arc meets exactly one of `A_iP`
and `A_jP`. The number of such `k` is odd: when `i, j` have the same parity
these are exactly the indices strictly between `i` and `j`; when they have
opposite parity these are exactly the indices outside that interval. Both
counts are odd because `n` is odd. Hence `jumps i j + jumps j i` is odd, so
the two jump counts cannot be equal.

For even `n`, either two consecutive indices choose the same side, or the
extreme indices `0` and `n - 1` choose opposite sides (otherwise the sides
would alternate and the two boundary endpoints of each line, which are `n`
positions apart, would get the same side). In
either case, for every third line `k` the contribution to the two jump counts
is the same (`same_iff`), so the two jump counts are equal and the two frogs
collide. -/

namespace Imo2016P6

open scoped Classical

/-- A placement of the frogs: `true` means the frog starts at the right-hand
endpoint (larger `x`), `false` at the left-hand endpoint. -/
public abbrev Placement (n : ℕ) := Fin n → Bool

/-- For `i ≠ j`, the `x`-coordinate of the intersection of the lines `i` and
`j`. (The definition is total; the value at `i = j` is not used.) -/
@[expose] public noncomputable def interceptX {n : ℕ} (m b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (b j - b i) / (m i - m j)

/-- A normalized configuration of `n` lines in the plane: slope `m i` and
intercept `b i`, with slopes strictly increasing and no three lines concurrent. -/
public structure Config (n : ℕ) where
  m : Fin n → ℝ
  b : Fin n → ℝ
  slope_strict : ∀ i j : Fin n, i < j → m i < m j
  no_three_concurrent : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
    interceptX m b i j ≠ interceptX m b i k

lemma m_lt_iff {n : ℕ} (C : Config n) (i j : Fin n) : C.m i < C.m j ↔ i < j := by
  constructor
  · intro h
    by_contra hnot
    have hle : j ≤ i := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hji | hji
    · have hlt : C.m j < C.m i := C.slope_strict j i hji
      linarith
    · subst hji
      exact lt_irrefl _ h
  · exact C.slope_strict i j

lemma m_ne {n : ℕ} (C : Config n) {i j : Fin n} (hij : i ≠ j) : C.m i ≠ C.m j := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have := C.slope_strict i j hlt
    exact ne_of_lt this
  · have := C.slope_strict j i hgt
    exact ne_of_gt this

/-- The signed area determinant of the three points `(m i, b i)`. -/
@[expose] public noncomputable def det3 {n : ℕ} (m b : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (m j - m i) * (b k - b i) - (m k - m i) * (b j - b i)

lemma interceptX_sub_left {n : ℕ} (C : Config n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) :
    interceptX C.m C.b i k - interceptX C.m C.b i j =
      -det3 C.m C.b i j k / ((C.m i - C.m k) * (C.m i - C.m j)) := by
  have h1 : C.m i - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hik)
  have h2 : C.m i - C.m j ≠ 0 := sub_ne_zero.mpr (m_ne C hij)
  simp only [interceptX, det3]
  field_simp [h1, h2]
  ring

lemma interceptX_sub_right {n : ℕ} (C : Config n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) :
    interceptX C.m C.b j k - interceptX C.m C.b j i =
      det3 C.m C.b i j k / ((C.m j - C.m k) * (C.m j - C.m i)) := by
  have h1 : C.m j - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hjk)
  have h2 : C.m j - C.m i ≠ 0 := sub_ne_zero.mpr (m_ne C hij.symm)
  simp only [interceptX, det3]
  field_simp [h1, h2]
  ring

lemma det3_ne_zero {n : ℕ} (C : Config n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : det3 C.m C.b i j k ≠ 0 := by
  intro hD
  have hsub := interceptX_sub_left C hij hik
  rw [hD] at hsub
  have : interceptX C.m C.b i k - interceptX C.m C.b i j = 0 := by
    simpa using hsub
  apply C.no_three_concurrent i j k hij hik hjk
  linarith

/-- The sign of the direction in which the frog on segment `i` travels:
`+1` when it starts at the right-hand endpoint (and moves left), `-1` when it
starts at the left-hand endpoint (and moves right). -/
@[expose] public noncomputable def side {n : ℕ} (p : Placement n) (i : Fin n) : ℝ :=
  if p i then 1 else -1

/-- The intersection with line `k` lies strictly between the starting point
of the frog on line `i` and the intersection of lines `i` and `j`. -/
@[expose] public def before {n : ℕ} (C : Config n) (p : Placement n)
    (i j k : Fin n) : Prop :=
  0 < side p i * (interceptX C.m C.b i k - interceptX C.m C.b i j)

/-- The number of intersections the frog on line `i` passes before reaching
the intersection of lines `i` and `j`. Its arrival clap is `jumps + 1`. -/
@[expose] public noncomputable def jumps {n : ℕ} (C : Config n) (p : Placement n)
    (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ before C p i j k)).card

/-- Complete statement of IMO 2016 Problem 6, in the normalized line model.

Each `Config n` encodes `n` lines in general position with slopes in strictly
increasing order. Every valid configuration of pairwise-crossing segments
gives such a line configuration, and conversely every `Config n` is realized
by choosing the segments long enough; see the module docstring for the
normalization argument.

A placement chooses the left (`false`) or right (`true`) endpoint of each
segment. For distinct `i, j`, the frogs on segments `i` and `j` can only meet
at `interceptX i j`; they arrive there at the same clap exactly when
`jumps C p i j = jumps C p j i`.

Part (a): for odd `n ≥ 2` there is a placement with no colliding pair.
Part (b): for even `n ≥ 2` every placement has a colliding pair. -/
@[expose] public def statement : Prop :=
  (∀ (n : ℕ), 2 ≤ n → Odd n → ∀ C : Config n, ∃ p : Placement n,
      ∀ i j : Fin n, i ≠ j → jumps C p i j ≠ jumps C p j i) ∧
    (∀ (n : ℕ), 2 ≤ n → Even n → ∀ C : Config n, ∀ p : Placement n,
      ∃ i j : Fin n, i ≠ j ∧ jumps C p i j = jumps C p j i)

lemma side_eq_one_or_neg_one {n : ℕ} (p : Placement n) (i : Fin n) :
    side p i = 1 ∨ side p i = -1 := by
  unfold side
  split_ifs <;> simp

lemma side_ne_zero {n : ℕ} (p : Placement n) (i : Fin n) : side p i ≠ 0 := by
  rcases side_eq_one_or_neg_one p i with h | h <;> rw [h] <;> norm_num

lemma pos_iff_not_pos_iff_mul_neg {Q R : ℝ} (hQ : Q ≠ 0) (hR : R ≠ 0) :
    ((0 < Q) ↔ ¬ (0 < R)) ↔ Q * R < 0 := by
  constructor
  · intro h
    by_cases hQpos : 0 < Q
    · have hRnot : ¬ 0 < R := h.mp hQpos
      have hRneg : R < 0 := lt_of_le_of_ne (le_of_not_gt hRnot) hR
      exact (mul_neg_iff).mpr (Or.inl ⟨hQpos, hRneg⟩)
    · have hQneg : Q < 0 := lt_of_le_of_ne (le_of_not_gt hQpos) hQ
      have hRpos : 0 < R := by
        by_contra hRnot
        exact hQpos (h.mpr hRnot)
      exact (mul_neg_iff).mpr (Or.inr ⟨hQneg, hRpos⟩)
  · intro h
    rcases (mul_neg_iff).mp h with ⟨hQp, hRn⟩ | ⟨hQn, hRp⟩
    · constructor
      · intro _ hRp; linarith
      · intro _; exact hQp
    · constructor
      · intro hQp; linarith
      · intro _; linarith

/-- For three distinct lines `i, j, k`, the line `k` contributes to exactly one
of the jump counts `jumps i j` and `jumps j i` if and only if
`side p i * side p j * (m i - m k) * (m j - m k) < 0`.
This is the algebraic form of the shortlist's observation that a line `k`
meets exactly one of `A_iP` and `A_jP`: the common determinant `det3` cancels
from the signs, `side p i * side p j` records whether the two frogs start on
the same or on opposite sides, and the slope differences record whether
`m k` lies between `m i` and `m j`. -/
lemma xor_iff {n : ℕ} (C : Config n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Placement n) :
    ((before C p i j k) ↔ ¬ (before C p j i k)) ↔
      side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) < 0 := by
  have hD : det3 C.m C.b i j k ≠ 0 := det3_ne_zero C hij hik hjk
  have hmik : C.m i - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hik)
  have hmjk : C.m j - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hjk)
  have hmij : C.m i - C.m j ≠ 0 := sub_ne_zero.mpr (m_ne C hij)
  have hmji : C.m j - C.m i ≠ 0 := sub_ne_zero.mpr (m_ne C hij.symm)
  have hsi : side p i ≠ 0 := side_ne_zero p i
  have hsj : side p j ≠ 0 := side_ne_zero p j
  set s := side p i
  set t := side p j
  set D := det3 C.m C.b i j k
  set A := (C.m i - C.m k) * (C.m j - C.m k)
  set E := (C.m i - C.m j) ^ 2
  have hQ : s * (interceptX C.m C.b i k - interceptX C.m C.b i j) =
      -(s * D) / ((C.m i - C.m k) * (C.m i - C.m j)) := by
    rw [interceptX_sub_left C hij hik]; ring
  have hR : t * (interceptX C.m C.b j k - interceptX C.m C.b j i) =
      (t * D) / ((C.m j - C.m k) * (C.m j - C.m i)) := by
    rw [interceptX_sub_right C hij hjk]; ring
  have hQR : (s * (interceptX C.m C.b i k - interceptX C.m C.b i j)) *
        (t * (interceptX C.m C.b j k - interceptX C.m C.b j i)) =
      s * t * D ^ 2 / (A * E) := by
    rw [hQ, hR]
    simp only [A, E]
    field_simp [hmik, hmjk, hmij, hmji]
    ring
  have hQne : s * (interceptX C.m C.b i k - interceptX C.m C.b i j) ≠ 0 := by
    rw [hQ]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hsi hD)) (mul_ne_zero hmik hmij)
  have hRne : t * (interceptX C.m C.b j k - interceptX C.m C.b j i) ≠ 0 := by
    rw [hR]
    exact div_ne_zero (mul_ne_zero hsj hD) (mul_ne_zero hmjk hmji)
  have hAne : A ≠ 0 := by
    simp only [A]
    exact mul_ne_zero hmik hmjk
  have hEpos : 0 < E := by
    simp only [E]
    exact sq_pos_of_ne_zero hmij
  have hD2pos : 0 < D ^ 2 := by
    simp only [D]
    exact sq_pos_of_ne_zero hD
  have hDEpos : 0 < D ^ 2 * E := mul_pos hD2pos hEpos
  have hQRIff : (0 < s * (interceptX C.m C.b i k - interceptX C.m C.b i j) ↔
      ¬ 0 < t * (interceptX C.m C.b j k - interceptX C.m C.b j i)) ↔
      s * (interceptX C.m C.b i k - interceptX C.m C.b i j) *
        (t * (interceptX C.m C.b j k - interceptX C.m C.b j i)) < 0 :=
    pos_iff_not_pos_iff_mul_neg hQne hRne
  rw [show before C p i j k = (0 < s * (interceptX C.m C.b i k - interceptX C.m C.b i j)) from rfl,
    show before C p j i k = (0 < t * (interceptX C.m C.b j k - interceptX C.m C.b j i)) from rfl]
  rw [hQRIff, hQR]
  have hdivmul : ∀ {x y : ℝ}, x / y < 0 ↔ x * y < 0 := by
    intro x y
    rw [div_neg_iff, mul_neg_iff]
  have hstep1 : (s * t * D ^ 2 / (A * E) < 0) ↔ (s * t * D ^ 2) * (A * E) < 0 :=
    hdivmul
  have hstep2 : (s * t * D ^ 2) * (A * E) = (s * t * A) * (D ^ 2 * E) := by ring
  have hstep3 : (s * t * A) * (D ^ 2 * E) < 0 ↔ s * t * A < 0 := by
    simpa using (mul_lt_mul_iff_of_pos_right (a := D ^ 2 * E) (b := s * t * A) (c := 0) hDEpos)
  have hfinal : (s * t * A < 0) ↔ s * t * (C.m i - C.m k) * (C.m j - C.m k) < 0 := by
    simp only [A]
    ring_nf
  rw [hstep1, hstep2, hstep3]
  exact hfinal

/-- The complement of `xor_iff`: line `k` contributes to both jump counts or
to neither if and only if
`0 < side p i * side p j * (m i - m k) * (m j - m k)`. -/
lemma same_iff {n : ℕ} (C : Config n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (p : Placement n) :
    ((before C p i j k) ↔ (before C p j i k)) ↔
      0 < side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) := by
  have hx := xor_iff C hij hik hjk p
  have hprod : side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) ≠ 0 := by
    have hsi : side p i ≠ 0 := side_ne_zero p i
    have hsj : side p j ≠ 0 := side_ne_zero p j
    have hmik : C.m i - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hik)
    have hmjk : C.m j - C.m k ≠ 0 := sub_ne_zero.mpr (m_ne C hjk)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hsi hsj) hmik) hmjk
  have hlogic : ((before C p i j k) ↔ (before C p j i k)) ↔
      ¬ ((before C p i j k) ↔ ¬ (before C p j i k)) := by
    tauto
  rw [hlogic, hx]
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hprod)
  · intro h
    exact not_lt.mpr (le_of_lt h)

/-- `k` lies strictly between `i` and `j` in the slope order. -/
@[expose] public def between {n : ℕ} (i j k : Fin n) : Prop :=
  (i < k ∧ k < j) ∨ (j < k ∧ k < i)

lemma sign_neg_iff_between {n : ℕ} (C : Config n) (i j k : Fin n) :
    (C.m i - C.m k) * (C.m j - C.m k) < 0 ↔ between i j k := by
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right
      exact ⟨(m_lt_iff C j k).mp (sub_neg.mp h2), (m_lt_iff C k i).mp (sub_pos.mp h1)⟩
    · left
      exact ⟨(m_lt_iff C i k).mp (sub_neg.mp h1), (m_lt_iff C k j).mp (sub_pos.mp h2)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right
      exact ⟨sub_neg.mpr ((m_lt_iff C i k).mpr h1), sub_pos.mpr ((m_lt_iff C k j).mpr h2)⟩
    · left
      exact ⟨sub_pos.mpr ((m_lt_iff C k i).mpr h2), sub_neg.mpr ((m_lt_iff C j k).mpr h1)⟩

lemma sign_pos_iff_not_between {n : ℕ} (C : Config n) {i j k : Fin n}
    (hik : i ≠ k) (hjk : j ≠ k) :
    0 < (C.m i - C.m k) * (C.m j - C.m k) ↔ ¬ between i j k := by
  have hne : (C.m i - C.m k) * (C.m j - C.m k) ≠ 0 := by
    exact mul_ne_zero (sub_ne_zero.mpr (m_ne C hik)) (sub_ne_zero.mpr (m_ne C hjk))
  have hneg := sign_neg_iff_between C i j k
  constructor
  · intro hpos hbet
    have hlt : (C.m i - C.m k) * (C.m j - C.m k) < 0 := hneg.mpr hbet
    linarith
  · intro hnb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (hneg.mp hlt) hnb
    · exact hgt

/-- The alternating placement used in part (a): start at the right endpoint
for even-indexed lines and at the left endpoint for odd-indexed lines. This is
the placement induced by marking the `2n` boundary points alternately `in`
and `out`. -/
@[expose] public def pOdd (n : ℕ) : Placement n :=
  fun i => decide (i.val % 2 = 0)

lemma side_pOdd {n : ℕ} (i : Fin n) :
    side (pOdd n) i = if i.val % 2 = 0 then 1 else -1 := by
  unfold side pOdd
  by_cases h : i.val % 2 = 0 <;> simp [h]

lemma side_pOdd_mul {n : ℕ} (i j : Fin n) :
    side (pOdd n) i * side (pOdd n) j =
      if i.val % 2 = j.val % 2 then 1 else -1 := by
  rw [side_pOdd, side_pOdd]
  rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;> simp [hi, hj]

lemma filter_xor_eq_sign {n : ℕ} (C : Config n) (p : Placement n) {i j : Fin n}
    (hij : i ≠ j) :
    (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        ((before C p i j k) ↔ ¬ (before C p j i k))))
      = (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) < 0)) := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp
  · by_cases hkj : k = j
    · subst hkj
      simp
    · have hik : i ≠ k := Ne.symm hki
      have hjk : j ≠ k := Ne.symm hkj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdom : k ≠ i ∧ k ≠ j := ⟨hki, hkj⟩
      have hx := xor_iff C hij hik hjk p
      tauto

lemma odd_sum_jumps_of_odd_xor {n : ℕ} (C : Config n) (p : Placement n) {i j : Fin n}
    (hS : Odd (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        ((before C p i j k) ↔ ¬ (before C p j i k)))).card) :
    Odd (jumps C p i j + jumps C p j i) := by
  let A : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ before C p i j k)
  let B : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => k ≠ j ∧ k ≠ i ∧ before C p j i k)
  let S : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
      ((before C p i j k) ↔ ¬ (before C p j i k)))
  have hA : jumps C p i j = A.card := rfl
  have hB : jumps C p j i = B.card := rfl
  have hS_eq : S = (A \ B) ∪ (B \ A) := by
    ext k
    simp only [S, A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_sdiff] at hk1 hk2
    exact hk1.2 hk2.1
  have hS_card : S.card = (A \ B).card + (B \ A).card := by
    rw [hS_eq, Finset.card_union_of_disjoint hdisj]
  have hAcard : (A \ B).card + (A ∩ B).card = A.card :=
    Finset.card_sdiff_add_card_inter A B
  have hBcard : (B \ A).card + (B ∩ A).card = B.card :=
    Finset.card_sdiff_add_card_inter B A
  have hcomm : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
  have htotal : A.card + B.card = S.card + 2 * (A ∩ B).card := by
    rw [hS_card, ← hAcard, ← hBcard, hcomm]
    ring
  rw [hA, hB, htotal]
  change Odd S.card at hS
  rw [Nat.odd_iff] at hS ⊢
  rw [Nat.add_mod, hS]
  have h2 : (2 * (A ∩ B).card) % 2 = 0 := by omega
  rw [h2]

lemma ne_jumps_of_odd_sum {n : ℕ} (C : Config n) (p : Placement n) {i j : Fin n}
    (hodd : Odd (jumps C p i j + jumps C p j i)) :
    jumps C p i j ≠ jumps C p j i := by
  intro heq
  have h2 : (jumps C p i j + jumps C p j i) % 2 = 0 := by
    rw [heq, ← two_mul]
    omega
  have h1 : (jumps C p i j + jumps C p j i) % 2 = 1 := Nat.odd_iff.mp hodd
  omega

lemma filter_between_eq_Ioo {n : ℕ} (i j : Fin n) :
    (Finset.univ.filter (fun k : Fin n => between i j k))
      = Finset.Ioo i j ∪ Finset.Ioo j i := by
  ext k
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioo, Finset.mem_Ioo]
  simp only [Finset.mem_univ, true_and, between]

lemma odd_card_between {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hpar : i.val % 2 = j.val % 2) :
    Odd ((Finset.univ.filter (fun k : Fin n => between i j k)).card) := by
  rw [filter_between_eq_Ioo, Finset.card_union_of_disjoint]
  · rw [Fin.card_Ioo, Fin.card_Ioo]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hzero : (i : ℕ) - (j : ℕ) - 1 = 0 := by omega
      rw [hzero, add_zero, Nat.odd_iff]
      have hi := Nat.mod_two_eq_zero_or_one (i : ℕ)
      have hj := Nat.mod_two_eq_zero_or_one (j : ℕ)
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega
    · have hzero : (j : ℕ) - (i : ℕ) - 1 = 0 := by omega
      rw [hzero, zero_add, Nat.odd_iff]
      have hi := Nat.mod_two_eq_zero_or_one (i : ℕ)
      have hj := Nat.mod_two_eq_zero_or_one (j : ℕ)
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ioo] at hk1 hk2
    exact lt_asymm hk1.2 hk2.1

lemma filter_not_between_eq {n : ℕ} {i j : Fin n} (hlt : i < j) :
    (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ ¬ between i j k))
      = Finset.Iio i ∪ Finset.Ioi j := by
  ext k
  rw [Finset.mem_filter, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]
  simp only [Finset.mem_univ, true_and, between]
  constructor
  · rintro ⟨hki, hkj, hnb⟩
    by_cases hk : k < i
    · exact Or.inl hk
    · right
      have hle : i ≤ k := le_of_not_gt hk
      have hik : i < k := lt_of_le_of_ne hle (Ne.symm hki)
      have hnotkj : ¬ k < j := by
        intro hkjlt
        exact hnb (Or.inl ⟨hik, hkjlt⟩)
      have hjk : j ≤ k := le_of_not_gt hnotkj
      exact lt_of_le_of_ne hjk (Ne.symm hkj)
  · rintro (hki | hjk)
    · refine ⟨ne_of_lt hki, ne_of_lt (lt_trans hki hlt), ?_⟩
      rintro (⟨hik, _⟩ | ⟨hjk, hki2⟩)
      · exact lt_asymm hki hik
      · exact lt_asymm hlt (lt_trans hjk hki2)
    · refine ⟨ne_of_gt (lt_trans hlt hjk), ne_of_gt hjk, ?_⟩
      rintro (⟨_, hkjlt⟩ | ⟨_, hki2⟩)
      · exact lt_asymm hjk hkjlt
      · exact lt_asymm hki2 (lt_trans hlt hjk)

lemma odd_card_not_between {n : ℕ} (hn : Odd n) {i j : Fin n} (hij : i ≠ j)
    (hpar : i.val % 2 ≠ j.val % 2) :
    Odd ((Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ ¬ between i j k)).card) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [filter_not_between_eq hlt, Finset.card_union_of_disjoint]
    · rw [Fin.card_Iio, Fin.card_Ioi, Nat.odd_iff]
      have hi := Nat.mod_two_eq_zero_or_one (i : ℕ)
      have hj := Nat.mod_two_eq_zero_or_one (j : ℕ)
      have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
      have hjlt : (j : ℕ) < n := j.isLt
      have hilt : (i : ℕ) < (j : ℕ) := hlt
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at hk1 hk2
      exact lt_asymm hk1 (lt_trans hlt hk2)
  · -- j < i
    have hset : (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ ¬ between i j k))
        = Finset.Iio j ∪ Finset.Ioi i := by
      ext k
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]
      simp only [Finset.mem_univ, true_and, between]
      constructor
      · rintro ⟨hki, hkj, hnb⟩
        by_cases hk : k < j
        · exact Or.inl hk
        · right
          have hle : j ≤ k := le_of_not_gt hk
          have hjk : j < k := lt_of_le_of_ne hle (Ne.symm hkj)
          have hnotki : ¬ k < i := by
            intro hkilt
            exact hnb (Or.inr ⟨hjk, hkilt⟩)
          have hik : i ≤ k := le_of_not_gt hnotki
          exact lt_of_le_of_ne hik (Ne.symm hki)
      · rintro (hkj | hki)
        · refine ⟨ne_of_lt (lt_trans hkj hgt), ne_of_lt hkj, ?_⟩
          rintro (⟨hik, hkjlt⟩ | ⟨hjk, _⟩)
          · exact lt_asymm (lt_trans hgt hik) hkjlt
          · exact lt_asymm hkj hjk
        · refine ⟨ne_of_gt hki, ne_of_gt (lt_trans hgt hki), ?_⟩
          rintro (⟨hik, hkjlt⟩ | ⟨hjk, hki2⟩)
          · exact lt_asymm (lt_trans hgt hki) hkjlt
          · exact lt_asymm hki hki2
    rw [hset, Finset.card_union_of_disjoint]
    · rw [Fin.card_Iio, Fin.card_Ioi, Nat.odd_iff]
      have hi := Nat.mod_two_eq_zero_or_one (i : ℕ)
      have hj := Nat.mod_two_eq_zero_or_one (j : ℕ)
      have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
      have hilt : (i : ℕ) < n := i.isLt
      have hjlt : (j : ℕ) < (i : ℕ) := hgt
      rcases hi with hi | hi <;> rcases hj with hj | hj <;> omega
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at hk1 hk2
      exact lt_asymm hk1 (lt_trans hgt hk2)

lemma filter_sign_one_eq_between {n : ℕ} (C : Config n) (p : Placement n) {i j : Fin n}
    (hsp : side p i * side p j = 1) :
    (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) < 0))
      = (Finset.univ.filter (fun k : Fin n => between i j k)) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, _, hlt⟩
    rw [hsp, one_mul] at hlt
    exact (sign_neg_iff_between C i j k).mp hlt
  · intro hbet
    have hki : k ≠ i := by
      rcases hbet with ⟨hik, _⟩ | ⟨_, hki⟩
      · exact ne_of_gt hik
      · exact ne_of_lt hki
    have hkj : k ≠ j := by
      rcases hbet with ⟨_, hkj⟩ | ⟨hjk, _⟩
      · exact ne_of_lt hkj
      · exact ne_of_gt hjk
    refine ⟨hki, hkj, ?_⟩
    rw [hsp, one_mul]
    exact (sign_neg_iff_between C i j k).mpr hbet

lemma filter_sign_neg_one_eq_not_between {n : ℕ} (C : Config n) (p : Placement n)
    {i j : Fin n} (hsp : side p i * side p j = -1) :
    (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        side p i * side p j * (C.m i - C.m k) * (C.m j - C.m k) < 0))
      = (Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧ ¬ between i j k)) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hki, hkj, hlt⟩
    refine ⟨hki, hkj, ?_⟩
    rw [hsp] at hlt
    have hpos : 0 < (C.m i - C.m k) * (C.m j - C.m k) := by linarith
    exact (sign_pos_iff_not_between C (Ne.symm hki) (Ne.symm hkj)).mp hpos
  · rintro ⟨hki, hkj, hnb⟩
    refine ⟨hki, hkj, ?_⟩
    rw [hsp]
    have hpos : 0 < (C.m i - C.m k) * (C.m j - C.m k) :=
      (sign_pos_iff_not_between C (Ne.symm hki) (Ne.symm hkj)).mpr hnb
    linarith

/-- Under the alternating placement `pOdd` and with `n` odd, an odd number of
lines `k` contribute to exactly one of `jumps i j` and `jumps j i`. When `i, j`
have the same parity these are exactly the lines whose slopes lie strictly
between `m i` and `m j`; when they have opposite parity these are exactly the
lines whose slopes lie outside that interval. Both counts are odd because `n`
is odd. -/
lemma odd_xor_set_pOdd {n : ℕ} (C : Config n) (hn : Odd n) {i j : Fin n} (hij : i ≠ j) :
    Odd ((Finset.univ.filter (fun k : Fin n => k ≠ i ∧ k ≠ j ∧
        ((before C (pOdd n) i j k) ↔ ¬ (before C (pOdd n) j i k)))).card) := by
  rw [filter_xor_eq_sign C (pOdd n) hij]
  by_cases hpar : i.val % 2 = j.val % 2
  · have hsp : side (pOdd n) i * side (pOdd n) j = 1 := by
      rw [side_pOdd_mul i j]
      simp [hpar]
    rw [filter_sign_one_eq_between C (pOdd n) hsp]
    exact odd_card_between hij hpar
  · have hsp : side (pOdd n) i * side (pOdd n) j = -1 := by
      rw [side_pOdd_mul i j]
      simp [hpar]
    rw [filter_sign_neg_one_eq_not_between C (pOdd n) hsp]
    exact odd_card_not_between hn hij hpar

/-- Part (a): for odd `n`, the alternating placement `pOdd` is collision-free.
For every pair `i ≠ j`, the two jump counts have an odd sum and hence cannot
be equal. -/
lemma odd_case {n : ℕ} (C : Config n) (hn : Odd n) :
    ∃ p : Placement n, ∀ i j : Fin n, i ≠ j → jumps C p i j ≠ jumps C p j i := by
  refine ⟨pOdd n, ?_⟩
  intro i j hij
  exact ne_jumps_of_odd_sum C (pOdd n)
    (odd_sum_jumps_of_odd_xor C (pOdd n) (odd_xor_set_pOdd C hn hij))

/-- A binary sequence whose consecutive terms differ alternates; hence its
`m`-th term equals its first term exactly when `m` is even. -/
lemma eq_zero_of_alternating {b : ℕ → Bool} :
    ∀ m : ℕ, (∀ k < m, b k ≠ b (k + 1)) → (b m = b 0 ↔ Even m) := by
  intro m
  induction m with
  | zero =>
      intro _
      simp
  | succ m ih =>
      intro h
      have h' : ∀ k < m, b k ≠ b (k + 1) := fun k hk => h k (Nat.lt_succ_of_lt hk)
      have hIH := ih h'
      have hlast : b m ≠ b (m + 1) := h m (Nat.lt_succ_self m)
      have hnot : b (m + 1) = !b m := by
        cases hbm : b m <;> cases hbn : b (m + 1) <;> simp_all
      rw [Nat.even_add_one]
      constructor
      · intro hEq hEm
        have hbm0 : b m = b 0 := hIH.mpr hEm
        rw [hnot, hbm0] at hEq
        cases b 0 <;> simp_all
      · intro hNotEm
        have hbm_ne : b m ≠ b 0 := fun hEq => hNotEm (hIH.mp hEq)
        have hbm_not : b m = !b 0 := by
          cases hbm : b m <;> cases hb0 : b 0 <;> simp_all
        rw [hnot, hbm_not]
        cases b 0 <;> simp

/-- In a binary placement sequence with `n` even, if the extreme sides `p 0`
and `p (n - 1)` agree, then two consecutive indices choose the same side.
Otherwise every consecutive pair would differ, the sequence would alternate,
and the sides `n - 1` apart (an odd distance) would be opposite. -/
lemma exists_adjacent_of_endpoints_eq {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n)
    (p : Placement n)
    (hEnds : p ⟨0, by omega⟩ = p ⟨n - 1, by omega⟩) :
    ∃ i : Fin n, ∃ hi : i.val + 1 < n, p i = p ⟨i.val + 1, hi⟩ := by
  have h0 : 0 < n := by omega
  have hlast : n - 1 < n := by omega
  let b : ℕ → Bool := fun k => if hk : k < n then p ⟨k, hk⟩ else false
  have hb0 : b 0 = p ⟨0, h0⟩ := by
    simp [b, h0]
  have hbn : b (n - 1) = p ⟨n - 1, hlast⟩ := by
    simp [b, hlast]
  have hbeq : b (n - 1) = b 0 := by
    rw [hb0, hbn]
    exact hEnds.symm
  have hn' : Even ((n - 1) + 1) := by
    have : n = (n - 1) + 1 := by omega
    rwa [this] at hn
  have hnotEven : ¬ Even (n - 1) := Nat.even_add_one.mp hn'
  have hex : ∃ k < n - 1, b k = b (k + 1) := by
    by_contra h
    push Not at h
    have hEven : Even (n - 1) := (eq_zero_of_alternating (n - 1) h).mp hbeq
    exact hnotEven hEven
  obtain ⟨k, hklt, hkEq⟩ := hex
  have hkn : k < n := by omega
  have hk1n : k + 1 < n := by omega
  refine ⟨⟨k, hkn⟩, hk1n, ?_⟩
  have hbk : b k = p ⟨k, hkn⟩ := by simp [b, hkn]
  have hbk1 : b (k + 1) = p ⟨k + 1, hk1n⟩ := by simp [b, hk1n]
  rw [hbk, hbk1] at hkEq
  exact hkEq

lemma jumps_eq_of_before_iff {n : ℕ} (C : Config n) (p : Placement n) {i j : Fin n}
    (h : ∀ k : Fin n, k ≠ i → k ≠ j → (before C p i j k ↔ before C p j i k)) :
    jumps C p i j = jumps C p j i := by
  unfold jumps
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hki, hkj, hb⟩
    exact ⟨hkj, hki, (h k hki hkj).mp hb⟩
  · rintro ⟨hkj, hki, hb⟩
    exact ⟨hki, hkj, (h k hki hkj).mpr hb⟩

lemma side_mul_self {n : ℕ} (p : Placement n) (i : Fin n) : side p i * side p i = 1 := by
  rcases side_eq_one_or_neg_one p i with h | h <;> rw [h] <;> norm_num

/-- Part (b): for even `n`, every placement of every configuration has a
colliding pair. If two consecutive indices choose the same side, no third line
contributes to exactly one of the two jump counts. Otherwise the two extreme
indices `0` and `n - 1` choose opposite sides; in that case, too, no third
line contributes to exactly one count. In both cases `jumps i j = jumps j i`. -/
lemma even_case {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) (C : Config n) (p : Placement n) :
    ∃ i j : Fin n, i ≠ j ∧ jumps C p i j = jumps C p j i := by
  have h0 : 0 < n := by omega
  have hlast : n - 1 < n := by omega
  by_cases hEnds : p ⟨0, h0⟩ = p ⟨n - 1, hlast⟩
  · obtain ⟨i, hi, hEq⟩ := exists_adjacent_of_endpoints_eq hn2 hn p hEnds
    have hij : i ≠ ⟨i.val + 1, hi⟩ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    refine ⟨i, ⟨i.val + 1, hi⟩, hij, ?_⟩
    have hEqside : side p i = side p ⟨i.val + 1, hi⟩ := by
      unfold side
      rw [hEq]
    have hside1 : side p i * side p ⟨i.val + 1, hi⟩ = 1 := by
      rw [hEqside, side_mul_self]
    apply jumps_eq_of_before_iff C p
    intro k hki hkj
    apply (same_iff C hij (Ne.symm hki) (Ne.symm hkj) p).mpr
    rw [hside1]
    have hnb : ¬ between i ⟨i.val + 1, hi⟩ k := by
      rintro (⟨hik, hkjlt⟩ | ⟨hjk, hki_lt⟩)
      · have h1 : i.val < k.val := hik
        have h2 : k.val < i.val + 1 := hkjlt
        omega
      · have h1 : i.val + 1 < k.val := hjk
        have h2 : k.val < i.val := hki_lt
        omega
    have hpos := (sign_pos_iff_not_between C (Ne.symm hki) (Ne.symm hkj)).mpr hnb
    linarith
  · let i : Fin n := ⟨0, h0⟩
    let j : Fin n := ⟨n - 1, hlast⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      simp [i, j] at hv
      omega
    refine ⟨i, j, hij, ?_⟩
    have hside_neg : side p i * side p j = -1 := by
      simp only [side]
      have hne : p i ≠ p j := hEnds
      cases hpi : p i <;> cases hpj : p j <;> simp_all
    apply jumps_eq_of_before_iff C p
    intro k hki hkj
    apply (same_iff C hij (Ne.symm hki) (Ne.symm hkj) p).mpr
    have hbet : between i j k := by
      left
      constructor
      · show (0 : ℕ) < k.val
        have hk0 : k.val ≠ 0 := by
          intro h
          apply hki
          apply Fin.ext
          simpa [i] using h
        omega
      · show k.val < n - 1
        have hkn : k.val ≠ n - 1 := by
          intro h
          apply hkj
          apply Fin.ext
          simpa [j] using h
        have hklt : k.val < n := k.isLt
        omega
    have hneg := (sign_neg_iff_between C i j k).mpr hbet
    rw [hside_neg]
    linarith

public theorem imo_2016_p6 : statement := by
  constructor
  · intro n _ hn C
    exact odd_case C hn
  · intro n hn2 hn C p
    exact even_case hn2 hn C p

end Imo2016P6
