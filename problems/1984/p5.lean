/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1984/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1984P5` -> `Imo1984P5`; `public theorem main`
-> `public theorem imo_1984_p5`; this provenance header added.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

open scoped BigOperators RealInnerProductSpace

namespace Imo1984P5

/-- The Euclidean plane, represented by the complex numbers. -/
public abbrev Plane := ℂ

/-- The cyclic successor of the vertex `k`. For `n = 0` the function is
vacuous; the statement only uses `n ≥ 4`. -/
@[expose] public def nextIdx (n : ℕ) (k : Fin n) : Fin n :=
  if h : n = 0 then k
  else ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

/-- The signed area cross product in the complex plane. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The vertices `P₀, …, P_{n-1}` form a strictly convex polygon in the
cyclic order `0, 1, …, n - 1`, in either orientation: every non-adjacent
vertex lies strictly on the same side of every directed side. -/
@[expose] public def isConvexPolygon (n : ℕ) (P : Fin n → Plane) : Prop :=
  (∀ i j : Fin n,
      j ≠ i → j ≠ nextIdx n i →
        0 < cross (P (nextIdx n i) - P i) (P j - P i)) ∨
    ∀ i j : Fin n,
      j ≠ i → j ≠ nextIdx n i →
        cross (P (nextIdx n i) - P i) (P j - P i) < 0

/-- The unordered pair `{i, j}` is a diagonal of the cyclic `n`-gon: the
two indices are distinct and not adjacent in cyclic order. -/
@[expose] public def isDiagonalIdx (n : ℕ) (i j : Fin n) : Prop :=
  i.val < j.val ∧ j ≠ nextIdx n i ∧ i ≠ nextIdx n j

/-- The sum of the lengths of all diagonals of the polygon. -/
@[expose] public noncomputable def diagonalSum (n : ℕ) (P : Fin n → Plane) : ℝ :=
  by
    classical
    exact ∑ i : Fin n, ∑ j : Fin n,
      if isDiagonalIdx n i j then ‖P i - P j‖ else 0

/-- The perimeter of the polygon. -/
@[expose] public noncomputable def perimeter (n : ℕ) (P : Fin n → Plane) : ℝ :=
  ∑ i : Fin n, ‖P (nextIdx n i) - P i‖

/-- Complete statement of IMO 1984 Problem 5.

For every integer `n > 3` and every plane convex `n`-gon, with `d` the sum
of the lengths of all diagonals and `p` its perimeter,
`n - 3 < 2d/p < [n/2][(n+1)/2] - 2`. The brackets `[·]` are encoded by
natural-number division (`n / 2`) and `(n + 1) / 2`, coerced to `ℝ`.
Vertices are listed cyclically; a diagonal is an unordered non-adjacent
pair, counted once. Convexity is strict convexity in either orientation. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ P : Fin n → Plane,
    isConvexPolygon n P →
      let d := diagonalSum n P
      let p := perimeter n P
      (n : ℝ) - 3 < 2 * d / p ∧
        2 * d / p <
          (((n / 2 : ℕ) : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) - 2)


/-! ### Proof-stage auxiliary lemmas -/

/-- The orientation of an ordered triple of points. -/
private def orient (A B C : Plane) : ℝ := cross (B - A) (C - A)

private lemma orient_sum (A B C D : Plane) :
    orient A B C + orient C D A = orient A B D + orient C D B := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Cramer's-rule identity for the intersection of the diagonals of a convex
quadrilateral, in raw (undivided) form. -/
private lemma inter_identity_raw (A B C D : Plane) :
    ((orient A B D : ℝ) : ℂ) * (C - A) - ((orient A B C : ℝ) : ℂ) * (D - B) =
      ((orient A B C + orient C D A : ℝ) : ℂ) * (B - A) := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  apply Complex.ext <;> simp <;> ring

/-- Strict triangle inequality in the complex plane: if two vectors are not
parallel, their sum has strictly smaller norm than the sum of the norms. -/
private lemma norm_add_lt_of_cross_ne (u v : Plane) (h : cross u v ≠ 0) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hu0 : u ≠ 0 := by
    intro h0; apply h; rw [h0]; simp [cross]
  have hv0 : v ≠ 0 := by
    intro h0; apply h; rw [h0]; simp [cross]
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hinner : ⟪u, v⟫ < ‖u‖ * ‖v‖ := by
    rw [inner_lt_norm_mul_iff_real]
    intro hcol
    apply h
    have hre : u.re * ‖v‖ = v.re * ‖u‖ := by
      have := congrArg Complex.re hcol
      simpa [Complex.smul_re, mul_comm] using this
    have him : u.im * ‖v‖ = v.im * ‖u‖ := by
      have := congrArg Complex.im hcol
      simpa [Complex.smul_im, mul_comm] using this
    have h1 : cross u v * ‖u‖ = 0 := by
      calc
        cross u v * ‖u‖ = u.re * v.im * ‖u‖ - u.im * v.re * ‖u‖ := by
          simp [cross]; ring
        _ = u.re * (v.im * ‖u‖) - u.im * (v.re * ‖u‖) := by ring
        _ = u.re * (u.im * ‖v‖) - u.im * (u.re * ‖v‖) := by rw [hre.symm, him.symm]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt hnu)
  have hsq : ‖u + v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    rw [norm_add_sq_real u v, add_pow_two]
    nlinarith [hinner]
  have hA : 0 ≤ ‖u + v‖ := norm_nonneg _
  have hB : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [hsq, hA, hB]

/-- The ratio `a/(a+b)` lies strictly between `0` and `1` when `a` and `b`
have the same strict sign. -/
private lemma ratio_bounds {a b : ℝ} (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)) :
    0 < a / (a + b) ∧ a / (a + b) < 1 := by
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hsum : 0 < a + b := by linarith
    constructor
    · exact div_pos ha hsum
    · rw [div_lt_one hsum]; linarith
  · have hsum : a + b < 0 := by linarith
    constructor
    · exact div_pos_of_neg_of_neg ha hsum
    · have hdiff : 1 - a / (a + b) = b / (a + b) := by
        field_simp [ne_of_lt hsum]; ring
      have hpos : 0 < b / (a + b) := div_pos_of_neg_of_neg hb hsum
      linarith

/-- The key quadrilateral inequality: if `A,B,C,D` are in convex position
with the same orientation for the four displayed triples, then the diagonals
`AC` and `BD` have total length strictly greater than the opposite sides
`AB` and `CD`. -/
private lemma quad_diag_ineq (A B C D : Plane)
    (hsign : (0 < orient A B C ∧ 0 < orient A B D ∧ 0 < orient C D A ∧ 0 < orient C D B) ∨
      (orient A B C < 0 ∧ orient A B D < 0 ∧ orient C D A < 0 ∧ orient C D B < 0)) :
    ‖C - A‖ + ‖D - B‖ > ‖B - A‖ + ‖D - C‖ := by
  let u1 := orient A B C
  let u2 := orient A B D
  let u3 := orient C D A
  let u4 := orient C D B
  let den := u1 + u3
  have hden_eq : den = u2 + u4 := by
    dsimp [den, u1, u2, u3, u4]
    exact orient_sum A B C D
  have hsame : (0 < u1 ∧ 0 < u2 ∧ 0 < u3 ∧ 0 < u4) ∨
      (u1 < 0 ∧ u2 < 0 ∧ u3 < 0 ∧ u4 < 0) := by
    simpa [u1, u2, u3, u4] using hsign
  have hu1_ne : u1 ≠ 0 := by rcases hsame with h | h <;> linarith [h.1]
  have hu2_ne : u2 ≠ 0 := by rcases hsame with h | h <;> linarith [h.2.1]
  have hu3_ne : u3 ≠ 0 := by rcases hsame with h | h <;> linarith [h.2.2.1]
  have hu4_ne : u4 ≠ 0 := by rcases hsame with h | h <;> linarith [h.2.2.2]
  have hden_ne : den ≠ 0 := by
    rcases hsame with h | h
    · have : 0 < den := by dsimp [den]; linarith [h.1, h.2.2.1]
      linarith
    · have : den < 0 := by dsimp [den]; linarith [h.1, h.2.2.1]
      linarith
  let t := u2 / den
  let s := u1 / den
  have ht_bounds : 0 < t ∧ t < 1 := by
    dsimp [t]
    rw [hden_eq]
    apply ratio_bounds
    rcases hsame with h | h
    · exact Or.inl ⟨h.2.1, h.2.2.2⟩
    · exact Or.inr ⟨h.2.1, h.2.2.2⟩
  have hs_bounds : 0 < s ∧ s < 1 := by
    dsimp [s, den]
    apply ratio_bounds
    rcases hsame with h | h
    · exact Or.inl ⟨h.1, h.2.2.1⟩
    · exact Or.inr ⟨h.1, h.2.2.1⟩
  have ht0 : 0 < t := ht_bounds.1
  have ht1 : t < 1 := ht_bounds.2
  have hs0 : 0 < s := hs_bounds.1
  have hs1 : s < 1 := hs_bounds.2
  let K : Plane := A + ((t : ℝ) : ℂ) * (C - A)
  have hKA : K - A = ((t : ℝ) : ℂ) * (C - A) := by dsimp [K]; ring
  have hKC : C - K = ((1 - t : ℝ) : ℂ) * (C - A) := by dsimp [K]; push_cast; ring
  have hid : ((t : ℝ) : ℂ) * (C - A) - ((s : ℝ) : ℂ) * (D - B) = B - A := by
    have hraw : ((u2 : ℝ) : ℂ) * (C - A) - ((u1 : ℝ) : ℂ) * (D - B) =
        ((den : ℝ) : ℂ) * (B - A) := by
      dsimp [u1, u2, u3, den]
      exact inter_identity_raw A B C D
    dsimp [t, s]
    have hdenC : ((den : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_ne
    rw [Complex.ofReal_div, Complex.ofReal_div]
    field_simp [hdenC]
    exact hraw
  have hKB : K - B = ((s : ℝ) : ℂ) * (D - B) := by
    linear_combination hid
  have hKD : D - K = ((1 - s : ℝ) : ℂ) * (D - B) := by
    have h1 : K - B = ((s : ℝ) : ℂ) * (D - B) := hKB
    calc
      D - K = (D - B) - (K - B) := by ring
      _ = (D - B) - ((s : ℝ) : ℂ) * (D - B) := by rw [h1]
      _ = ((1 - s : ℝ) : ℂ) * (D - B) := by push_cast; ring
  have hnormKA : ‖K - A‖ = t * ‖C - A‖ := by
    rw [hKA, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  have hnormCK : ‖C - K‖ = (1 - t) * ‖C - A‖ := by
    rw [hKC, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - t)]
  have hnormKB : ‖K - B‖ = s * ‖D - B‖ := by
    rw [hKB, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  have hnormDK : ‖D - K‖ = (1 - s) * ‖D - B‖ := by
    rw [hKD, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - s)]
  have hsumAC : ‖K - A‖ + ‖C - K‖ = ‖C - A‖ := by
    rw [hnormKA, hnormCK]; ring
  have hsumBD : ‖K - B‖ + ‖D - K‖ = ‖D - B‖ := by
    rw [hnormKB, hnormDK]; ring
  have hcross1 : cross (K - A) (B - K) ≠ 0 := by
    have heq : cross (K - A) (B - K) = -t * u1 := by
      dsimp [K, u1, orient]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [heq]
    exact mul_ne_zero (by linarith : -t ≠ 0) hu1_ne
  have hcross2 : cross (K - C) (D - K) ≠ 0 := by
    have heq : cross (K - C) (D - K) = (t - 1) * u3 := by
      dsimp [K, u3, orient]
      simp only [cross, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [heq]
    exact mul_ne_zero (by linarith : t - 1 ≠ 0) hu3_ne
  have htri1 : ‖B - A‖ < ‖K - A‖ + ‖K - B‖ := by
    have h := norm_add_lt_of_cross_ne (K - A) (B - K) hcross1
    have hsum : (K - A) + (B - K) = B - A := by ring
    rw [hsum, norm_sub_rev B K] at h
    exact h
  have htri2 : ‖D - C‖ < ‖C - K‖ + ‖D - K‖ := by
    have h := norm_add_lt_of_cross_ne (K - C) (D - K) hcross2
    have hsum : (K - C) + (D - K) = D - C := by ring
    rw [hsum, norm_sub_rev K C] at h
    exact h
  have hmain : ‖C - A‖ + ‖D - B‖ = (‖K - A‖ + ‖K - B‖) + (‖C - K‖ + ‖D - K‖) := by
    rw [← hsumAC, ← hsumBD]; ring
  linarith [hmain, htri1, htri2]

/-- Advance a cyclic index by `r` steps. -/
private def adv (n : ℕ) (hn : 0 < n) (i : Fin n) (r : ℕ) : Fin n :=
  ⟨(i.val + r) % n, Nat.mod_lt _ hn⟩

private lemma adv_val (n : ℕ) (hn : 0 < n) (i : Fin n) (r : ℕ) :
    (adv n hn i r).val = (i.val + r) % n := rfl

private lemma adv_adv (n : ℕ) (hn : 0 < n) (i : Fin n) (r1 r2 : ℕ) :
    adv n hn (adv n hn i r1) r2 = adv n hn i (r1 + r2) := by
  apply Fin.ext
  simp only [adv, Fin.val_mk]
  rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma adv_n (n : ℕ) (hn : 0 < n) (i : Fin n) : adv n hn i n = i := by
  apply Fin.ext
  simp only [adv, Fin.val_mk]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma adv_zero (n : ℕ) (hn : 0 < n) (i : Fin n) : adv n hn i 0 = i := by
  apply Fin.ext
  simp only [adv, Fin.val_mk, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

private lemma adv_inv (n : ℕ) (hn : 0 < n) (i : Fin n) {r : ℕ} (hr : r ≤ n) :
    adv n hn (adv n hn i r) (n - r) = i := by
  rw [adv_adv, Nat.add_sub_of_le hr, adv_n]

private lemma adv_inv' (n : ℕ) (hn : 0 < n) (i : Fin n) {r : ℕ} (hr : r ≤ n) :
    adv n hn (adv n hn i (n - r)) r = i := by
  rw [adv_adv, Nat.sub_add_cancel hr, adv_n]

private lemma add_mod_ne_self {n x r : ℕ} (hn : 0 < r) (hr : r < n) (hx : x < n) :
    (x + r) % n ≠ x := by
  intro h
  by_cases hlt : x + r < n
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hge : n ≤ x + r := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : x + r - n < n)] at h
    omega

private lemma adv_inj_val {n : ℕ} (hn : 0 < n) (i : Fin n) {r s : ℕ} (hr : r < n) (hs : s < n)
    (h : adv n hn i r = adv n hn i s) : r = s := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx : (i.val + r) % n < n := Nat.mod_lt _ hn
    have hval : (i.val + r) % n = (i.val + s) % n := by
      simpa only [adv, Fin.val_mk] using congrArg Fin.val h
    have hrewrite : (i.val + s) % n = (((i.val + r) % n) + (s - r)) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [hrewrite] at hval
    exact add_mod_ne_self (by omega : 0 < s - r) (by omega : s - r < n) hx hval.symm
  · have hx : (i.val + s) % n < n := Nat.mod_lt _ hn
    have hval : (i.val + r) % n = (i.val + s) % n := by
      simpa only [adv, Fin.val_mk] using congrArg Fin.val h
    have hrewrite : (i.val + r) % n = (((i.val + s) % n) + (r - s)) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [hrewrite] at hval
    exact add_mod_ne_self (by omega : 0 < r - s) (by omega : r - s < n) hx hval

private lemma nextIdx_eq_adv {n : ℕ} (hn : 0 < n) (i : Fin n) :
    nextIdx n i = adv n hn i 1 := by
  simp [nextIdx, adv, hn.ne']

private lemma nextIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextIdx n i ≠ i := by
  intro h
  have hval : (nextIdx n i).val = i.val := by rw [h]
  rw [nextIdx_eq_adv (by omega : 0 < n)] at hval
  simp only [adv, Fin.val_mk] at hval
  have hilt : i.val < n := i.isLt
  by_cases hc : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hc] at hval
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

private lemma nextIdx_injective {n : ℕ} (hn : 0 < n) : Function.Injective (nextIdx n) := by
  intro i j hij
  have h := congrArg (fun k => adv n hn k (n - 1)) hij
  rw [nextIdx_eq_adv hn i, nextIdx_eq_adv hn j] at h
  have hi : adv n hn (adv n hn i 1) (n - 1) = i := by
    rw [adv_adv, show 1 + (n - 1) = n by omega, adv_n]
  have hj : adv n hn (adv n hn j 1) (n - 1) = j := by
    rw [adv_adv, show 1 + (n - 1) = n by omega, adv_n]
  rw [hi, hj] at h
  exact h

private lemma nextIdx_prevIdx (n : ℕ) (hn : 0 < n) (i : Fin n) :
    nextIdx n (adv n hn i (n - 1)) = i := by
  rw [nextIdx_eq_adv hn, adv_adv, show (n - 1) + 1 = n by omega, adv_n]

/-- `j` is a vertex non-adjacent to `i`, i.e. a valid endpoint of a diagonal
from `i` (unordered adjacency: `i` is adjacent to `j` iff `j = next i` or
`i = next j`). -/
private def allowed (n : ℕ) (i j : Fin n) : Prop :=
  j ≠ i ∧ j ≠ nextIdx n i ∧ i ≠ nextIdx n j

private instance allowedDecidable (n : ℕ) (i j : Fin n) : Decidable (allowed n i j) := by
  unfold allowed
  infer_instance

private lemma allowed_comm {n : ℕ} (i j : Fin n) : allowed n i j ↔ allowed n j i := by
  simp only [allowed]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨Ne.symm h1, h3, h2⟩

private lemma filter_allowed_eq_sdiff (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    Finset.univ.filter (fun j : Fin n => allowed n i j) =
      Finset.univ \ ({i, nextIdx n i, adv n (by omega : 0 < n) i (n - 1)} : Finset (Fin n)) := by
  classical
  have hn0 : 0 < n := by omega
  let prv := adv n hn0 i (n - 1)
  have hprv : ∀ j : Fin n, i ≠ nextIdx n j ↔ j ≠ prv := by
    intro j
    constructor
    · intro hji hj
      apply hji
      rw [hj, nextIdx_prevIdx n hn0 i]
    · intro hjp h
      apply hjp
      have h' : i = adv n hn0 j 1 := by
        rwa [nextIdx_eq_adv hn0 j] at h
      have hcong := congrArg (fun k => adv n hn0 k (n - 1)) h'
      rw [adv_adv, show 1 + (n - 1) = n by omega, adv_n] at hcong
      simpa [prv] using hcong.symm
  apply Finset.ext
  intro j
  rw [Finset.mem_filter, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, allowed]
  constructor
  · rintro ⟨hji, hjn, hinj⟩
    intro hmem
    rcases hmem with h | h | h
    · exact hji h
    · exact hjn h
    · exact ((hprv j).mp hinj) h
  · intro hnot
    refine ⟨?_, ?_, ?_⟩
    · intro hji; exact hnot (Or.inl hji)
    · intro hjn; exact hnot (Or.inr (Or.inl hjn))
    · intro hinj
      have hjp : j = prv := by
        apply nextIdx_injective hn0
        rw [nextIdx_prevIdx n hn0 i, hinj]
      exact hnot (Or.inr (Or.inr hjp))

private lemma card_allowed (n : ℕ) (hn : 4 ≤ n) (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => allowed n i j)).card = n - 3 := by
  classical
  have hn0 : 0 < n := by omega
  let prv := adv n hn0 i (n - 1)
  let s : Finset (Fin n) := {i, nextIdx n i, prv}
  have hi_ne_nxt : i ≠ nextIdx n i := Ne.symm (nextIdx_ne_self (by omega : 2 ≤ n) i)
  have hi_ne_prv : i ≠ prv := by
    intro h
    have hp : i = adv n hn0 i (n - 1) := by simpa [prv] using h
    have h0 : adv n hn0 i 0 = adv n hn0 i (n - 1) := by
      rw [adv_zero]
      exact hp
    have := adv_inj_val hn0 i (r := 0) (s := n - 1) (by omega) (by omega) h0
    omega
  have hnxt_ne_prv : nextIdx n i ≠ prv := by
    intro h
    rw [nextIdx_eq_adv hn0] at h
    have := adv_inj_val hn0 i (r := 1) (s := n - 1) (by omega) (by omega) h
    omega
  have hcard_s : s.card = 3 := by
    have h1 : i ∉ ({nextIdx n i, prv} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact hi_ne_nxt h
      · exact hi_ne_prv h
    have h2 : nextIdx n i ∉ ({prv} : Finset (Fin n)) := by
      simp only [Finset.mem_singleton]
      exact hnxt_ne_prv
    dsimp [s]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_singleton]
  have hset := filter_allowed_eq_sdiff n hn i
  rw [hset]
  have hsub : s ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin, hcard_s]

/-- The diagonal length sum from vertex `i` (each unordered diagonal incident
to `i` counted once). -/
private noncomputable def D (n : ℕ) (P : Fin n → Plane) (i : Fin n) : ℝ := by
  classical
  exact ∑ j : Fin n, if allowed n i j then ‖P j - P i‖ else 0

private lemma sum_adv {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) {r : ℕ} (hr : r < n) :
    (∑ i : Fin n, f (adv n hn i r)) = ∑ i : Fin n, f i := by
  refine Finset.sum_bij' (fun i _ => adv n hn i r) (fun i _ => adv n hn i (n - r))
    ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro i _; exact Finset.mem_univ _
  · intro i _; exact adv_inv n hn i (le_of_lt hr)
  · intro i _; exact adv_inv' n hn i (le_of_lt hr)
  · intro i _; rfl

private lemma inv_adv_val (n : ℕ) (hn : 0 < n) (i : Fin n) {r : ℕ} (hr : r < n) :
    (((adv n hn i r).val + n - i.val) % n) = r := by
  have hval : (adv n hn i r).val = (i.val + r) % n := rfl
  rw [hval]
  have hi : i.val < n := i.isLt
  by_cases h : i.val + r < n
  · rw [Nat.mod_eq_of_lt h]
    have : i.val + r + n - i.val = r + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hge : n ≤ i.val + r := by omega
    rw [Nat.mod_eq_sub_mod hge]
    have hsub_lt : i.val + r - n < n := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    have : i.val + r - n + n - i.val = r := by omega
    rw [this, Nat.mod_eq_of_lt hr]

private lemma adv_inv_val (n : ℕ) (hn : 0 < n) (i : Fin n) (j : Fin n) :
    adv n hn i ((j.val + n - i.val) % n) = j := by
  apply Fin.ext
  simp only [adv, Fin.val_mk]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  rw [Nat.add_mod_mod]
  have h2 : i.val + (j.val + n - i.val) = j.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma sum_adv_range (n : ℕ) (hn : 0 < n) (i : Fin n) (f : Fin n → ℝ) :
    (∑ r ∈ Finset.range n, f (adv n hn i r)) = ∑ j : Fin n, f j := by
  refine Finset.sum_bij' (fun r _ => adv n hn i r)
    (fun j _ => (j.val + n - i.val) % n) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact Finset.mem_univ _
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro r hr; exact inv_adv_val n hn i (Finset.mem_range.mp hr)
  · intro j _; exact adv_inv_val n hn i j
  · intro r _; rfl

private lemma D_sum_eq_diagSum (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane) :
    (∑ i : Fin n, D n P i) = 2 * diagonalSum n P := by
  classical
  have hn0 : 0 < n := by omega
  have hterm : ∀ i j : Fin n,
      (if allowed n i j then ‖P j - P i‖ else 0) =
        (if isDiagonalIdx n i j then ‖P i - P j‖ else 0) +
        (if isDiagonalIdx n j i then ‖P i - P j‖ else 0) := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp [allowed, isDiagonalIdx]
    · by_cases h1 : j = nextIdx n i
      · subst h1
        simp [allowed, isDiagonalIdx]
      · by_cases h2 : i = nextIdx n j
        · subst h2
          simp [allowed, isDiagonalIdx]
        · have hall : allowed n i j := ⟨hji, h1, h2⟩
          rcases lt_trichotomy i.val j.val with hlt | heq | hgt
          · have hd1 : isDiagonalIdx n i j := ⟨hlt, h1, h2⟩
            have hd2 : ¬ isDiagonalIdx n j i := by
              intro h; have := h.1; omega
            rw [ite_eq_left hall, ite_eq_left hd1, ite_eq_right hd2, norm_sub_rev]
            ring
          · have hij : i = j := Fin.ext heq
            exact False.elim (hji hij.symm)
          · have hd1 : ¬ isDiagonalIdx n i j := by
              intro h; have := h.1; omega
            have hd2 : isDiagonalIdx n j i := ⟨hgt, h2, h1⟩
            rw [ite_eq_left hall, ite_eq_right hd1, ite_eq_left hd2, norm_sub_rev]
            ring
  have hT : (∑ i : Fin n, D n P i) =
      (∑ i : Fin n, ∑ j : Fin n, if isDiagonalIdx n i j then ‖P i - P j‖ else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if isDiagonalIdx n j i then ‖P i - P j‖ else 0) := by
    simp only [D]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact hterm i j
  have hB : (∑ i : Fin n, ∑ j : Fin n, if isDiagonalIdx n j i then ‖P i - P j‖ else 0)
      = diagonalSum n P := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h : isDiagonalIdx n a b
    · rw [ite_eq_left h, ite_eq_left h, norm_sub_rev]
    · rw [ite_eq_right h, ite_eq_right h]
  have hA : (∑ i : Fin n, ∑ j : Fin n, if isDiagonalIdx n i j then ‖P i - P j‖ else 0)
      = diagonalSum n P := rfl
  rw [hT, hA, hB]
  ring


private lemma sum_range_split (g : ℕ → ℝ) (n : ℕ) (hn : 4 ≤ n) :
    (∑ s ∈ Finset.range n, g s) =
      g 0 + g 1 + g (n - 1) + ∑ t ∈ Finset.range (n - 3), g (2 + t) := by
  have hstep1 : (∑ s ∈ Finset.range n, g s) =
      (∑ s ∈ Finset.range (n - 1), g s) + g (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  have hstep2 : (∑ s ∈ Finset.range (n - 1), g s) =
      (∑ s ∈ Finset.range 2, g s) + ∑ t ∈ Finset.range (n - 3), g (2 + t) := by
    conv_lhs => rw [show n - 1 = 2 + (n - 3) by omega]
    rw [Finset.sum_range_add]
  have hstep3 : (∑ s ∈ Finset.range 2, g s) = g 0 + g 1 := by
    simp [Finset.sum_range_succ]
  rw [hstep1, hstep2, hstep3]
  ring

/-- For each vertex, the sum of the lengths of all diagonals issuing from it
equals the sum of the arc chords over all arc lengths `2, …, n-2`. -/
private lemma sum_arc_eq_D (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane) (i : Fin n) :
    (∑ t ∈ Finset.range (n - 3),
        ‖P (adv n (by omega : 0 < n) i (2 + t)) - P i‖) = D n P i := by
  classical
  have hn0 : 0 < n := by omega
  let g : ℕ → ℝ := fun s => ‖P (adv n hn0 i s) - P i‖
  let prv := adv n hn0 i (n - 1)
  let triple : Finset (Fin n) := {i, nextIdx n i, prv}
  have hi_ne_nxt : i ≠ nextIdx n i := Ne.symm (nextIdx_ne_self (by omega : 2 ≤ n) i)
  have hi_ne_prv : i ≠ prv := by
    intro h
    have hp : i = adv n hn0 i (n - 1) := by simpa [prv] using h
    have h0 : adv n hn0 i 0 = adv n hn0 i (n - 1) := by
      rw [adv_zero]
      exact hp
    have := adv_inj_val hn0 i (r := 0) (s := n - 1) (by omega) (by omega) h0
    omega
  have hnxt_ne_prv : nextIdx n i ≠ prv := by
    intro h
    rw [nextIdx_eq_adv hn0] at h
    have := adv_inj_val hn0 i (r := 1) (s := n - 1) (by omega) (by omega) h
    omega
  have h1 : i ∉ ({nextIdx n i, prv} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hi_ne_nxt h
    · exact hi_ne_prv h
  have h2 : nextIdx n i ∉ ({prv} : Finset (Fin n)) := by
    simp only [Finset.mem_singleton]
    exact hnxt_ne_prv
  have htriple_sum : (∑ j ∈ triple, ‖P j - P i‖) =
      ‖P i - P i‖ + ‖P (nextIdx n i) - P i‖ + ‖P prv - P i‖ := by
    dsimp [triple]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    ring
  have hD_eq : D n P i = ∑ j ∈ Finset.univ \ triple, ‖P j - P i‖ := by
    dsimp [D]
    rw [← Finset.sum_filter]
    rw [filter_allowed_eq_sdiff n hn i]
  have hfull : (∑ j : Fin n, ‖P j - P i‖) =
      D n P i + (‖P i - P i‖ + ‖P (nextIdx n i) - P i‖ + ‖P prv - P i‖) := by
    have hsdiff := Finset.sum_sdiff (s₁ := triple) (s₂ := Finset.univ)
      (f := fun j : Fin n => ‖P j - P i‖) (Finset.subset_univ triple)
    rw [htriple_sum] at hsdiff
    rw [hD_eq]
    linarith [hsdiff]
  have hsum_range : (∑ s ∈ Finset.range n, g s) = ∑ j : Fin n, ‖P j - P i‖ := by
    dsimp [g]
    exact sum_adv_range n hn0 i (fun j => ‖P j - P i‖)
  have hsplit := sum_range_split g n hn
  have hg0 : g 0 = ‖P i - P i‖ := by
    dsimp [g]
    rw [adv_zero]
  have hg1 : g 1 = ‖P (nextIdx n i) - P i‖ := by
    dsimp [g]
    rw [nextIdx_eq_adv hn0]
  have hgn : g (n - 1) = ‖P prv - P i‖ := rfl
  have htail : (∑ t ∈ Finset.range (n - 3), g (2 + t)) = D n P i := by
    have h1 := hsplit
    rw [hsum_range, hfull, hg0, hg1, hgn] at h1
    linarith [h1]
  simpa [g] using htail


private lemma two_mul_sum_two_add (m : ℕ) (hm : 2 ≤ m) :
    2 * (∑ t ∈ Finset.range (m - 1), ((2 + t : ℕ) : ℝ)) =
      (m : ℝ) * ((m : ℝ) + 1) - 2 := by
  have hcast : ∀ t : ℕ, ((2 + t : ℕ) : ℝ) = 2 + (t : ℝ) := by
    intro t; push_cast; ring
  simp_rw [hcast]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have hsum_t : (∑ t ∈ Finset.range (m - 1), (t : ℝ)) * 2 =
      ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) := by
    have h := Finset.sum_range_id_mul_two (m - 1)
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at h'
    have hm1' : ((m - 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m - 1)]; norm_num
    rwa [hm1'] at h'
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  rw [hm1] at hsum_t
  simp only [nsmul_eq_mul]
  nlinarith [hsum_t]

private lemma two_mul_sum_two_add_even (m : ℕ) (hm : 2 ≤ m) :
    2 * (∑ t ∈ Finset.range (m - 2), ((2 + t : ℕ) : ℝ)) + (m : ℝ) =
      (m : ℝ) * (m : ℝ) - 2 := by
  rcases eq_or_lt_of_le hm with hm2 | hm3
  · subst hm2
    norm_num
  have hcast : ∀ t : ℕ, ((2 + t : ℕ) : ℝ) = 2 + (t : ℝ) := by
    intro t; push_cast; ring
  simp_rw [hcast]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
  have hsum_t : (∑ t ∈ Finset.range (m - 2), (t : ℝ)) * 2 =
      ((m - 2 : ℕ) : ℝ) * (((m - 2 : ℕ) : ℝ) - 1) := by
    have h := Finset.sum_range_id_mul_two (m - 2)
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    push_cast at h'
    have hm2' : ((m - 2 - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m - 2)]; norm_num
    rwa [hm2'] at h'
  have hm2 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
  rw [hm2] at hsum_t
  simp only [nsmul_eq_mul]
  nlinarith [hsum_t]
/-- The length of the side starting at vertex `i`. -/
private noncomputable def edge (n : ℕ) (P : Fin n → Plane) (i : Fin n) : ℝ :=
  ‖P (nextIdx n i) - P i‖

/-- Sum of the chord lengths from the vertices to their `r`-step forward
cyclic images. -/
private noncomputable def arcSum (n : ℕ) (hn : 0 < n) (P : Fin n → Plane) (r : ℕ) : ℝ :=
  ∑ i : Fin n, ‖P (adv n hn i r) - P i‖

private lemma edge_adv (n : ℕ) (hn : 0 < n) (P : Fin n → Plane) (i : Fin n) (j : ℕ) :
    edge n P (adv n hn i j) = ‖P (adv n hn i (j + 1)) - P (adv n hn i j)‖ := by
  dsimp [edge]
  rw [nextIdx_eq_adv hn, adv_adv]

private lemma sum_edge_adv (n : ℕ) (hn : 0 < n) (P : Fin n → Plane) {j : ℕ} (hj : j < n) :
    (∑ i : Fin n, edge n P (adv n hn i j)) = perimeter n P := by
  have h := sum_adv hn (fun k => edge n P k) (r := j) hj
  rw [h]
  rfl

private lemma arcSum_symm (n : ℕ) (hn : 0 < n) (P : Fin n → Plane) {r : ℕ}
    (_hr0 : 0 < r) (hrn : r < n) :
    arcSum n hn P (n - r) = arcSum n hn P r := by
  dsimp [arcSum]
  refine Finset.sum_bij' (fun i _ => adv n hn i (n - r)) (fun j _ => adv n hn j r)
    ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_univ _
  · intro j _; exact Finset.mem_univ _
  · intro i _
    rw [adv_adv, Nat.sub_add_cancel (le_of_lt hrn), adv_n]
  · intro j _
    rw [adv_adv, Nat.add_sub_cancel' (le_of_lt hrn), adv_n]
  · intro i _
    rw [adv_adv, Nat.sub_add_cancel (le_of_lt hrn), adv_n, norm_sub_rev]

private lemma arcSum_all_eq (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane) :
    (∑ t ∈ Finset.range (n - 3), arcSum n (by omega : 0 < n) P (2 + t)) =
      2 * diagonalSum n P := by
  have hn0 : 0 < n := by omega
  rw [← D_sum_eq_diagSum n hn P]
  dsimp [arcSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact sum_arc_eq_D n hn P i

/-- Strict triangle inequality along a non-degenerate polygonal chain. -/
private lemma norm_sub_lt_sum_edges (X : ℕ → Plane) (r : ℕ) (hr : 2 ≤ r)
    (hnoncol : ∀ j, j + 2 ≤ r → cross (X (j + 1) - X j) (X (j + 2) - X j) ≠ 0) :
    ‖X r - X 0‖ < ∑ j ∈ Finset.range r, ‖X (j + 1) - X j‖ := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      rcases eq_or_lt_of_le hr with h2 | hgt
      · subst h2
        have hcross0 := hnoncol 0 (by omega)
        have hcross_eq : cross (X 1 - X 0) (X 2 - X 1) =
            cross (X 1 - X 0) (X 2 - X 0) := by
          simp only [cross, Complex.sub_re, Complex.sub_im]
          ring
        have hcr : cross (X 1 - X 0) (X 2 - X 1) ≠ 0 := by
          rw [hcross_eq]
          exact hcross0
        have h := norm_add_lt_of_cross_ne (X 1 - X 0) (X 2 - X 1) hcr
        have hsum : (X 1 - X 0) + (X 2 - X 1) = X 2 - X 0 := by ring
        rw [hsum] at h
        simpa [Finset.sum_range_succ] using h
      · have hr2' : 2 ≤ r - 1 := by omega
        have hrec := ih (r - 1) (by omega) hr2'
          (fun j hj => hnoncol j (by omega))
        have htri : ‖X r - X 0‖ ≤ ‖X r - X (r - 1)‖ + ‖X (r - 1) - X 0‖ := by
          have hsum : (X r - X (r - 1)) + (X (r - 1) - X 0) = X r - X 0 := by ring
          rw [← hsum]
          exact norm_add_le _ _
        have hsum_range : (∑ j ∈ Finset.range r, ‖X (j + 1) - X j‖) =
            (∑ j ∈ Finset.range (r - 1), ‖X (j + 1) - X j‖) +
              ‖X r - X (r - 1)‖ := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega]
          rw [Finset.sum_range_succ]
          congr 2
          rw [show r - 1 + 1 = r by omega]
        rw [hsum_range]
        linarith

/-- The arc shortcut inequality for a convex polygon: the chord spanning
`r` consecutive sides is strictly shorter than the sum of those sides. -/
private lemma arc_triangle_lt (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) {i : Fin n} {r : ℕ} (hr2 : 2 ≤ r) (hrn : r < n) :
    ‖P (adv n (by omega : 0 < n) i r) - P i‖ <
      ∑ j ∈ Finset.range r, edge n P (adv n (by omega : 0 < n) i j) := by
  have hn0 : 0 < n := by omega
  let X : ℕ → Plane := fun j => P (adv n hn0 i j)
  have hnoncol : ∀ j, j + 2 ≤ r →
      cross (X (j + 1) - X j) (X (j + 2) - X j) ≠ 0 := by
    intro j hj
    let s : Fin n := adv n hn0 i j
    have hs1 : adv n hn0 i (j + 1) = nextIdx n s := by
      dsimp [s]
      rw [nextIdx_eq_adv hn0, adv_adv]
    have hs2 : adv n hn0 i (j + 2) = adv n hn0 i (j + 2) := rfl
    have hjn : j + 2 < n := by omega
    have hne1 : adv n hn0 i (j + 2) ≠ s := by
      intro h
      have := adv_inj_val hn0 i (r := j + 2) (s := j) (by omega) (by omega) h
      omega
    have hne2 : adv n hn0 i (j + 2) ≠ nextIdx n s := by
      intro h
      rw [← hs1] at h
      have := adv_inj_val hn0 i (r := j + 2) (s := j + 1) (by omega) (by omega) h
      omega
    have hcross : cross (P (nextIdx n s) - P s) (P (adv n hn0 i (j + 2)) - P s) ≠ 0 := by
      rcases hconv with hpos | hneg
      · exact ne_of_gt (hpos s (adv n hn0 i (j + 2)) hne1 hne2)
      · exact ne_of_lt (hneg s (adv n hn0 i (j + 2)) hne1 hne2)
    dsimp [X]
    rw [hs1, hs2]
    exact hcross
  have h := norm_sub_lt_sum_edges X r hr2 hnoncol
  have hX0 : X 0 = P i := by
    dsimp [X]
    rw [adv_zero]
  have hXr : X r = P (adv n hn0 i r) := rfl
  rw [hX0, hXr] at h
  refine lt_of_lt_of_eq h ?_
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp [X]
  exact (edge_adv n hn0 P i j).symm

private lemma perimeter_eq_sum_edge (n : ℕ) (P : Fin n → Plane) :
    perimeter n P = ∑ i : Fin n, edge n P i := rfl

private lemma edge_pos (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) (i : Fin n) : 0 < edge n P i := by
  have hn0 : 0 < n := by omega
  let j : Fin n := adv n hn0 i 2
  have hji : j ≠ i := by
    intro h
    have h' : adv n hn0 i 2 = i := h
    have h0 : adv n hn0 i 2 = adv n hn0 i 0 := by rw [h', adv_zero]
    have := adv_inj_val hn0 i (r := 2) (s := 0) (by omega) (by omega) h0
    omega
  have hjn : j ≠ nextIdx n i := by
    intro h
    rw [nextIdx_eq_adv hn0] at h
    have := adv_inj_val hn0 i (r := 2) (s := 1) (by omega) (by omega) h
    omega
  have hcross : cross (P (nextIdx n i) - P i) (P j - P i) ≠ 0 := by
    rcases hconv with hpos | hneg
    · exact ne_of_gt (hpos i j hji hjn)
    · exact ne_of_lt (hneg i j hji hjn)
  have hsub : P (nextIdx n i) - P i ≠ 0 := by
    intro h0
    apply hcross
    rw [h0]
    simp [cross]
  dsimp [edge]
  exact norm_pos_iff.mpr hsub

private lemma perimeter_pos (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) : 0 < perimeter n P := by
  have h := Finset.sum_pos (s := Finset.univ) (f := fun i : Fin n => edge n P i)
    (fun i _ => edge_pos n hn P hconv i) (@Finset.univ_nonempty (Fin n) inferInstance ⟨⟨0, by omega⟩⟩)
  simpa [perimeter_eq_sum_edge] using h

private lemma quad_step (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) {i j : Fin n} (hij : allowed n i j) :
    ‖P j - P i‖ + ‖P (nextIdx n j) - P (nextIdx n i)‖ >
      edge n P i + edge n P j := by
  have hn0 : 0 < n := by omega
  have hj_i : j ≠ i := hij.1
  have hj_ni : j ≠ nextIdx n i := hij.2.1
  have hi_nj : i ≠ nextIdx n j := hij.2.2
  have hni_j : nextIdx n i ≠ j := Ne.symm hj_ni
  have hnj_i : nextIdx n j ≠ i := Ne.symm hi_nj
  have hnj_ni : nextIdx n j ≠ nextIdx n i := by
    intro h; exact hj_i (nextIdx_injective hn0 h)
  have hni_nj : nextIdx n i ≠ nextIdx n j := by
    intro h; exact hj_i (nextIdx_injective hn0 h).symm
  have hsign : (0 < orient (P i) (P (nextIdx n i)) (P j) ∧
        0 < orient (P i) (P (nextIdx n i)) (P (nextIdx n j)) ∧
          0 < orient (P j) (P (nextIdx n j)) (P i) ∧
            0 < orient (P j) (P (nextIdx n j)) (P (nextIdx n i))) ∨
      (orient (P i) (P (nextIdx n i)) (P j) < 0 ∧
        orient (P i) (P (nextIdx n i)) (P (nextIdx n j)) < 0 ∧
          orient (P j) (P (nextIdx n j)) (P i) < 0 ∧
            orient (P j) (P (nextIdx n j)) (P (nextIdx n i)) < 0) := by
    rcases hconv with hpos | hneg
    · refine Or.inl ⟨?_, ?_, ?_, ?_⟩
      · exact hpos i j hj_i hj_ni
      · exact hpos i (nextIdx n j) hnj_i hnj_ni
      · exact hpos j i (Ne.symm hj_i) hi_nj
      · exact hpos j (nextIdx n i) hni_j hni_nj
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
      · exact hneg i j hj_i hj_ni
      · exact hneg i (nextIdx n j) hnj_i hnj_ni
      · exact hneg j i (Ne.symm hj_i) hi_nj
      · exact hneg j (nextIdx n i) hni_j hni_nj
  have h := quad_diag_ineq (P i) (P (nextIdx n i)) (P j) (P (nextIdx n j)) hsign
  simpa [edge] using h

private lemma allowed_next_iff (n : ℕ) (hn : 0 < n) (i j : Fin n) :
    allowed n (nextIdx n i) (nextIdx n j) ↔ allowed n i j := by
  have hinj := nextIdx_injective hn
  simp only [allowed]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h1 (by rw [h])
    · intro h; exact h2 (by rw [h])
    · intro h; exact h3 (by rw [h])
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h1 (hinj h)
    · intro h; exact h2 (hinj h)
    · intro h; exact h3 (hinj h)

private lemma sum_next₂ (n : ℕ) (hn : 2 ≤ n) (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f (nextIdx n i) (nextIdx n j)) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  have hn0 : 0 < n := by omega
  have h1 : ∀ i : Fin n, (∑ j : Fin n, f (nextIdx n i) (nextIdx n j)) =
      ∑ j : Fin n, f (nextIdx n i) j := by
    intro i
    have h := sum_adv hn0 (fun j : Fin n => f (nextIdx n i) j) (r := 1) (by omega)
    simpa [nextIdx_eq_adv hn0] using h
  calc
    (∑ i : Fin n, ∑ j : Fin n, f (nextIdx n i) (nextIdx n j))
        = ∑ i : Fin n, ∑ j : Fin n, f (nextIdx n i) j := by
          refine Finset.sum_congr rfl (fun i _ => h1 i)
    _ = ∑ i : Fin n, ∑ j : Fin n, f i j := by
          have h := sum_adv hn0 (fun i : Fin n => ∑ j : Fin n, f i j) (r := 1) (by omega)
          simpa [nextIdx_eq_adv hn0] using h

private lemma sum_allowed_ite (n : ℕ) (hn : 4 ≤ n) (i : Fin n) (h : ℝ) :
    (∑ j : Fin n, if allowed n i j then h else 0) = ((n - 3 : ℕ) : ℝ) * h := by
  have hcard := card_allowed n hn i
  have h1 : (∑ j : Fin n, if allowed n i j then h else 0) =
      h * (∑ j : Fin n, if allowed n i j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : allowed n i j <;> simp [hj]
  have h2 : (∑ j : Fin n, if allowed n i j then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun j : Fin n => allowed n i j)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : allowed n i j <;> simp [hj]
  rw [h1, h2, hcard]
  ring

private lemma sum_allowed_const (n : ℕ) (hn : 4 ≤ n) (h : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then h i else 0) =
      ((n - 3 : ℕ) : ℝ) * ∑ i : Fin n, h i := by
  calc
    (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then h i else 0)
        = ∑ i : Fin n, ((n - 3 : ℕ) : ℝ) * h i := by
          refine Finset.sum_congr rfl (fun i _ => sum_allowed_ite n hn i (h i))
    _ = ((n - 3 : ℕ) : ℝ) * ∑ i : Fin n, h i := by rw [Finset.mul_sum]

private lemma sum_allowed_edge_second (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane) :
    (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then edge n P j else 0) =
      ((n - 3 : ℕ) : ℝ) * perimeter n P := by
  rw [Finset.sum_comm]
  have hswap : ∀ j : Fin n,
      (∑ i : Fin n, if allowed n i j then edge n P j else 0) =
        ∑ i : Fin n, if allowed n j i then edge n P j else 0 := by
    intro j
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : allowed n i j
    · rw [ite_eq_left h, ite_eq_left ((allowed_comm i j).mp h)]
    · have h' : ¬ allowed n j i := fun hh => h ((allowed_comm i j).mpr hh)
      rw [ite_eq_right h, ite_eq_right h']
  calc
    (∑ j : Fin n, ∑ i : Fin n, if allowed n i j then edge n P j else 0)
        = ∑ j : Fin n, ∑ i : Fin n, if allowed n j i then edge n P j else 0 := by
          refine Finset.sum_congr rfl (fun j _ => hswap j)
    _ = ∑ j : Fin n, ((n - 3 : ℕ) : ℝ) * edge n P j := by
          refine Finset.sum_congr rfl (fun j _ => sum_allowed_ite n hn j (edge n P j))
    _ = ((n - 3 : ℕ) : ℝ) * perimeter n P := by
          rw [perimeter_eq_sum_edge, Finset.mul_sum]

private lemma lower_bound (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) :
    (n : ℝ) - 3 < 2 * diagonalSum n P / perimeter n P := by
  classical
  have hn0 : 0 < n := by omega
  have hp : 0 < perimeter n P := perimeter_pos n hn P hconv
  let A : Fin n → Fin n → ℝ := fun i j =>
    if allowed n i j then
      ‖P j - P i‖ + ‖P (nextIdx n j) - P (nextIdx n i)‖
    else 0
  let B : Fin n → Fin n → ℝ := fun i j =>
    if allowed n i j then edge n P i + edge n P j else 0
  have hinner : ∀ i : Fin n, (∑ j : Fin n, B i j) < ∑ j : Fin n, A i j := by
    intro i
    have hex : ∃ j : Fin n, allowed n i j := by
      let j : Fin n := adv n hn0 i 2
      refine ⟨j, ?_, ?_, ?_⟩
      · intro h
        have h' : adv n hn0 i 2 = i := h
        have h0 : adv n hn0 i 2 = adv n hn0 i 0 := by rw [h', adv_zero]
        have := adv_inj_val hn0 i (r := 2) (s := 0) (by omega) (by omega) h0
        omega
      · intro h
        rw [nextIdx_eq_adv hn0] at h
        have := adv_inj_val hn0 i (r := 2) (s := 1) (by omega) (by omega) h
        omega
      · intro h
        have hnext : nextIdx n j = adv n hn0 i 3 := by
          dsimp [j]
          rw [nextIdx_eq_adv hn0, adv_adv]
        have hi3 : i = adv n hn0 i 3 := h.trans hnext
        have h' : adv n hn0 i 0 = adv n hn0 i 3 := by
          rw [adv_zero]
          exact hi3
        have := adv_inj_val hn0 i (r := 0) (s := 3) (by omega) (by omega) h'
        omega
    have hle : ∀ j : Fin n, B i j ≤ A i j := by
      intro j
      by_cases hj : allowed n i j
      · have hq := quad_step n hn P hconv hj
        simp only [A, B, ite_eq_left hj]
        linarith
      · simp only [A, B, ite_eq_right hj]
        norm_num
    obtain ⟨j0, hj0⟩ := hex
    have hlt : ∃ j ∈ (Finset.univ : Finset (Fin n)), B i j < A i j := by
      refine ⟨j0, Finset.mem_univ _, ?_⟩
      have hq := quad_step n hn P hconv hj0
      simp only [A, B, ite_eq_left hj0]
      linarith
    exact Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j) hlt
  have hsum_lt : (∑ i : Fin n, ∑ j : Fin n, B i j) <
      ∑ i : Fin n, ∑ j : Fin n, A i j := by
    exact Finset.sum_lt_sum_of_nonempty (@Finset.univ_nonempty (Fin n) inferInstance ⟨⟨0, by omega⟩⟩)
      (fun i _ => hinner i)
  -- Compute the left-hand side.
  have hA_sum : (∑ i : Fin n, ∑ j : Fin n, A i j) = 4 * diagonalSum n P := by
    have hpoint : ∀ i j : Fin n, A i j =
        (if allowed n i j then ‖P j - P i‖ else 0) +
        (if allowed n i j then ‖P (nextIdx n j) - P (nextIdx n i)‖ else 0) := by
      intro i j
      by_cases h : allowed n i j <;> simp [A, h]
    calc
      (∑ i : Fin n, ∑ j : Fin n, A i j)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if allowed n i j then ‖P j - P i‖ else 0) +
               (if allowed n i j then ‖P (nextIdx n j) - P (nextIdx n i)‖ else 0)) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpoint i j))
      _ = (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then ‖P j - P i‖ else 0) +
            (∑ i : Fin n, ∑ j : Fin n,
              if allowed n i j then ‖P (nextIdx n j) - P (nextIdx n i)‖ else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = (2 * diagonalSum n P) + (2 * diagonalSum n P) := by
            congr 1
            · rw [← D_sum_eq_diagSum n hn P]
              dsimp [D]
            · let F : Fin n → Fin n → ℝ := fun a b =>
                  if allowed n a b then ‖P b - P a‖ else 0
              have hstep : (∑ i : Fin n, ∑ j : Fin n,
                    if allowed n i j then ‖P (nextIdx n j) - P (nextIdx n i)‖ else 0) =
                  ∑ i : Fin n, ∑ j : Fin n, F (nextIdx n i) (nextIdx n j) := by
                refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
                by_cases h : allowed n i j
                · have h' : allowed n (nextIdx n i) (nextIdx n j) :=
                    (allowed_next_iff n hn0 i j).mpr h
                  rw [ite_eq_left h]
                  dsimp [F]
                  rw [ite_eq_left h']
                · have h' : ¬ allowed n (nextIdx n i) (nextIdx n j) :=
                    fun hh => h ((allowed_next_iff n hn0 i j).mp hh)
                  rw [ite_eq_right h]
                  dsimp [F]
                  rw [ite_eq_right h']
              rw [hstep, sum_next₂ n (by omega : 2 ≤ n) F]
              rw [← D_sum_eq_diagSum n hn P]
              dsimp [D, F]
      _ = 4 * diagonalSum n P := by ring
  have hB_sum : (∑ i : Fin n, ∑ j : Fin n, B i j) =
      2 * ((n - 3 : ℕ) : ℝ) * perimeter n P := by
    have hpoint : ∀ i j : Fin n, B i j =
        (if allowed n i j then edge n P i else 0) +
        (if allowed n i j then edge n P j else 0) := by
      intro i j
      by_cases h : allowed n i j <;> simp [B, h]
    calc
      (∑ i : Fin n, ∑ j : Fin n, B i j)
          = ∑ i : Fin n, ∑ j : Fin n,
              ((if allowed n i j then edge n P i else 0) +
               (if allowed n i j then edge n P j else 0)) := by
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpoint i j))
      _ = (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then edge n P i else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if allowed n i j then edge n P j else 0) := by
            simp_rw [Finset.sum_add_distrib]
      _ = ((n - 3 : ℕ) : ℝ) * perimeter n P +
            ((n - 3 : ℕ) : ℝ) * perimeter n P := by
            rw [sum_allowed_const n hn (edge n P), sum_allowed_edge_second n hn P,
              ← perimeter_eq_sum_edge]
      _ = 2 * ((n - 3 : ℕ) : ℝ) * perimeter n P := by ring
  have hpk : (2 * ((n - 3 : ℕ) : ℝ) * perimeter n P) < 4 * diagonalSum n P := by
    rw [← hB_sum, ← hA_sum]
    exact hsum_lt
  have hcast : (n : ℝ) - 3 = ((n - 3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ n)]
    norm_num
  rw [hcast, lt_div_iff₀ hp]
  nlinarith [hpk]

private lemma arcSum_lt (n : ℕ) (hn : 4 ≤ n) (P : Fin n → Plane)
    (hconv : isConvexPolygon n P) {r : ℕ} (hr2 : 2 ≤ r) (hrn : r < n) :
    arcSum n (by omega : 0 < n) P r < (r : ℝ) * perimeter n P := by
  have hn0 : 0 < n := by omega
  have hpoint : ∀ i : Fin n, ‖P (adv n hn0 i r) - P i‖ <
      ∑ j ∈ Finset.range r, edge n P (adv n hn0 i j) := by
    intro i
    exact arc_triangle_lt n hn P hconv hr2 hrn
  have hsum : (∑ i : Fin n, ‖P (adv n hn0 i r) - P i‖) <
      ∑ i : Fin n, ∑ j ∈ Finset.range r, edge n P (adv n hn0 i j) := by
    refine Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le_of_lt (hpoint i)) ?_
    refine ⟨⟨0, by omega⟩, Finset.mem_univ _, hpoint ⟨0, by omega⟩⟩
  dsimp [arcSum]
  calc
    (∑ i : Fin n, ‖P (adv n hn0 i r) - P i‖)
        = ∑ i : Fin n, ‖P (adv n hn0 i r) - P i‖ := rfl
    _ < ∑ i : Fin n, ∑ j ∈ Finset.range r, edge n P (adv n hn0 i j) := hsum
    _ = ∑ j ∈ Finset.range r, ∑ i : Fin n, edge n P (adv n hn0 i j) := by
          rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range r, perimeter n P := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have hjlt : j < n := lt_trans (Finset.mem_range.mp hj) hrn
          exact sum_edge_adv n hn0 P hjlt
    _ = (r : ℝ) * perimeter n P := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma upper_odd (m : ℕ) (hm : 2 ≤ m) (P : Fin (2 * m + 1) → Plane)
    (hconv : isConvexPolygon (2 * m + 1) P) :
    2 * diagonalSum (2 * m + 1) P / perimeter (2 * m + 1) P <
      (m : ℝ) * ((m : ℝ) + 1) - 2 := by
  have hn : 4 ≤ 2 * m + 1 := by omega
  have hn0 : 0 < 2 * m + 1 := by omega
  have hp : 0 < perimeter (2 * m + 1) P := perimeter_pos (2 * m + 1) hn P hconv
  have hbase := arcSum_all_eq (2 * m + 1) hn P
  have hrange : (2 * m + 1) - 3 = (m - 1) + (m - 1) := by omega
  rw [hrange, Finset.sum_range_add] at hbase
  let S : ℝ := ∑ t ∈ Finset.range (m - 1), arcSum (2 * m + 1) hn0 P (2 + t)
  have hsecond : (∑ t ∈ Finset.range (m - 1),
        arcSum (2 * m + 1) hn0 P (2 + ((m - 1) + t))) = S := by
    let N := m - 1
    let f : ℕ → ℝ := fun s => arcSum (2 * m + 1) hn0 P (2 + s)
    have h1 : (∑ t ∈ Finset.range N, arcSum (2 * m + 1) hn0 P (2 + (N + t))) =
        ∑ t ∈ Finset.range N, arcSum (2 * m + 1) hn0 P ((2 * m + 1) - (2 + (N - 1 - t))) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < N := Finset.mem_range.mp ht
      have heq : 2 + (N + t) = (2 * m + 1) - (2 + (N - 1 - t)) := by dsimp [N]; omega
      rw [heq]
    have h2 : (∑ t ∈ Finset.range N,
          arcSum (2 * m + 1) hn0 P ((2 * m + 1) - (2 + (N - 1 - t)))) =
        ∑ t ∈ Finset.range N, arcSum (2 * m + 1) hn0 P (2 + t) := by
      let g : ℕ → ℝ := fun s => arcSum (2 * m + 1) hn0 P ((2 * m + 1) - (2 + s))
      have hg : (∑ t ∈ Finset.range N,
            arcSum (2 * m + 1) hn0 P ((2 * m + 1) - (2 + (N - 1 - t)))) =
          ∑ t ∈ Finset.range N, g (N - 1 - t) := rfl
      rw [hg, Finset.sum_range_reflect g N]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < N := Finset.mem_range.mp ht
      have hr0 : 0 < 2 + t := by omega
      have hrn : 2 + t < 2 * m + 1 := by dsimp [N] at ht'; omega
      exact arcSum_symm (2 * m + 1) hn0 P hr0 hrn
    have := h1.trans h2
    simpa [N, S] using this
  rw [hsecond] at hbase
  have hbase' : S + S = 2 * diagonalSum (2 * m + 1) P := by
    simpa [S] using hbase
  have hd_eq : diagonalSum (2 * m + 1) P = S := by linarith [hbase']
  have hS_lt : S < (∑ t ∈ Finset.range (m - 1), ((2 + t : ℕ) : ℝ)) *
      perimeter (2 * m + 1) P := by
    dsimp [S]
    calc
      (∑ t ∈ Finset.range (m - 1), arcSum (2 * m + 1) hn0 P (2 + t))
          < ∑ t ∈ Finset.range (m - 1),
              ((2 + t : ℕ) : ℝ) * perimeter (2 * m + 1) P := by
            refine Finset.sum_lt_sum (s := Finset.range (m - 1)) (fun t ht => ?_) ?_
            · have ht' : t < m - 1 := Finset.mem_range.mp ht
              exact le_of_lt (arcSum_lt (2 * m + 1) hn P hconv
                (by omega : 2 ≤ 2 + t) (by omega : 2 + t < 2 * m + 1))
            · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
              exact arcSum_lt (2 * m + 1) hn P hconv
                (by omega : 2 ≤ 2 + 0) (by omega : 2 + 0 < 2 * m + 1)
      _ = (∑ t ∈ Finset.range (m - 1), ((2 + t : ℕ) : ℝ)) *
            perimeter (2 * m + 1) P := by rw [Finset.sum_mul]
  let C : ℝ := ∑ t ∈ Finset.range (m - 1), ((2 + t : ℕ) : ℝ)
  have hcoef := two_mul_sum_two_add m hm
  have h2S_lt : 2 * S < ((m : ℝ) * ((m : ℝ) + 1) - 2) * perimeter (2 * m + 1) P := by
    have h2 : 2 * S < 2 * (C * perimeter (2 * m + 1) P) := by nlinarith [hS_lt]
    have h3 : 2 * (C * perimeter (2 * m + 1) P) =
        (2 * C) * perimeter (2 * m + 1) P := by ring
    have h4 : (2 * C) * perimeter (2 * m + 1) P =
        ((m : ℝ) * ((m : ℝ) + 1) - 2) * perimeter (2 * m + 1) P := by
      rw [show C = ∑ t ∈ Finset.range (m - 1), ((2 + t : ℕ) : ℝ) from rfl, hcoef]
    linarith [h2, h3, h4]
  rw [hd_eq, div_lt_iff₀ hp]
  exact h2S_lt

private lemma upper_even (m : ℕ) (hm : 2 ≤ m) (P : Fin (2 * m) → Plane)
    (hconv : isConvexPolygon (2 * m) P) :
    2 * diagonalSum (2 * m) P / perimeter (2 * m) P < (m : ℝ) * (m : ℝ) - 2 := by
  have hn : 4 ≤ 2 * m := by omega
  have hn0 : 0 < 2 * m := by omega
  have hp : 0 < perimeter (2 * m) P := perimeter_pos (2 * m) hn P hconv
  have hbase := arcSum_all_eq (2 * m) hn P
  have hrange : 2 * m - 3 = (m - 2) + (1 + (m - 2)) := by omega
  rw [hrange, Finset.sum_range_add] at hbase
  have hsplit2 : (∑ t ∈ Finset.range (1 + (m - 2)),
        arcSum (2 * m) hn0 P (2 + ((m - 2) + t))) =
      arcSum (2 * m) hn0 P m +
        ∑ t ∈ Finset.range (m - 2),
          arcSum (2 * m) hn0 P (2 + ((m - 2) + 1 + t)) := by
    rw [Finset.sum_range_add]
    simp only [Finset.sum_range_one]
    congr 1
    · congr 1
      omega
    · refine Finset.sum_congr rfl (fun t _ => ?_)
      congr 1
      omega
  have hsecond_part : (∑ t ∈ Finset.range (m - 2),
        arcSum (2 * m) hn0 P (2 + ((m - 2) + 1 + t))) =
      ∑ t ∈ Finset.range (m - 2), arcSum (2 * m) hn0 P (2 + t) := by
    let N := m - 2
    have h1 : (∑ t ∈ Finset.range N, arcSum (2 * m) hn0 P (2 + (N + 1 + t))) =
        ∑ t ∈ Finset.range N,
          arcSum (2 * m) hn0 P ((2 * m) - (2 + (N - 1 - t))) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < N := Finset.mem_range.mp ht
      have heq : 2 + (N + 1 + t) = (2 * m) - (2 + (N - 1 - t)) := by dsimp [N]; omega
      rw [heq]
    have h2 : (∑ t ∈ Finset.range N,
          arcSum (2 * m) hn0 P ((2 * m) - (2 + (N - 1 - t)))) =
        ∑ t ∈ Finset.range N, arcSum (2 * m) hn0 P (2 + t) := by
      let g : ℕ → ℝ := fun s => arcSum (2 * m) hn0 P ((2 * m) - (2 + s))
      have hg : (∑ t ∈ Finset.range N,
            arcSum (2 * m) hn0 P ((2 * m) - (2 + (N - 1 - t)))) =
          ∑ t ∈ Finset.range N, g (N - 1 - t) := rfl
      rw [hg, Finset.sum_range_reflect g N]
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' : t < N := Finset.mem_range.mp ht
      have hr0 : 0 < 2 + t := by omega
      have hrn : 2 + t < 2 * m := by dsimp [N] at ht'; omega
      exact arcSum_symm (2 * m) hn0 P hr0 hrn
    have := h1.trans h2
    simpa [N] using this
  rw [hsplit2, hsecond_part] at hbase
  let S : ℝ := ∑ t ∈ Finset.range (m - 2), arcSum (2 * m) hn0 P (2 + t)
  let Dm : ℝ := arcSum (2 * m) hn0 P m
  have h2d : 2 * diagonalSum (2 * m) P = 2 * S + Dm := by
    have hb : S + (Dm + S) = 2 * diagonalSum (2 * m) P := by
      simpa [S, Dm] using hbase
    linarith [hb]
  have hS_le : S ≤ (∑ t ∈ Finset.range (m - 2), ((2 + t : ℕ) : ℝ)) *
      perimeter (2 * m) P := by
    dsimp [S]
    calc
      (∑ t ∈ Finset.range (m - 2), arcSum (2 * m) hn0 P (2 + t))
          ≤ ∑ t ∈ Finset.range (m - 2),
              ((2 + t : ℕ) : ℝ) * perimeter (2 * m) P := by
            refine Finset.sum_le_sum (fun t ht => ?_)
            have ht' : t < m - 2 := Finset.mem_range.mp ht
            exact le_of_lt (arcSum_lt (2 * m) hn P hconv
              (by omega : 2 ≤ 2 + t) (by omega : 2 + t < 2 * m))
      _ = (∑ t ∈ Finset.range (m - 2), ((2 + t : ℕ) : ℝ)) *
            perimeter (2 * m) P := by rw [Finset.sum_mul]
  have hDm_lt : Dm < (m : ℝ) * perimeter (2 * m) P := by
    dsimp [Dm]
    exact arcSum_lt (2 * m) hn P hconv (by omega : 2 ≤ m) (by omega : m < 2 * m)
  let C : ℝ := ∑ t ∈ Finset.range (m - 2), ((2 + t : ℕ) : ℝ)
  have hcoef := two_mul_sum_two_add_even m hm
  have h2d_lt : 2 * diagonalSum (2 * m) P <
      ((m : ℝ) * (m : ℝ) - 2) * perimeter (2 * m) P := by
    have h2S : 2 * S ≤ 2 * (C * perimeter (2 * m) P) := by nlinarith [hS_le]
    have hC : 2 * (C * perimeter (2 * m) P) = (2 * C) * perimeter (2 * m) P := by ring
    have hsum : 2 * S + Dm < (2 * C) * perimeter (2 * m) P +
        (m : ℝ) * perimeter (2 * m) P := by nlinarith [h2S, hC, hDm_lt]
    have hcoefC : (2 * C) * perimeter (2 * m) P +
        (m : ℝ) * perimeter (2 * m) P =
        ((m : ℝ) * (m : ℝ) - 2) * perimeter (2 * m) P := by
      rw [← add_mul]
      have hCeq : 2 * C + (m : ℝ) = (m : ℝ) * (m : ℝ) - 2 := by
        rw [show C = ∑ t ∈ Finset.range (m - 2), ((2 + t : ℕ) : ℝ) from rfl, hcoef]
      rw [hCeq]
    rw [h2d]
    linarith [hsum, hcoefC]
  rw [div_lt_iff₀ hp]
  exact h2d_lt

public theorem imo_1984_p5 : statement := by
  intro n hn P hconv
  dsimp only
  constructor
  · exact lower_bound n hn P hconv
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain rfl : n = 2 * m := by omega
      have hm2 : 2 ≤ m := by omega
      have h := upper_even m hm2 P hconv
      have hdiv1 : (2 * m) / 2 = m := by omega
      have hdiv2 : (2 * m + 1) / 2 = m := by omega
      simpa [hdiv1, hdiv2] using h
    · obtain rfl : n = 2 * m + 1 := by omega
      have hm2 : 2 ≤ m := by omega
      have h := upper_odd m hm2 P hconv
      have hdiv1 : (2 * m + 1) / 2 = m := by omega
      have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      simpa [hdiv1, hdiv2] using h

end Imo1984P5
