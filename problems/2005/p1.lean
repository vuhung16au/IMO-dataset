/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2005/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2005P1` -> `Imo2005P1`; `public theorem main`
-> `public theorem imo_2005_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

open scoped InnerProductSpace

namespace Imo2005P1

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The point `X` lies on the closed segment `PQ`. -/
@[expose] public def onSegment (P Q X : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = (1 - t) • P + t • Q

/-- `X` lies on the line through the distinct points `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  P ≠ Q ∧ cross (Q - P) (X - P) = 0

/-- `ABC` is an equilateral triangle: its three side lengths are equal and
positive. -/
@[expose] public def equilateralTriangle (A B C : Plane) : Prop :=
  dist A B = dist B C ∧ dist B C = dist C A ∧ 0 < dist A B

/-- The six points `p 0, …, p 5` are the vertices of a strictly convex hexagon
in this cyclic order. Convexity is expressed by the standard orientation
criterion: every triple of vertices taken in the given cyclic order has the
same nonzero orientation. -/
@[expose] public def strictlyConvexHexagon (p : Fin 6 → Plane) : Prop :=
  (∀ i j k : Fin 6, i < j → j < k →
      0 < cross (p j - p i) (p k - p i)) ∨
    (∀ i j k : Fin 6, i < j → j < k →
      cross (p j - p i) (p k - p i) < 0)

/-- The next vertex index of a hexagon, cyclically. -/
@[expose] public def next (i : Fin 6) : Fin 6 :=
  ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩

/-- All six sides of the hexagon have the same length. -/
@[expose] public def equalSideLengths (p : Fin 6 → Plane) : Prop :=
  ∀ i : Fin 6, dist (p i) (p (next i)) = dist (p 0) (p 1)

/-- Complete statement of IMO 2005 Problem 1.

The six points on the sides of the equilateral triangle are encoded as
`p 0 = A_1`, `p 1 = A_2`, `p 2 = B_1`, `p 3 = B_2`, `p 4 = C_1`,
`p 5 = C_2`. They lie on the closed segments `BC`, `CA`, `AB` as in the
statement, form a strictly convex hexagon in that cyclic order, and its six
side lengths are equal. The conclusion says that the three lines
`A_1B_2`, `B_1C_2`, `C_1A_2` (encoded as `p 0 p 3`, `p 2 p 5`, `p 4 p 1`)
have a common point. Requiring `P ≠ Q` in `onLine` records that each of these
is a genuine line. -/
@[expose] public def statement : Prop :=
  ∀ A B C : Plane, ∀ p : Fin 6 → Plane,
    equilateralTriangle A B C →
    onSegment B C (p 0) →
    onSegment B C (p 1) →
    onSegment C A (p 2) →
    onSegment C A (p 3) →
    onSegment A B (p 4) →
    onSegment A B (p 5) →
    strictlyConvexHexagon p →
    equalSideLengths p →
    ∃ X : Plane,
      onLine (p 0) (p 3) X ∧ onLine (p 2) (p 5) X ∧ onLine (p 4) (p 1) X

/-! ### Proof-stage auxiliary lemmas -/

private noncomputable def cpt (A B C : Plane) (p : ℝ × ℝ) : Plane :=
  A + p.1 • (B - A) + p.2 • (C - A)

private lemma cross_cpt (A B C : Plane) (p q r s : ℝ × ℝ) :
    cross (cpt A B C p - cpt A B C q) (cpt A B C r - cpt A B C s) =
      ((p.1 - q.1) * (r.2 - s.2) - (p.2 - q.2) * (r.1 - s.1)) *
        cross (B - A) (C - A) := by
  simp only [cpt, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
  ring

private lemma dist_cpt_sq {A B C : Plane} (heq : equilateralTriangle A B C)
    (p q : ℝ × ℝ) :
    dist (cpt A B C p) (cpt A B C q) ^ 2 =
      (dist A B) ^ 2 * ((p.1 - q.1) ^ 2 + (p.1 - q.1) * (p.2 - q.2) + (p.2 - q.2) ^ 2) := by
  obtain ⟨hAB, hBC, hL⟩ := heq
  have hn1 : ‖B - A‖ = dist A B := by
    rw [dist_eq_norm, norm_sub_rev]
  have hn2 : ‖C - A‖ = dist A B := by
    rw [norm_sub_rev, ← dist_eq_norm, dist_comm, ← hBC, ← hAB]
  have hAC : dist A C = dist A B := by
    rw [dist_comm, ← hBC, ← hAB]
  have hnd : ‖(B - A) - (C - A)‖ = dist A B := by
    have hd : (B - A) - (C - A) = B - C := by module
    rw [hd, ← dist_eq_norm, hAB.symm]
  have hinner : ⟪B - A, C - A⟫_ℝ = (dist A B)^2 / 2 := by
    have h1 : ‖B - A‖^2 = (dist A B)^2 := by rw [hn1]
    have h2 : ‖C - A‖^2 = (dist A B)^2 := by rw [hn2]
    have h2' : dist A C = dist A B := hAC
    have h3 : ‖(B - A) - (C - A)‖^2 = (dist A B)^2 := by rw [hnd]
    have h4 : ‖(B - A) - (C - A)‖^2 =
        ‖B - A‖^2 + ‖C - A‖^2 - 2 * ⟪B - A, C - A⟫_ℝ := by
      rw [norm_sub_pow_two_real]
      ring
    linarith
  have hdiffvec : cpt A B C p - cpt A B C q =
      (p.1 - q.1) • (B - A) + (p.2 - q.2) • (C - A) := by
    simp only [cpt]
    module
  rw [dist_eq_norm, hdiffvec]
  have hnorm : ‖(p.1 - q.1) • (B - A) + (p.2 - q.2) • (C - A)‖ ^ 2 =
      (p.1 - q.1)^2 * ‖B - A‖^2 + (p.2 - q.2)^2 * ‖C - A‖^2 +
        2 * (p.1 - q.1) * (p.2 - q.2) * ⟪B - A, C - A⟫_ℝ := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnorm, hn1, hn2, hinner]
  ring

private lemma seg_BC_cpt (A B C : Plane) (t : ℝ) :
    (1 - t) • B + t • C = cpt A B C (1 - t, t) := by
  simp only [cpt]; module

private lemma seg_CA_cpt (A B C : Plane) (s : ℝ) :
    (1 - s) • C + s • A = cpt A B C (0, 1 - s) := by
  simp only [cpt]; module

private lemma seg_AB_cpt (A B C : Plane) (u : ℝ) :
    (1 - u) • A + u • B = cpt A B C (u, 0) := by
  simp only [cpt]; module

private lemma cpt_A (A B C : Plane) : cpt A B C (0, 0) = A := by
  simp only [cpt]; module

private lemma cpt_B (A B C : Plane) : cpt A B C (1, 0) = B := by
  simp only [cpt]; module

private lemma cpt_C (A B C : Plane) : cpt A B C (0, 1) = C := by
  simp only [cpt]; module

private lemma cross_ne_of_strict {p : Fin 6 → Plane} (h : strictlyConvexHexagon p)
    {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    cross (p j - p i) (p k - p i) ≠ 0 := by
  rcases h with h | h
  · exact ne_of_gt (h i j k hij hjk)
  · exact ne_of_lt (h i j k hij hjk)

example : (0 : Fin 6) < 4 := by decide
example : (next (1 : Fin 6)) = 2 := by decide


private def quad (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

private lemma eq_of_sq_eq_sq_of_mul_pos {u v : ℝ} (h : u ^ 2 = v ^ 2) (hp : 0 < u * v) :
    u = v := by
  have h1 : (u - v) * (u + v) = 0 := by nlinarith [h]
  have h2 : u + v ≠ 0 := by intro hh; nlinarith [hp, hh]
  have h3 : u - v = 0 := by
    rcases mul_eq_zero.mp h1 with h4 | h4
    · exact h4
    · exact absurd h4 h2
  linarith


private lemma elim_core (a d x y : ℝ)
    (hD2 : 3 * a * y + d * x + d * y + x * y - x + y ^ 2 - y = 0)
    (hD3 : -3 * a * x + 3 * a * y - d * x + 2 * d * y - x ^ 2 + x + y ^ 2 - 2 * y = 0)
    (hld : a + d < 1) (hd1 : d < 1) : x = 0 ∧ y = 0 := by
  let Q : ℝ := 3 * a ^ 2 + 3 * a * d + 3 * a * x - 3 * a + d ^ 2 + d * x - 2 * d + x ^ 2 - x + 1
  have hQ : 0 < Q := by
    have hQeq : Q = (x + (3 * a + d - 1) / 2) ^ 2 + 3 * (a + d - 1) ^ 2 / 4 := by
      dsimp only [Q]; ring
    rw [hQeq]
    have h1 : 0 ≤ (x + (3 * a + d - 1) / 2) ^ 2 := sq_nonneg _
    have h2 : 0 < (a + d - 1) ^ 2 := by
      have hne : a + d - 1 ≠ 0 := by linarith
      exact pow_two_pos_of_ne_zero hne
    nlinarith
  have hR : 3 * x * (d - 1) * Q = 0 := by
    have hA : (3 * a * d - 3 * a + 2 * d ^ 2 + d * y - 4 * d + x ^ 2 - x * y - y + 2) *
          (3 * a * y + d * x + d * y + x * y - x + y ^ 2 - y) +
        (-3 * a * d + 3 * a - d ^ 2 - 2 * d * x - d * y + 2 * d + x * y + 2 * x + y - 1) *
          (-3 * a * x + 3 * a * y - d * x + 2 * d * y - x ^ 2 + x + y ^ 2 - 2 * y) =
        3 * x * (d - 1) * Q := by
      dsimp only [Q]; ring
    rw [hD2, hD3] at hA
    linarith
  have hx : x = 0 := by
    have hQne : Q ≠ 0 := ne_of_gt hQ
    have hd1ne : d - 1 ≠ 0 := by linarith
    rcases mul_eq_zero.mp hR with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · norm_num at h''
        · exact h''
      · exact absurd h' hd1ne
    · exact absurd h hQne
  have hy : y = 0 := by
    have hD2' : y * (3 * a + d + y - 1) = 0 := by
      rw [hx] at hD2
      linear_combination hD2
    have hD3' : y * (3 * a + 2 * d + y - 2) = 0 := by
      rw [hx] at hD3
      linear_combination hD3
    by_contra hyne
    have h2a : 3 * a + d + y - 1 = 0 := by
      rcases mul_eq_zero.mp hD2' with h | h
      · exact absurd h hyne
      · exact h
    have h3a : 3 * a + 2 * d + y - 2 = 0 := by
      rcases mul_eq_zero.mp hD3' with h | h
      · exact absurd h hyne
      · exact h
    linarith
  exact ⟨hx, hy⟩

public theorem imo_2005_p1 : statement := by
  intro A B C p hEq h0seg h1seg h2seg h3seg h4seg h5seg hconv hside
  have heq : equilateralTriangle A B C := hEq
  obtain ⟨hAB, hBC, hL⟩ := hEq
  obtain ⟨l0, hl0lo, hl0hi, hp0raw⟩ := h0seg
  obtain ⟨l1, hl1lo, hl1hi, hp1raw⟩ := h1seg
  obtain ⟨m1, hm1lo, hm1hi, hp2raw⟩ := h2seg
  obtain ⟨m2, hm2lo, hm2hi, hp3raw⟩ := h3seg
  obtain ⟨n1, hn1lo, hn1hi, hp4raw⟩ := h4seg
  obtain ⟨n2, hn2lo, hn2hi, hp5raw⟩ := h5seg
  have hp0 : p 0 = cpt A B C (1 - l0, l0) := by
    rw [hp0raw, seg_BC_cpt]
  have hp1 : p 1 = cpt A B C (1 - l1, l1) := by
    rw [hp1raw, seg_BC_cpt]
  have hp2 : p 2 = cpt A B C (0, 1 - m1) := by
    rw [hp2raw, seg_CA_cpt]
  have hp3 : p 3 = cpt A B C (0, 1 - m2) := by
    rw [hp3raw, seg_CA_cpt]
  have hp4 : p 4 = cpt A B C (n1, 0) := by
    rw [hp4raw, seg_AB_cpt]
  have hp5 : p 5 = cpt A B C (n2, 0) := by
    rw [hp5raw, seg_AB_cpt]
  -- interiority of all six segment parameters, from strict convexity
  have hl0pos : 0 < l0 := by
    rcases lt_or_eq_of_le hl0lo with hlt | heq
    · exact hlt
    · exfalso
      have h0 : p 0 = cpt A B C (1, 0) := by simpa [← heq] using hp0
      refine (cross_ne_of_strict hconv (i := 0) (j := 4) (k := 5) (by decide) (by decide)) ?_
      rw [h0, hp4, hp5]
      simp only [cross_cpt]
      ring
  have hl0lt1 : l0 < 1 := by
    rcases lt_or_eq_of_le hl0hi with hlt | heq
    · exact hlt
    · exfalso
      have h0 : p 0 = cpt A B C (0, 1) := by simpa [← heq] using hp0
      refine (cross_ne_of_strict hconv (i := 0) (j := 2) (k := 3) (by decide) (by decide)) ?_
      rw [h0, hp2, hp3]
      simp only [cross_cpt]
      ring
  have hl1pos : 0 < l1 := by
    rcases lt_or_eq_of_le hl1lo with hlt | heq
    · exact hlt
    · exfalso
      have h1 : p 1 = cpt A B C (1, 0) := by simpa [← heq] using hp1
      refine (cross_ne_of_strict hconv (i := 1) (j := 4) (k := 5) (by decide) (by decide)) ?_
      rw [h1, hp4, hp5]
      simp only [cross_cpt]
      ring
  have hl1lt1 : l1 < 1 := by
    rcases lt_or_eq_of_le hl1hi with hlt | heq
    · exact hlt
    · exfalso
      have h1 : p 1 = cpt A B C (0, 1) := by simpa [← heq] using hp1
      refine (cross_ne_of_strict hconv (i := 1) (j := 2) (k := 3) (by decide) (by decide)) ?_
      rw [h1, hp2, hp3]
      simp only [cross_cpt]
      ring
  have hm1pos : 0 < m1 := by
    rcases lt_or_eq_of_le hm1lo with hlt | heq
    · exact hlt
    · exfalso
      have h2 : p 2 = cpt A B C (0, 1) := by simpa [← heq] using hp2
      refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 2) (by decide) (by decide)) ?_
      rw [hp0, hp1, h2]
      simp only [cross_cpt]
      ring
  have hm1lt1 : m1 < 1 := by
    rcases lt_or_eq_of_le hm1hi with hlt | heq
    · exact hlt
    · exfalso
      have h2 : p 2 = cpt A B C (0, 0) := by simpa [← heq] using hp2
      refine (cross_ne_of_strict hconv (i := 2) (j := 4) (k := 5) (by decide) (by decide)) ?_
      rw [h2, hp4, hp5]
      simp only [cross_cpt]
      ring
  have hm2pos : 0 < m2 := by
    rcases lt_or_eq_of_le hm2lo with hlt | heq
    · exact hlt
    · exfalso
      have h3 : p 3 = cpt A B C (0, 1) := by simpa [← heq] using hp3
      refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 3) (by decide) (by decide)) ?_
      rw [hp0, hp1, h3]
      simp only [cross_cpt]
      ring
  have hm2lt1 : m2 < 1 := by
    rcases lt_or_eq_of_le hm2hi with hlt | heq
    · exact hlt
    · exfalso
      have h3 : p 3 = cpt A B C (0, 0) := by simpa [← heq] using hp3
      refine (cross_ne_of_strict hconv (i := 3) (j := 4) (k := 5) (by decide) (by decide)) ?_
      rw [h3, hp4, hp5]
      simp only [cross_cpt]
      ring
  have hn1pos : 0 < n1 := by
    rcases lt_or_eq_of_le hn1lo with hlt | heq
    · exact hlt
    · exfalso
      have h4 : p 4 = cpt A B C (0, 0) := by simpa [← heq] using hp4
      refine (cross_ne_of_strict hconv (i := 2) (j := 3) (k := 4) (by decide) (by decide)) ?_
      rw [hp2, hp3, h4]
      simp only [cross_cpt]
      ring
  have hn1lt1 : n1 < 1 := by
    rcases lt_or_eq_of_le hn1hi with hlt | heq
    · exact hlt
    · exfalso
      have h4 : p 4 = cpt A B C (1, 0) := by simpa [← heq] using hp4
      refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 4) (by decide) (by decide)) ?_
      rw [hp0, hp1, h4]
      simp only [cross_cpt]
      ring
  have hn2pos : 0 < n2 := by
    rcases lt_or_eq_of_le hn2lo with hlt | heq
    · exact hlt
    · exfalso
      have h5 : p 5 = cpt A B C (0, 0) := by simpa [← heq] using hp5
      refine (cross_ne_of_strict hconv (i := 2) (j := 3) (k := 5) (by decide) (by decide)) ?_
      rw [hp2, hp3, h5]
      simp only [cross_cpt]
      ring
  have hn2lt1 : n2 < 1 := by
    rcases lt_or_eq_of_le hn2hi with hlt | heq
    · exact hlt
    · exfalso
      have h5 : p 5 = cpt A B C (1, 0) := by simpa [← heq] using hp5
      refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 5) (by decide) (by decide)) ?_
      rw [hp0, hp1, h5]
      simp only [cross_cpt]
      ring
  
  set d : ℝ := l1 - l0 with hd_def
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hl : l1 = l0 := by dsimp only [d] at hd0; linarith
    have h10 : p 1 = p 0 := by rw [hp1, hp0, hl]
    refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 2) (by decide) (by decide)) ?_
    rw [h10]
    simp [cross]
  have hd_lt1 : d < 1 := by dsimp only [d]; linarith
  have hld_lt1 : l0 + d < 1 := by dsimp only [d]; linarith
  -- read off the squared side-length equalities
  have hnext1 : next (1 : Fin 6) = 2 := by decide
  have hnext2 : next (2 : Fin 6) = 3 := by decide
  have hnext3 : next (3 : Fin 6) = 4 := by decide
  have hnext4 : next (4 : Fin 6) = 5 := by decide
  have hnext5 : next (5 : Fin 6) = 0 := by decide
  have hs1 : dist (p 1) (p (next 1)) = dist (p 0) (p 1) := hside 1
  have hs2 : dist (p 2) (p (next 2)) = dist (p 0) (p 1) := hside 2
  have hs3 : dist (p 3) (p (next 3)) = dist (p 0) (p 1) := hside 3
  have hs4 : dist (p 4) (p (next 4)) = dist (p 0) (p 1) := hside 4
  have hs5 : dist (p 5) (p (next 5)) = dist (p 0) (p 1) := hside 5
  rw [hnext1] at hs1
  rw [hnext2] at hs2
  rw [hnext3] at hs3
  rw [hnext4] at hs4
  rw [hnext5] at hs5
  have hL2pos : (0 : ℝ) < (dist A B)^2 := pow_pos hL 2
  have hμsq : (m2 - m1)^2 = d^2 := by
    have h := congrArg (fun x : ℝ => x^2) hs2
    simp only [hp2, hp3, hp0, hp1] at h
    rw [dist_cpt_sq heq, dist_cpt_sq heq] at h
    have h' : (dist A B)^2 * (m2 - m1)^2 = (dist A B)^2 * d^2 := by
      dsimp only [d]
      ring_nf at h ⊢
      exact h
    exact mul_left_cancel₀ (ne_of_gt hL2pos) h'
  have hνsq : (n2 - n1)^2 = d^2 := by
    have h := congrArg (fun x : ℝ => x^2) hs4
    simp only [hp4, hp5, hp0, hp1] at h
    rw [dist_cpt_sq heq, dist_cpt_sq heq] at h
    have h' : (dist A B)^2 * (n2 - n1)^2 = (dist A B)^2 * d^2 := by
      dsimp only [d]
      ring_nf at h ⊢
      exact h
    exact mul_left_cancel₀ (ne_of_gt hL2pos) h'
  have hE1raw : quad (1 - l1) m1 = d^2 := by
    have h := congrArg (fun x : ℝ => x^2) hs1
    simp only [hp1, hp2, hp0] at h
    rw [dist_cpt_sq heq, dist_cpt_sq heq] at h
    have h' : (dist A B)^2 * quad (1 - l1) m1 = (dist A B)^2 * d^2 := by
      dsimp only [quad, d]
      ring_nf at h ⊢
      exact h
    exact mul_left_cancel₀ (ne_of_gt hL2pos) h'
  have hE2raw : quad n1 (1 - m2) = d^2 := by
    have h := congrArg (fun x : ℝ => x^2) hs3
    simp only [hp3, hp4, hp0, hp1] at h
    rw [dist_cpt_sq heq, dist_cpt_sq heq] at h
    have h' : (dist A B)^2 * quad n1 (1 - m2) = (dist A B)^2 * d^2 := by
      dsimp only [quad, d]
      ring_nf at h ⊢
      exact h
    exact mul_left_cancel₀ (ne_of_gt hL2pos) h'
  have hE3raw : quad (n2 + l0 - 1) l0 = d^2 := by
    have h := congrArg (fun x : ℝ => x^2) hs5
    simp only [hp5, hp0, hp1] at h
    rw [dist_cpt_sq heq, dist_cpt_sq heq] at h
    have h' : (dist A B)^2 * quad (n2 + l0 - 1) l0 = (dist A B)^2 * d^2 := by
      dsimp only [quad, d]
      ring_nf at h ⊢
      exact h
    exact mul_left_cancel₀ (ne_of_gt hL2pos) h'
  -- turn signs
  let C0 : ℝ := cross (B - A) (C - A)
  let P12 : ℝ := cross (p 1 - p 0) (p 2 - p 0)
  let P23 : ℝ := cross (p 2 - p 1) (p 3 - p 1)
  let P34 : ℝ := cross (p 3 - p 2) (p 4 - p 2)
  let P45 : ℝ := cross (p 4 - p 3) (p 5 - p 3)
  have hP12 : P12 = (d * m1) * C0 := by
    dsimp only [P12]
    rw [hp0, hp1, hp2, cross_cpt]
    simp only [C0, d]
    ring
  have hP23 : P23 = ((1 - l1) * (m2 - m1)) * C0 := by
    dsimp only [P23]
    rw [hp1, hp2, hp3, cross_cpt]
    simp only [C0]
    ring
  have hP34 : P34 = ((m2 - m1) * n1) * C0 := by
    dsimp only [P34]
    rw [hp2, hp3, hp4, cross_cpt]
    simp only [C0]
    ring
  have hP45 : P45 = ((1 - m2) * (n2 - n1)) * C0 := by
    dsimp only [P45]
    rw [hp3, hp4, hp5, cross_cpt]
    simp only [C0]
    ring
  have hsign : (0 < P12 ∧ 0 < P23 ∧ 0 < P34 ∧ 0 < P45) ∨
      (P12 < 0 ∧ P23 < 0 ∧ P34 < 0 ∧ P45 < 0) := by
    rcases hconv with h | h
    · left
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [P12]; exact h 0 1 2 (by decide) (by decide)
      · dsimp only [P23]; exact h 1 2 3 (by decide) (by decide)
      · dsimp only [P34]; exact h 2 3 4 (by decide) (by decide)
      · dsimp only [P45]; exact h 3 4 5 (by decide) (by decide)
    · right
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [P12]; exact h 0 1 2 (by decide) (by decide)
      · dsimp only [P23]; exact h 1 2 3 (by decide) (by decide)
      · dsimp only [P34]; exact h 2 3 4 (by decide) (by decide)
      · dsimp only [P45]; exact h 3 4 5 (by decide) (by decide)
  have hC0ne : C0 ≠ 0 := by
    intro h0
    have hP12ne : P12 ≠ 0 := by
      rcases hsign with ⟨h1, _, _, _⟩ | ⟨h1, _, _, _⟩ <;> linarith
    rw [hP12, h0, mul_zero] at hP12ne
    exact hP12ne rfl
  have h12 : 0 < P12 * P23 := by
    rcases hsign with ⟨a, b, _, _⟩ | ⟨a, b, _, _⟩
    · exact mul_pos a b
    · exact mul_pos_of_neg_of_neg a b
  have h14 : 0 < P12 * P45 := by
    rcases hsign with ⟨a, _, _, b⟩ | ⟨a, _, _, b⟩
    · exact mul_pos a b
    · exact mul_pos_of_neg_of_neg a b
  have h34 : 0 < P34 * P45 := by
    rcases hsign with ⟨_, _, a, b⟩ | ⟨_, _, a, b⟩
    · exact mul_pos a b
    · exact mul_pos_of_neg_of_neg a b
  have hC0sq : 0 < C0^2 := sq_pos_of_ne_zero hC0ne
  have hdm : 0 < (m2 - m1) * d := by
    have hprod : 0 < ((m2 - m1) * d) * (m1 * (1 - l1) * C0^2) := by
      have heq : P12 * P23 = ((m2 - m1) * d) * (m1 * (1 - l1) * C0^2) := by
        rw [hP12, hP23]; ring
      rwa [heq] at h12
    have hfac : 0 < m1 * (1 - l1) * C0^2 := by
      have h1 : 0 < m1 := hm1pos
      have h2 : 0 < 1 - l1 := by linarith
      positivity
    exact (mul_pos_iff_of_pos_right hfac).mp hprod
  have hdn : 0 < (n2 - n1) * d := by
    have hprod : 0 < ((n2 - n1) * d) * (m1 * (1 - m2) * C0^2) := by
      have heq : P12 * P45 = ((n2 - n1) * d) * (m1 * (1 - m2) * C0^2) := by
        rw [hP12, hP45]; ring
      rwa [heq] at h14
    have hfac : 0 < m1 * (1 - m2) * C0^2 := by
      have h1 : 0 < m1 := hm1pos
      have h2 : 0 < 1 - m2 := by linarith
      positivity
    exact (mul_pos_iff_of_pos_right hfac).mp hprod
  have hmn : 0 < (m2 - m1) * (n2 - n1) := by
    have hprod : 0 < ((m2 - m1) * (n2 - n1)) * (n1 * (1 - m2) * C0^2) := by
      have heq : P34 * P45 = ((m2 - m1) * (n2 - n1)) * (n1 * (1 - m2) * C0^2) := by
        rw [hP34, hP45]; ring
      rwa [heq] at h34
    have hfac : 0 < n1 * (1 - m2) * C0^2 := by
      have h1 : 0 < n1 := hn1pos
      have h2 : 0 < 1 - m2 := by linarith
      positivity
    exact (mul_pos_iff_of_pos_right hfac).mp hprod
  have hμ : m2 - m1 = d := eq_of_sq_eq_sq_of_mul_pos hμsq hdm
  have hν : n2 - n1 = d := eq_of_sq_eq_sq_of_mul_pos hνsq hdn
  have hm2 : m2 = m1 + d := by linarith
  have hn2 : n2 = n1 + d := by linarith
  
  -- convert the raw equations into the E1,E2,E3 form
  have hl1eq : l1 = l0 + d := by dsimp only [d]; ring
  have hE1 : quad (1 - l0 - d) m1 = d^2 := by
    rw [hl1eq] at hE1raw
    have harg : 1 - (l0 + d) = 1 - l0 - d := by ring
    rwa [harg] at hE1raw
  have hE2 : quad n1 (1 - m1 - d) = d^2 := by
    rw [hm2] at hE2raw
    have harg : 1 - (m1 + d) = 1 - m1 - d := by ring
    rwa [harg] at hE2raw
  have hE3 : quad (l0 + n1 + d - 1) l0 = d^2 := by
    rw [hn2] at hE3raw
    have harg : (n1 + d) + l0 - 1 = l0 + n1 + d - 1 := by ring
    rwa [harg] at hE3raw
  -- eliminate the differences
  let x : ℝ := m1 - l0
  let y : ℝ := n1 - l0
  have hm1x : m1 = l0 + x := by dsimp only [x]; ring
  have hn1y : n1 = l0 + y := by dsimp only [y]; ring
  have hD2 : 3 * l0 * y + d * x + d * y + x * y - x + y ^ 2 - y = 0 := by
    have e1 : quad (1 - l0 - d) (l0 + x) = d^2 := by rwa [← hm1x]
    have e2 : quad (l0 + y) (1 - (l0 + x) - d) = d^2 := by
      rw [← hm1x, ← hn1y]; exact hE2
    dsimp only [quad] at e1 e2
    linear_combination e2 - e1
  have hD3 : -3 * l0 * x + 3 * l0 * y - d * x + 2 * d * y - x ^ 2 + x + y ^ 2 - 2 * y = 0 := by
    have e1 : quad (1 - l0 - d) (l0 + x) = d^2 := by rwa [← hm1x]
    have e3 : quad (l0 + (l0 + y) + d - 1) l0 = d^2 := by
      rw [← hn1y]; exact hE3
    dsimp only [quad] at e1 e3
    linear_combination e3 - e1
  obtain ⟨hx, hy⟩ := elim_core l0 d x y hD2 hD3 hld_lt1 hd_lt1
  have hm1eq : m1 = l0 := by dsimp only [x] at hx; linarith
  have hn1eq : n1 = l0 := by dsimp only [y] at hy; linarith
  have hm2eq : m2 = l0 + d := by rw [hm2, hm1eq]
  have hn2eq : n2 = l0 + d := by rw [hn2, hn1eq]
  -- coordinate forms after symmetry
  have hp1f : p 1 = cpt A B C (1 - l0 - d, l0 + d) := by
    rw [hp1]
    congr 1
    apply Prod.ext <;> dsimp only [d] <;> ring
  have hp3f : p 3 = cpt A B C (0, 1 - l0 - d) := by
    rw [hp3]
    congr 1
    apply Prod.ext
    · rfl
    · rw [hm2eq]; ring
  have hp5f : p 5 = cpt A B C (l0 + d, 0) := by
    rw [hp5]
    congr 1
    apply Prod.ext
    · rw [hn2eq]
    · rfl
  -- the quadratic relation, from E1
  have hq : 3 * l0 ^ 2 + 3 * l0 * d - 3 * l0 - 2 * d + 1 = 0 := by
    have h := hE1
    rw [hm1eq] at h
    dsimp only [quad] at h
    linear_combination h
  -- common point: the centroid
  let X : Plane := cpt A B C (1 / 3, 1 / 3)
  -- helper to compute the coordinate cross for any of the three lines
  have hcross_common : ∀ (P Q : ℝ × ℝ),
      (P.1 - Q.1) * ((1 : ℝ) / 3 - Q.2) - (P.2 - Q.2) * ((1 : ℝ) / 3 - Q.1) = 0 →
      cross (cpt A B C P - cpt A B C Q) (X - cpt A B C Q) = 0 := by
    intro P Q h
    dsimp only [X]
    rw [cross_cpt]
    rw [h]
    simp
  have hline1 : cross (p 3 - p 0) (X - p 0) = 0 := by
    rw [hp0, hp3f]
    refine hcross_common (0, 1 - l0 - d) (1 - l0, l0) ?_
    have hcoord : (0 - (1 - l0)) * (1 / 3 - l0) - ((1 - l0 - d) - l0) * (1 / 3 - (1 - l0)) =
        (3 * l0 ^ 2 + 3 * l0 * d - 3 * l0 - 2 * d + 1) / 3 := by ring
    rw [hcoord, hq]
    norm_num
  have hline2 : cross (p 5 - p 2) (X - p 2) = 0 := by
    have hp2f : p 2 = cpt A B C (0, 1 - l0) := by
      rw [hp2]
      congr 1
      apply Prod.ext
      · rfl
      · rw [hm1eq]
    rw [hp2f, hp5f]
    refine hcross_common (l0 + d, 0) (0, 1 - l0) ?_
    have hcoord : ((l0 + d) - 0) * (1 / 3 - (1 - l0)) - (0 - (1 - l0)) * (1 / 3 - 0) =
        (3 * l0 ^ 2 + 3 * l0 * d - 3 * l0 - 2 * d + 1) / 3 := by ring
    rw [hcoord, hq]
    norm_num
  have hline3 : cross (p 1 - p 4) (X - p 4) = 0 := by
    have hp4f : p 4 = cpt A B C (l0, 0) := by
      rw [hp4]
      congr 1
      apply Prod.ext
      · rw [hn1eq]
      · rfl
    rw [hp4f, hp1f]
    refine hcross_common (1 - l0 - d, l0 + d) (l0, 0) ?_
    have hcoord : ((1 - l0 - d) - l0) * (1 / 3 - 0) - ((l0 + d) - 0) * (1 / 3 - l0) =
        (3 * l0 ^ 2 + 3 * l0 * d - 3 * l0 - 2 * d + 1) / 3 := by ring
    rw [hcoord, hq]
    norm_num
  -- distinct endpoints
  have h03 : p 0 ≠ p 3 := by
    intro h
    refine (cross_ne_of_strict hconv (i := 0) (j := 1) (k := 3) (by decide) (by decide)) ?_
    rw [h]
    simp [cross]
  have h25 : p 2 ≠ p 5 := by
    intro h
    refine (cross_ne_of_strict hconv (i := 2) (j := 3) (k := 5) (by decide) (by decide)) ?_
    rw [h]
    simp [cross]
  have h41 : p 4 ≠ p 1 := by
    intro h
    refine (cross_ne_of_strict hconv (i := 1) (j := 4) (k := 5) (by decide) (by decide)) ?_
    rw [h]
    simp [cross]
  refine ⟨X, ⟨h03, hline1⟩, ⟨h25, hline2⟩, ⟨h41, hline3⟩⟩

end Imo2005P1
