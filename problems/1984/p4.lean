/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1984/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1984P4` -> `Imo1984P4`; `public theorem main`
-> `public theorem imo_1984_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

namespace Imo1984P4

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  (1 / 2 : ℝ) • (A + B)

/-- The distance from a point `P` to the line through `C` and `D`. -/
@[expose] public noncomputable def lineDistance (P C D : Plane) : ℝ :=
  |cross (D - C) (P - C)| / ‖D - C‖

/-- The quadrilateral `ABCD` turns strictly to the left at each of its four
vertices, in the order `A, B, C, D`. -/
@[expose] public def turnsLeft (A B C D : Plane) : Prop :=
  cross (B - A) (C - B) > 0 ∧
    cross (C - B) (D - C) > 0 ∧
      cross (D - C) (A - D) > 0 ∧
        cross (A - D) (B - A) > 0

/-- The quadrilateral `ABCD` turns strictly to the right at each of its four
vertices, in the order `A, B, C, D`. -/
@[expose] public def turnsRight (A B C D : Plane) : Prop :=
  cross (B - A) (C - B) < 0 ∧
    cross (C - B) (D - C) < 0 ∧
      cross (D - C) (A - D) < 0 ∧
        cross (A - D) (B - A) < 0

/-- `ABCD` is a strictly convex quadrilateral in the cyclic order
`A, B, C, D`, in either orientation. All four consecutive turns have the
same strict sign. -/
@[expose] public def isConvexQuad (A B C D : Plane) : Prop :=
  turnsLeft A B C D ∨ turnsRight A B C D

/-- Complete statement of IMO 1984 Problem 4.

For a convex quadrilateral `ABCD` such that the line `CD` is tangent to the
circle with diameter `AB` (distance from the midpoint of `AB` to the line
`CD` equals `AB/2`), the line `AB` is tangent to the circle with diameter
`CD` (distance from the midpoint of `CD` to `AB` equals `CD/2`) if and only
if the lines `BC` and `AD` are parallel. Parallelism is encoded as the
vanishing of the cross product of the direction vectors `C - B` and `D - A`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Plane,
    isConvexQuad A B C D →
      lineDistance (midpoint A B) C D = ‖A - B‖ / 2 →
        (lineDistance (midpoint C D) A B = ‖C - D‖ / 2 ↔
          cross (C - B) (D - A) = 0)

/-! ### Proof-stage auxiliary lemmas -/

/-- The signed turn relation among the four consecutive edge cross products. -/
private lemma cross_turn_relation (A B C D : Plane) :
    cross (A - D) (B - A) =
      cross (B - A) (C - B) + cross (D - C) (A - D) -
        cross (C - B) (D - C) := by
  simp only [cross, PiLp.sub_apply]
  ring

/-- The parallelism cross product in terms of two consecutive turns. -/
private lemma cross_parallel_relation (A B C D : Plane) :
    cross (C - B) (D - A) =
      cross (C - B) (D - C) - cross (B - A) (C - B) := by
  simp only [cross, PiLp.sub_apply]
  ring

/-- The turn at `C` expressed through the midpoint of `AB`. -/
private lemma cross_w_midAB (A B C D : Plane) :
    cross (D - C) (midpoint A B - C) =
      (cross (C - B) (D - C) + cross (D - C) (A - D)) / 2 := by
  simp only [cross, midpoint, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The turn at `A` expressed through the midpoint of `CD`. -/
private lemma cross_u_midCD (A B C D : Plane) :
    cross (B - A) (midpoint C D - A) =
      (cross (B - A) (C - B) + cross (A - D) (B - A)) / 2 := by
  simp only [cross, midpoint, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

public theorem imo_1984_p4 : statement := by
  intro A B C D hconv h1
  let s1 := cross (B - A) (C - B)
  let s2 := cross (C - B) (D - C)
  let s3 := cross (D - C) (A - D)
  let s4 := cross (A - D) (B - A)
  have hs4rel : s4 = s1 + s3 - s2 := by
    dsimp [s1, s2, s3, s4]
    exact cross_turn_relation A B C D
  have hparrel : cross (C - B) (D - A) = s2 - s1 := by
    dsimp [s1, s2]
    exact cross_parallel_relation A B C D
  have hcross1 : cross (D - C) (midpoint A B - C) = (s2 + s3) / 2 := by
    dsimp [s2, s3]
    exact cross_w_midAB A B C D
  have hcross2 : cross (B - A) (midpoint C D - A) = (s1 + s4) / 2 := by
    dsimp [s1, s4]
    exact cross_u_midCD A B C D
  have hsign : (0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4) ∨
      (s1 < 0 ∧ s2 < 0 ∧ s3 < 0 ∧ s4 < 0) := by
    rcases hconv with hL | hR
    · exact Or.inl ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩
    · exact Or.inr ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  have hs1ne : s1 ≠ 0 := by
    rcases hsign with h | h <;> linarith [h.1]
  have hs3ne : s3 ≠ 0 := by
    rcases hsign with h | h <;> linarith [h.2.2.1]
  have hu_ne : B - A ≠ 0 := by
    intro h0
    apply hs1ne
    dsimp [s1]
    rw [h0]
    simp [cross]
  have hw_ne : D - C ≠ 0 := by
    intro h0
    apply hs3ne
    dsimp [s3]
    rw [h0]
    simp [cross]
  have hu_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr hu_ne
  have hw_pos : 0 < ‖D - C‖ := norm_pos_iff.mpr hw_ne
  let N := ‖B - A‖ * ‖D - C‖
  have h1abs : |s2 + s3| = N := by
    have h := h1
    rw [lineDistance, hcross1] at h
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    field_simp [ne_of_gt hw_pos] at h
    rw [norm_sub_rev A B] at h
    dsimp [N]
    linarith
  have h2abs_of : lineDistance (midpoint C D) A B = ‖C - D‖ / 2 → |s1 + s4| = N := by
    intro h2
    have h := h2
    rw [lineDistance, hcross2, norm_sub_rev C D] at h
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    field_simp [ne_of_gt hu_pos] at h
    dsimp [N]
    nlinarith [h]
  have hkey : ∀ σ : ℝ, |σ| = 1 →
      s1 = σ * |s1| → s2 = σ * |s2| → s3 = σ * |s3| → s4 = σ * |s4| →
      (lineDistance (midpoint C D) A B = ‖C - D‖ / 2 ↔
        cross (C - B) (D - A) = 0) := by
    intro σ hσ hs1σ hs2σ hs3σ hs4σ
    have hsum14 : s1 + s4 = σ * |s1 + s4| := by
      have h1' : s1 + s4 = σ * (|s1| + |s4|) := by
        conv_lhs => rw [hs1σ, hs4σ]
        ring
      have h2' : |s1 + s4| = |s1| + |s4| := by
        rw [h1', abs_mul, hσ, one_mul,
          abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      calc
        s1 + s4 = σ * (|s1| + |s4|) := h1'
        _ = σ * |s1 + s4| := by rw [h2']
    have hsum23 : s2 + s3 = σ * |s2 + s3| := by
      have h1' : s2 + s3 = σ * (|s2| + |s3|) := by
        conv_lhs => rw [hs2σ, hs3σ]
        ring
      have h2' : |s2 + s3| = |s2| + |s3| := by
        rw [h1', abs_mul, hσ, one_mul,
          abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      calc
        s2 + s3 = σ * (|s2| + |s3|) := h1'
        _ = σ * |s2 + s3| := by rw [h2']
    constructor
    · intro h2d
      have h2abs := h2abs_of h2d
      have hsum : s1 + s4 = s2 + s3 := by
        rw [hsum14, hsum23, h1abs, h2abs]
      have hs12 : s1 = s2 := by linarith [hs4rel, hsum]
      rw [hparrel, hs12, sub_self]
    · intro hpar
      have hs12 : s1 = s2 := by
        have h := hpar
        rw [hparrel] at h
        linarith
      have hs43 : s4 = s3 := by linarith [hs4rel, hs12]
      have hsum : s1 + s4 = s2 + s3 := by linarith [hs43, hs12]
      have h2abs : |s1 + s4| = N := by rw [hsum]; exact h1abs
      rw [lineDistance, hcross2, norm_sub_rev C D]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), h2abs]
      dsimp [N]
      field_simp [ne_of_gt hu_pos]
  rcases hsign with hL | hR
  · have hs1σ : s1 = (1 : ℝ) * |s1| := by rw [abs_of_pos hL.1]; ring
    have hs2σ : s2 = (1 : ℝ) * |s2| := by rw [abs_of_pos hL.2.1]; ring
    have hs3σ : s3 = (1 : ℝ) * |s3| := by rw [abs_of_pos hL.2.2.1]; ring
    have hs4σ : s4 = (1 : ℝ) * |s4| := by rw [abs_of_pos hL.2.2.2]; ring
    exact hkey 1 (by norm_num) hs1σ hs2σ hs3σ hs4σ
  · have hs1σ : s1 = (-1 : ℝ) * |s1| := by rw [abs_of_neg hR.1]; ring
    have hs2σ : s2 = (-1 : ℝ) * |s2| := by rw [abs_of_neg hR.2.1]; ring
    have hs3σ : s3 = (-1 : ℝ) * |s3| := by rw [abs_of_neg hR.2.2.1]; ring
    have hs4σ : s4 = (-1 : ℝ) * |s4| := by rw [abs_of_neg hR.2.2.2]; ring
    exact hkey (-1) (by norm_num) hs1σ hs2σ hs3σ hs4σ

end Imo1984P4
