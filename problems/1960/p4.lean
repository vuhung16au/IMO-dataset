/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1960/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1960P4` -> `Imo1960P4`; `public theorem main`
-> `public theorem imo_1960_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

namespace Imo1960P4

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points: `ABC` is a genuine triangle. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The midpoint of `B` and `C`. -/
@[expose] public noncomputable def midpoint (B C : Plane) : Plane :=
  (1 / 2 : ℝ) • (B + C)

/-- The distance from `P` to the line through `X` and `Y`, namely
`|(Y - X) × (P - X)| / ‖Y - X‖`. It is used only when `X ≠ Y`, which is
automatic in `validTriangle` because the triangle is non-collinear. -/
@[expose] public noncomputable def distToLine (P X Y : Plane) : ℝ :=
  |cross (Y - X) (P - X)| / ‖Y - X‖

/-- `ABC` is a nondegenerate triangle whose altitude from `A` is `ha`, whose
altitude from `B` is `hb`, and whose median from `A` is `ma`. The altitude
from `A` is the distance from `A` to the line `BC`; the altitude from `B` is
the distance from `B` to the line `AC`; the median from `A` is the distance
from `A` to the midpoint of `BC`. -/
@[expose] public noncomputable def validTriangle
    (ha hb ma : ℝ) (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    distToLine A B C = ha ∧
      distToLine B A C = hb ∧
        dist A (midpoint B C) = ma

/-- The necessary and sufficient existence condition for the data
`(ha, hb, ma)`: `ha ≤ ma`, `hb ≤ 2 * ma`, and not both `ma = ha` and
`hb = 2 * ma`. The last exception is the degenerate limiting case in which
`ha = ma` makes the triangle isosceles and `hb = 2 * ma` would force the base
to equal the sum of the two equal sides. -/
@[expose] public def existsCondition (ha hb ma : ℝ) : Prop :=
  ha ≤ ma ∧ hb ≤ 2 * ma ∧ ¬(ma = ha ∧ hb = 2 * ma)

/-- Complete statement of IMO 1960 Problem 4.

For every triple of positive real lengths `ha, hb, ma`, there exists a
nondegenerate triangle `ABC` with altitude from `A` equal to `ha`, altitude
from `B` equal to `hb`, and median from `A` equal to `ma` if and only if
`ha ≤ ma`, `hb ≤ 2 * ma`, and not `(ma = ha ∧ hb = 2 * ma)`.

The straightedge-and-compass construction itself is supplied in
`years/1960/solutions/p4.tex`; the Lean statement encodes the exact
existence/characterization content of the construction problem. Both
non-congruent solutions that can occur are covered by the existential:
`∃ A B C` ranges over all triangles in the plane with the stated
measurements. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ ha hb ma : ℝ,
    0 < ha → 0 < hb → 0 < ma →
      ((∃ A B C : Plane, validTriangle ha hb ma A B C) ↔
        existsCondition ha hb ma)

private def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma lagrange_id (u v : Plane) :
    cross u v ^ 2 + dot u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_plane u, norm_sq_plane v]
  unfold cross dot
  ring

private lemma abs_cross_le (u v : Plane) : |cross u v| ≤ ‖u‖ * ‖v‖ := by
  have h1 : |cross u v| ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs]
    have hlag := lagrange_id u v
    nlinarith [sq_nonneg (dot u v)]
  exact abs_le_of_sq_le_sq' h1 (mul_nonneg (norm_nonneg u) (norm_nonneg v)) |>.2

private lemma dot_eq_zero_of_abs_cross_eq (u v : Plane)
    (h : |cross u v| = ‖u‖ * ‖v‖) : dot u v = 0 := by
  have hsq : cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h1 := congrArg (· ^ 2) h
    rw [sq_abs] at h1
    nlinarith
  have hlag := lagrange_id u v
  have hdot : dot u v ^ 2 = 0 := by linarith
  exact sq_eq_zero_iff.mp hdot

private lemma cross_sub_midpoint_left (A B C : Plane) :
    cross (C - B) (A - B) = cross (C - B) (A - midpoint B C) := by
  unfold cross midpoint
  simp
  ring

private lemma cross_sub_midpoint_right (A B C : Plane) :
    cross (C - A) (B - A) = 2 * cross (C - A) (midpoint B C - A) := by
  unfold cross midpoint
  simp
  ring

private lemma cross_perm_left (A B C : Plane) :
    cross (C - B) (A - B) = cross (B - A) (C - A) := by
  unfold cross
  simp
  ring

private lemma cross_perm_right (A B C : Plane) :
    cross (C - A) (B - A) = -cross (B - A) (C - A) := by
  unfold cross
  simp
  ring

private lemma norm_sub_pos_of_noncollinear {A B C : Plane}
    (hnc : noncollinear A B C) : 0 < ‖C - B‖ ∧ 0 < ‖C - A‖ := by
  refine ⟨norm_pos_iff.mpr ?_, norm_pos_iff.mpr ?_⟩
  · intro h
    apply hnc
    rw [← cross_perm_left, h]
    unfold cross
    simp
  · intro h
    apply hnc
    rw [h]
    unfold cross
    simp

private lemma necessary_conditions {ha hb ma : ℝ}
    (hha : 0 < ha) (_hhb : 0 < hb) (hma : 0 < ma)
    (hex : ∃ A B C : Plane, validTriangle ha hb ma A B C) :
    existsCondition ha hb ma := by
  rcases hex with ⟨A, B, C, hnc, hdistA, hdistB, hmed⟩
  set M := midpoint B C
  have hM : ‖A - M‖ = ma := by
    rw [← dist_eq_norm]
    exact hmed
  have hM' : ‖M - A‖ = ma := by
    rw [norm_sub_rev]
    exact hM
  obtain ⟨hCB_pos, hCA_pos⟩ := norm_sub_pos_of_noncollinear hnc
  have h1 : ha ≤ ma := by
    rw [← hdistA]
    unfold distToLine
    rw [cross_sub_midpoint_left]
    rw [div_le_iff₀ hCB_pos]
    calc
      |cross (C - B) (A - M)| ≤ ‖C - B‖ * ‖A - M‖ := abs_cross_le _ _
      _ = ma * ‖C - B‖ := by rw [hM]; ring
  have h2 : hb ≤ 2 * ma := by
    rw [← hdistB]
    unfold distToLine
    rw [cross_sub_midpoint_right, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [div_le_iff₀ hCA_pos]
    calc
      2 * |cross (C - A) (M - A)| ≤ 2 * (‖C - A‖ * ‖M - A‖) := by
        gcongr
        exact abs_cross_le _ _
      _ = 2 * ma * ‖C - A‖ := by rw [hM']; ring
  refine ⟨h1, h2, ?_⟩
  rintro ⟨rfl, rfl⟩
  have heq_cross : |cross (C - B) (A - M)| = ‖C - B‖ * ‖A - M‖ := by
    have hA : |cross (C - B) (A - B)| = ma * ‖C - B‖ := by
      have := hdistA
      unfold distToLine at this
      exact (div_eq_iff hCB_pos.ne').mp this
    rw [cross_sub_midpoint_left] at hA
    rw [hA, hM]
    ring
  have hdot1 : dot (C - B) (A - M) = 0 :=
    dot_eq_zero_of_abs_cross_eq _ _ heq_cross
  have hdot2 : dot (C - M) (A - M) = 0 := by
    have hCB_eq : C - B = (2 : ℝ) • (C - M) := by
      simp only [M, midpoint]
      ext i
      simp
      ring
    rw [hCB_eq] at hdot1
    unfold dot at hdot1 ⊢
    simp at hdot1 ⊢
    linarith
  have hpyth : ‖C - A‖ ^ 2 = ‖C - M‖ ^ 2 + ‖A - M‖ ^ 2 := by
    rw [norm_sq_plane (C - A), norm_sq_plane (C - M), norm_sq_plane (A - M)]
    have hCA_split : ∀ i : Fin 2, (C - A) i = (C - M) i - (A - M) i := by
      intro i
      simp
    rw [hCA_split 0, hCA_split 1]
    unfold dot at hdot2
    nlinarith
  have harea : ma * ‖C - B‖ = 2 * ma * ‖C - A‖ := by
    have hA : |cross (C - B) (A - B)| = ma * ‖C - B‖ := by
      have := hdistA
      unfold distToLine at this
      exact (div_eq_iff hCB_pos.ne').mp this
    have hB : |cross (C - A) (B - A)| = 2 * ma * ‖C - A‖ := by
      have := hdistB
      unfold distToLine at this
      exact (div_eq_iff hCA_pos.ne').mp this
    rw [← hA, ← hB, cross_perm_left, cross_perm_right, abs_neg]
  have hCB_eq_norm : ‖C - B‖ = 2 * ‖C - M‖ := by
    have hCB_eq : C - B = (2 : ℝ) • (C - M) := by
      simp only [M, midpoint]
      ext i
      simp
      ring
    rw [hCB_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hCM_eq_CA : ‖C - M‖ = ‖C - A‖ := by
    nlinarith
  have hAM_zero : ‖A - M‖ ^ 2 = 0 := by
    rw [hCM_eq_CA] at hpyth
    linarith
  rw [hM] at hAM_zero
  nlinarith

private lemma exists_c (ha hb ma : ℝ) (hha : 0 < ha) (hhb : 0 < hb) (hma : 0 < ma)
    (h1 : ha ≤ ma) (h2 : hb ≤ 2 * ma) (h3 : ¬(ma = ha ∧ hb = 2 * ma)) :
    ∃ c : ℝ, 0 < c ∧
      (4 * ha ^ 2 - hb ^ 2) * c ^ 2 +
        2 * hb ^ 2 * Real.sqrt (ma ^ 2 - ha ^ 2) * c - hb ^ 2 * ma ^ 2 = 0 := by
  set x := Real.sqrt (ma ^ 2 - ha ^ 2)
  set y := Real.sqrt (4 * ma ^ 2 - hb ^ 2)
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hy_nonneg : 0 ≤ y := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = ma ^ 2 - ha ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy_sq : y ^ 2 = 4 * ma ^ 2 - hb ^ 2 := Real.sq_sqrt (by nlinarith)
  rcases lt_trichotomy hb (2 * ha) with hlt | heq | hgt
  · have hden : 0 < 4 * ha ^ 2 - hb ^ 2 := by nlinarith
    refine ⟨(hb * ha * y - hb ^ 2 * x) / (4 * ha ^ 2 - hb ^ 2), ?_, ?_⟩
    · apply div_pos _ hden
      have hsq : (hb ^ 2 * x) ^ 2 < (hb * ha * y) ^ 2 := by
        have hdiff : (hb * ha * y) ^ 2 - (hb ^ 2 * x) ^ 2 =
            hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2) := by
          calc
            (hb * ha * y) ^ 2 - (hb ^ 2 * x) ^ 2
                = hb ^ 2 * ha ^ 2 * y ^ 2 - hb ^ 4 * x ^ 2 := by ring
            _ = hb ^ 2 * ha ^ 2 * (4 * ma ^ 2 - hb ^ 2) - hb ^ 4 * (ma ^ 2 - ha ^ 2) := by
                rw [hy_sq, hx_sq]
            _ = hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2) := by ring
        have hpos : 0 < hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2) := by positivity
        linarith
      have hlt_abs : hb ^ 2 * x < hb * ha * y := by
        nlinarith [mul_nonneg (mul_nonneg hhb.le hha.le) hy_nonneg,
          mul_nonneg (sq_nonneg hb) hx_nonneg]
      linarith
    · have h_eq :
          (4 * ha ^ 2 - hb ^ 2) * ((hb * ha * y - hb ^ 2 * x) / (4 * ha ^ 2 - hb ^ 2)) ^ 2 +
            2 * hb ^ 2 * x * ((hb * ha * y - hb ^ 2 * x) / (4 * ha ^ 2 - hb ^ 2)) -
            hb ^ 2 * ma ^ 2 =
          ((hb * ha * y - hb ^ 2 * x) ^ 2 + 2 * hb ^ 2 * x * (hb * ha * y - hb ^ 2 * x) -
            hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2)) / (4 * ha ^ 2 - hb ^ 2) := by
        field_simp [hden.ne']
      rw [h_eq, div_eq_zero_iff]
      left
      calc
        (hb * ha * y - hb ^ 2 * x) ^ 2 + 2 * hb ^ 2 * x * (hb * ha * y - hb ^ 2 * x) -
            hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2)
            = hb ^ 2 * ha ^ 2 * y ^ 2 - hb ^ 4 * x ^ 2 -
                hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2) := by ring
        _ = hb ^ 2 * ha ^ 2 * (4 * ma ^ 2 - hb ^ 2) - hb ^ 4 * (ma ^ 2 - ha ^ 2) -
              hb ^ 2 * ma ^ 2 * (4 * ha ^ 2 - hb ^ 2) := by rw [hy_sq, hx_sq]
        _ = 0 := by ring
  · have hx_pos : 0 < x := by
      rw [lt_iff_le_and_ne]
      refine ⟨hx_nonneg, ?_⟩
      intro hzero
      have hzero_sq : x ^ 2 = 0 := by rw [← hzero]; ring
      rw [hx_sq] at hzero_sq
      have hma_eq : ma = ha := by nlinarith
      exact h3 ⟨hma_eq, by linarith⟩
    refine ⟨ma ^ 2 / (2 * x), by positivity, ?_⟩
    have hcoeff : 4 * ha ^ 2 - hb ^ 2 = 0 := by rw [heq]; ring
    rw [hcoeff, zero_mul, zero_add]
    field_simp [hx_pos.ne']
    ring
  · have hden : 0 < hb ^ 2 - 4 * ha ^ 2 := by nlinarith
    have hha_lt_ma : ha < ma := by linarith
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (by nlinarith)
    refine ⟨(hb ^ 2 * x + hb * ha * y) / (hb ^ 2 - 4 * ha ^ 2), by positivity, ?_⟩
    have h_eq :
        (4 * ha ^ 2 - hb ^ 2) * ((hb ^ 2 * x + hb * ha * y) / (hb ^ 2 - 4 * ha ^ 2)) ^ 2 +
          2 * hb ^ 2 * x * ((hb ^ 2 * x + hb * ha * y) / (hb ^ 2 - 4 * ha ^ 2)) -
          hb ^ 2 * ma ^ 2 =
        ((4 * ha ^ 2 - hb ^ 2) * (hb ^ 2 * x + hb * ha * y) ^ 2 +
          2 * hb ^ 2 * x * (hb ^ 2 * x + hb * ha * y) * (hb ^ 2 - 4 * ha ^ 2) -
          hb ^ 2 * ma ^ 2 * (hb ^ 2 - 4 * ha ^ 2) ^ 2) / (hb ^ 2 - 4 * ha ^ 2) ^ 2 := by
      field_simp [hden.ne']
    rw [h_eq, div_eq_zero_iff]
    left
    calc
      (4 * ha ^ 2 - hb ^ 2) * (hb ^ 2 * x + hb * ha * y) ^ 2 +
          2 * hb ^ 2 * x * (hb ^ 2 * x + hb * ha * y) * (hb ^ 2 - 4 * ha ^ 2) -
          hb ^ 2 * ma ^ 2 * (hb ^ 2 - 4 * ha ^ 2) ^ 2
          = (hb ^ 2 - 4 * ha ^ 2) *
              (hb ^ 4 * x ^ 2 - hb ^ 2 * ha ^ 2 * y ^ 2 -
                hb ^ 2 * ma ^ 2 * (hb ^ 2 - 4 * ha ^ 2)) := by ring
      _ = (hb ^ 2 - 4 * ha ^ 2) *
            (hb ^ 4 * (ma ^ 2 - ha ^ 2) - hb ^ 2 * ha ^ 2 * (4 * ma ^ 2 - hb ^ 2) -
              hb ^ 2 * ma ^ 2 * (hb ^ 2 - 4 * ha ^ 2)) := by rw [hx_sq, hy_sq]
      _ = 0 := by ring

private lemma sufficient_conditions {ha hb ma : ℝ}
    (hha : 0 < ha) (hhb : 0 < hb) (hma : 0 < ma)
    (hcond : existsCondition ha hb ma) :
    ∃ A B C : Plane, validTriangle ha hb ma A B C := by
  rcases hcond with ⟨h1, h2, h3⟩
  obtain ⟨c, hc_pos, hc_eq⟩ := exists_c ha hb ma hha hhb hma h1 h2 h3
  set x := Real.sqrt (ma ^ 2 - ha ^ 2)
  have hx_sq : x ^ 2 = ma ^ 2 - ha ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨!₂[x, ha], !₂[-c, 0], !₂[c, 0], ?_, ?_, ?_, ?_⟩
  · unfold noncollinear cross
    simp
    intro h
    have hpos : 0 < 2 * c * ha := by positivity
    linarith
  · unfold distToLine
    have hcross : cross (!₂[c, 0] - !₂[-c, 0]) (!₂[x, ha] - !₂[-c, 0]) = 2 * c * ha := by
      unfold cross
      dsimp
      ring
    have hnorm : ‖(!₂[c, 0] : Plane) - !₂[-c, 0]‖ = 2 * c := by
      have hsq : ‖(!₂[c, 0] : Plane) - !₂[-c, 0]‖ ^ 2 = (2 * c) ^ 2 := by
        rw [norm_sq_plane]
        simp
        ring
      nlinarith [norm_nonneg ((!₂[c, 0] : Plane) - !₂[-c, 0])]
    rw [hcross, hnorm, abs_of_pos (by positivity)]
    field_simp [hc_pos.ne']
  · unfold distToLine
    have hcross : cross (!₂[c, 0] - !₂[x, ha]) (!₂[-c, 0] - !₂[x, ha]) = -(2 * c * ha) := by
      unfold cross
      simp
      ring
    have hnorm_sq : ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖ ^ 2 = (c - x) ^ 2 + ha ^ 2 := by
      rw [norm_sq_plane]
      simp
    have hprod_sq : (2 * c * ha) ^ 2 = (hb * ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖) ^ 2 := by
      rw [mul_pow hb _, hnorm_sq]
      have hx_ma : x ^ 2 + ha ^ 2 = ma ^ 2 := by linarith
      calc
        (2 * c * ha) ^ 2
            = 4 * ha ^ 2 * c ^ 2 := by ring
        _ = hb ^ 2 * (c ^ 2 - 2 * x * c + ma ^ 2) := by linarith [hc_eq]
        _ = hb ^ 2 * (c ^ 2 - 2 * x * c + (x ^ 2 + ha ^ 2)) := by rw [hx_ma]
        _ = hb ^ 2 * ((c - x) ^ 2 + ha ^ 2) := by ring
    have hnorm_pos : 0 < ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖ := by
      rw [norm_pos_iff]
      intro hzero
      have hzero_sq : ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖ ^ 2 = 0 := by rw [hzero]; simp
      rw [hnorm_sq] at hzero_sq
      nlinarith [sq_nonneg (c - x)]
    have hprod : 2 * c * ha = hb * ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖ := by
      have hsum_pos : 0 < 2 * c * ha + hb * ‖(!₂[c, 0] : Plane) - !₂[x, ha]‖ := by positivity
      nlinarith
    rw [hcross, abs_neg, abs_of_pos (by positivity), hprod]
    field_simp [hnorm_pos.ne']
  · rw [dist_eq_norm]
    have hmid : midpoint !₂[-c, 0] !₂[c, 0] = !₂[0, 0] := by
      unfold midpoint
      ext i
      fin_cases i <;> simp
    rw [hmid]
    have hsq : ‖(!₂[x, ha] : Plane) - !₂[0, 0]‖ ^ 2 = ma ^ 2 := by
      rw [norm_sq_plane]
      simp
      linarith
    nlinarith [norm_nonneg ((!₂[x, ha] : Plane) - !₂[0, 0])]

/-- Complete proof of IMO 1960 Problem 4. -/
public theorem imo_1960_p4 : statement := by
  intro ha hb ma hha hhb hma
  exact ⟨necessary_conditions hha hhb hma, sufficient_conditions hha hhb hma⟩

end Imo1960P4
