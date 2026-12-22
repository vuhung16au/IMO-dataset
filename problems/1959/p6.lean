/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1959/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1959P6` -> `Imo1959P6`; `public theorem main`
-> `public theorem imo_1959_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

namespace Imo1959P6

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The midpoint of `X` and `Y`. -/
@[expose] public noncomputable def midpoint (X Y : Plane) : Plane :=
  (1 / 2 : ℝ) • (X + Y)

/-- The distance from `P` to the line through `X` and `Y`:
`|(Y - X) × (P - X)| / ‖Y - X‖`. -/
@[expose] public noncomputable def distToLine (P X Y : Plane) : ℝ :=
  |cross (Y - X) (P - X)| / ‖Y - X‖

/-- `I` lies strictly inside the convex quadrilateral `A, B, C, D` (given in
cyclic order). The test compares the sign of the cross product for each edge
with the sign of the edge against the opposite vertex. -/
@[expose] public def insideConvexQuad (A B C D I : Plane) : Prop :=
  cross (B - A) (I - A) * cross (B - A) (C - A) > 0 ∧
    cross (C - B) (I - B) * cross (C - B) (D - B) > 0 ∧
      cross (D - C) (I - C) * cross (D - C) (A - C) > 0 ∧
        cross (A - D) (I - D) * cross (A - D) (B - D) > 0

/-- A circle can be inscribed in the convex quadrilateral `ABCD`: there is a
centre `I` strictly inside and a radius `r > 0` such that `I` is at distance
`r` from each of the four side lines. -/
@[expose] public noncomputable def hasIncircle (A B C D : Plane) : Prop :=
  ∃ I : Plane, ∃ r : ℝ,
    0 < r ∧ insideConvexQuad A B C D I ∧
      distToLine I A B = r ∧ distToLine I B C = r ∧
        distToLine I C D = r ∧ distToLine I D A = r

/-- `ABCD` is a convex isosceles trapezoid with bases `AB` and `CD` parallel
to the direction `u` (the direction of `p`), with `A, B` on one line parallel
to `u` and `C, D` on another.

`B - A = β u` and `D - C = -γ u` with `β γ > 0` encode that the two bases are
parallel, lie on distinct parallel lines (`cross u (C - A) ≠ 0`), and are
traversed in opposite directions. The isosceles condition is that the
perpendicular bisectors of the two bases coincide:
`dot (midpoint A B - midpoint C D) u = 0`. The signs of `β` and `γ` may both
be negative, which corresponds to choosing the opposite orientation of `u`. -/
@[expose] public def isIsoscelesTrapezoid (A B C D u : Plane) : Prop :=
  u ≠ 0 ∧
    cross u (C - A) ≠ 0 ∧
      ∃ β γ : ℝ,
        0 < β * γ ∧
          B = A + β • u ∧
            D = C - γ • u ∧
              dot (midpoint A B - midpoint C D) u = 0

/-- Complete statement of IMO 1959 Problem 6, after the reduction to the plane
`γ`.

The official problem asks to construct a tangential isosceles trapezoid
`ABCD` with `AB ∥ CD`, `B ∈ P`, `D ∈ Q`, where `P, Q` are planes meeting in
the line `p`, and `A ∈ P`, `C ∈ Q` are given off `p`.

In the plane `γ` determined by the two lines through `A` and `C` parallel to
`p`, let `u ≠ 0` be the direction of `p`, let `r = A + ℝ u` and
`s = C + ℝ u` be those two lines, and let `A'` be the foot of the
perpendicular from `A` to `s`. The construction succeeds exactly when:

* `r ≠ s`, i.e. `cross u (C - A) ≠ 0`; and
* `A'C ≥ AA'`, which in vector terms is
  `|dot (C - A) u| ≥ |cross u (C - A)|` (equivalently, the angle between `AC`
  and `p` is at most `45°`).

When these hold there are two solutions if the inequality is strict and a
unique square if equality holds; when they fail there is no solution. The
straightedge-and-compass construction and the case analysis are in
`years/1959/solutions/p6.tex`. The official statement does not mention the
existence condition; this formalization records the mathematically complete
existence criterion (see `reports/audits/lean-1959.md` and
`reports/audits/1959.md`).

`isIsoscelesTrapezoid` gives the trapezoid with `AB ∥ CD` and equal legs;
`hasIncircle` encodes "a circle can be inscribed". The reduction from the
three-dimensional configuration to the plane `γ` is proved in the LaTeX
solution, not formalized here. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A C u : Plane, u ≠ 0 →
    ((∃ B D : Plane,
        isIsoscelesTrapezoid A B C D u ∧ hasIncircle A B C D) ↔
      cross u (C - A) ≠ 0 ∧ |dot (C - A) u| ≥ |cross u (C - A)|)

private def perp (u : Plane) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -u 1 else u 0)

private lemma perp_zero (u : Plane) : perp u 0 = -u 1 := rfl
private lemma perp_one (u : Plane) : perp u 1 = u 0 := rfl

private lemma dot_self_eq_norm_sq (v : Plane) : dot v v = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dot, Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma dot_self_pos {v : Plane} (hv : v ≠ 0) : 0 < dot v v := by
  rw [dot_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

private lemma plane_decomp (u v : Plane) (hu : u ≠ 0) :
    v = (dot v u / dot u u) • u + (cross u v / dot u u) • perp u := by
  have hdu : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
    have := (dot_self_pos hu).ne'
    simpa [dot, sq] using this
  ext i
  fin_cases i
  · simp [dot, cross, perp_zero]
    field_simp
    ring
  · simp [dot, cross, perp_one]
    field_simp
    ring

private lemma cross_combo (u : Plane) (p1 q1 p2 q2 : ℝ) :
    cross (p1 • u + q1 • perp u) (p2 • u + q2 • perp u) = (p1 * q2 - q1 * p2) * dot u u := by
  simp [cross, dot, perp_zero, perp_one]
  ring

private lemma dot_combo (u : Plane) (p1 q1 p2 q2 : ℝ) :
    dot (p1 • u + q1 • perp u) (p2 • u + q2 • perp u) = (p1 * p2 + q1 * q2) * dot u u := by
  simp [dot, perp_zero, perp_one]
  ring

private lemma norm_combo (u : Plane) (p q : ℝ) :
    ‖p • u + q • perp u‖ = Real.sqrt (p ^ 2 + q ^ 2) * ‖u‖ := by
  have h1 : ‖p • u + q • perp u‖ ^ 2 = (p ^ 2 + q ^ 2) * ‖u‖ ^ 2 := by
    rw [← dot_self_eq_norm_sq, dot_combo, dot_self_eq_norm_sq]
    ring
  have h2 : 0 ≤ Real.sqrt (p ^ 2 + q ^ 2) * ‖u‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), h1, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

private lemma distToLine_combo {P X Y u : Plane} (hu : u ≠ 0)
    {dx dy px py : ℝ} (hYX : Y - X = dx • u + dy • perp u)
    (hPX : P - X = px • u + py • perp u) :
    distToLine P X Y = (|dx * py - dy * px| / Real.sqrt (dx ^ 2 + dy ^ 2)) * ‖u‖ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [distToLine, hYX, hPX, cross_combo, norm_combo, dot_self_eq_norm_sq]
  rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
  field_simp

private lemma dot_combo_u (u : Plane) (p1 q1 : ℝ) :
    dot (p1 • u + q1 • perp u) u = p1 * dot u u := by
  simp [dot, perp_zero, perp_one]
  ring

private lemma sqrt_sq_add_zero_sq (x : ℝ) : Real.sqrt (x ^ 2 + 0 ^ 2) = |x| := by
  simp [Real.sqrt_sq_eq_abs]

private lemma mp_dir (A C u : Plane) (hu : u ≠ 0) :
    (∃ B D : Plane, isIsoscelesTrapezoid A B C D u ∧ hasIncircle A B C D) →
      cross u (C - A) ≠ 0 ∧ |dot (C - A) u| ≥ |cross u (C - A)| := by
  rintro ⟨B, D, ⟨_, hcross, β, γ, hβγ, hB, hD, hmid⟩,
    ⟨I, r, hr_pos, hinside, hdAB, hdBC, hdCD, hdDA⟩⟩
  refine ⟨hcross, ?_⟩
  have hdu_pos : 0 < dot u u := dot_self_pos hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set a : ℝ := dot (C - A) u / dot u u
  set h : ℝ := cross u (C - A) / dot u u
  have hh : h ≠ 0 := div_ne_zero hcross hdu_pos.ne'
  have hCA : C - A = a • u + h • perp u := plane_decomp u (C - A) hu
  have hγ : γ = 2 * a - β := by
    have hmid_vec : midpoint A B - midpoint C D = (-a + (β + γ) / 2) • u + (-h) • perp u := by
      have h1 : midpoint A B - midpoint C D = -(C - A) + ((β + γ) / 2) • u := by
        simp only [midpoint, hB, hD]
        module
      rw [h1, hCA]
      module
    rw [hmid_vec, dot_combo_u] at hmid
    have h0 : -a + (β + γ) / 2 = 0 := by
      rcases mul_eq_zero.mp hmid with h' | h'
      · linarith
      · linarith [hdu_pos]
    linarith
  have hβ_ne : β ≠ 0 := fun h0 => by simp [h0] at hβγ
  have hγ_ne : γ ≠ 0 := fun h0 => by simp [h0] at hβγ
  set p : ℝ := dot (I - A) u / dot u u
  set q : ℝ := cross u (I - A) / dot u u
  have hIA : I - A = p • u + q • perp u := plane_decomp u (I - A) hu
  have hBA : B - A = β • u + (0 : ℝ) • perp u := by rw [hB]; module
  have hDC : D - C = (-γ) • u + (0 : ℝ) • perp u := by rw [hD]; module
  have hIC : I - C = (p - a) • u + (q - h) • perp u := by
    have : I - C = (I - A) - (C - A) := by abel
    rw [this, hIA, hCA]; module
  have hAC : A - C = (-a) • u + (-h) • perp u := by
    have : A - C = -(C - A) := by abel
    rw [this, hCA]; module
  have hCB : C - B = (a - β) • u + h • perp u := by
    have : C - B = (C - A) - (B - A) := by abel
    rw [this, hCA, hBA]; module
  have hIB : I - B = (p - β) • u + q • perp u := by
    have : I - B = (I - A) - (B - A) := by abel
    rw [this, hIA, hBA]; module
  have hDB : D - B = (-a) • u + h • perp u := by
    have : D - B = (C - A) - γ • u - (B - A) := by rw [hD]; abel
    rw [this, hCA, hBA, hγ]; module
  have hAD : A - D = (a - β) • u + (-h) • perp u := by
    have : A - D = -(C - A) + γ • u := by rw [hD]; abel
    rw [this, hCA, hγ]; module
  have hID : I - D = (p + a - β) • u + (q - h) • perp u := by
    have : I - D = (I - A) - (C - A) + γ • u := by rw [hD]; abel
    rw [this, hIA, hCA, hγ]; module
  have hBD : B - D = a • u + (-h) • perp u := by
    have : B - D = -(D - B) := by abel
    rw [this, hDB]; module
  have hq : q = h / 2 := by
    rw [distToLine_combo hu hBA hIA] at hdAB
    rw [distToLine_combo hu hDC hIC] at hdCD
    have h1 : |β * q| / Real.sqrt (β ^ 2 + 0 ^ 2) = |q| := by
      rw [sqrt_sq_add_zero_sq, abs_mul]
      have : |β| ≠ 0 := abs_ne_zero.mpr hβ_ne
      field_simp
    have h2 : |(-γ) * (q - h)| / Real.sqrt ((-γ) ^ 2 + 0 ^ 2) = |q - h| := by
      rw [sqrt_sq_add_zero_sq, abs_mul, abs_neg]
      have : |γ| ≠ 0 := abs_ne_zero.mpr hγ_ne
      field_simp
    simp only [zero_mul, sub_zero] at hdAB hdCD
    rw [h1] at hdAB
    rw [h2] at hdCD
    have hq_abs : |q| = |q - h| := by
      have : |q| * ‖u‖ = |q - h| * ‖u‖ := hdAB.trans hdCD.symm
      exact mul_right_cancel₀ hu_pos.ne' this
    have hq_sq : q ^ 2 = (q - h) ^ 2 := by
      rw [← sq_abs q, ← sq_abs (q - h), hq_abs]
    have hqh : h * (2 * q - h) = 0 := by linarith
    rcases mul_eq_zero.mp hqh with h0 | h0
    · exact absurd h0 hh
    · linarith
  have hr_eq : r = |h / 2| * ‖u‖ := by
    rw [distToLine_combo hu hBA hIA, hq] at hdAB
    have h1 : |β * (h / 2)| / Real.sqrt (β ^ 2 + 0 ^ 2) = |h / 2| := by
      rw [sqrt_sq_add_zero_sq, abs_mul]
      have : |β| ≠ 0 := abs_ne_zero.mpr hβ_ne
      field_simp
    simp only [zero_mul, sub_zero] at hdAB
    rw [h1] at hdAB
    exact hdAB.symm
  rcases hinside with ⟨_, h_BC_in, _, h_DA_in⟩
  have hBC_sign : 0 < γ * ((a + β) / 2 - p) := by
    rw [hCB, hIB, hDB, hq, cross_combo, cross_combo] at h_BC_in
    have h_eq : ((a - β) * (h / 2) - h * (p - β)) * dot u u *
        (((a - β) * h - h * (-a)) * dot u u) =
        (h ^ 2 * (dot u u) ^ 2) * (γ * ((a + β) / 2 - p)) := by
      rw [hγ]; ring
    rw [h_eq] at h_BC_in
    exact pos_of_mul_pos_right h_BC_in (by positivity)
  have hDA_sign : 0 < β * (p + (a - β) / 2) := by
    rw [hAD, hID, hBD, hq, cross_combo, cross_combo] at h_DA_in
    have h_eq' : ((a - β) * (h / 2 - h) - -h * (p + a - β)) * dot u u *
        (((a - β) * -h - -h * a) * dot u u) =
        (h ^ 2 * (dot u u) ^ 2) * (β * (p + (a - β) / 2)) := by
      ring
    rw [h_eq'] at h_DA_in
    exact pos_of_mul_pos_right h_DA_in (by positivity)
  have hp : p = β / 2 := by
    rw [distToLine_combo hu hCB hIB, hq] at hdBC
    rw [distToLine_combo hu hAD hID, hq] at hdDA
    have h_abs_eq : |((a + β) / 2 - p)| = |p + (a - β) / 2| := by
      have h1 : (a - β) * (h / 2) - h * (p - β) = h * ((a + β) / 2 - p) := by ring
      have h2 : (a - β) * (h / 2 - h) - -h * (p + a - β) = h * (p + (a - β) / 2) := by ring
      have h3 : (a - β) ^ 2 + (-h) ^ 2 = (a - β) ^ 2 + h ^ 2 := by ring
      rw [h1] at hdBC
      rw [h2, h3] at hdDA
      have h_eq : |h * ((a + β) / 2 - p)| / Real.sqrt ((a - β) ^ 2 + h ^ 2) * ‖u‖ =
          |h * (p + (a - β) / 2)| / Real.sqrt ((a - β) ^ 2 + h ^ 2) * ‖u‖ :=
        hdBC.trans hdDA.symm
      have hs_pos : 0 < Real.sqrt ((a - β) ^ 2 + h ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      rw [abs_mul, abs_mul] at h_eq
      have : |h| * |((a + β) / 2 - p)| = |h| * |(p + (a - β) / 2)| := by
        have h_eq1 := mul_right_cancel₀ hu_pos.ne' h_eq
        exact div_left_inj₀ hs_pos.ne' |>.mp h_eq1
      exact mul_left_cancel₀ (abs_ne_zero.mpr hh) this
    have h_prod_pos : 0 < ((a + β) / 2 - p) * (p + (a - β) / 2) := by
      have h1 : 0 < (γ * ((a + β) / 2 - p)) * (β * (p + (a - β) / 2)) :=
        mul_pos hBC_sign hDA_sign
      have h2 : (γ * ((a + β) / 2 - p)) * (β * (p + (a - β) / 2)) =
          (β * γ) * (((a + β) / 2 - p) * (p + (a - β) / 2)) := by ring
      rw [h2] at h1
      exact pos_of_mul_pos_right h1 hβγ.le
    have h_sq : ((a + β) / 2 - p) ^ 2 = (p + (a - β) / 2) ^ 2 := by
      rw [← sq_abs ((a + β) / 2 - p), ← sq_abs (p + (a - β) / 2), h_abs_eq]
    have h_diff : ((a + β) / 2 - p - (p + (a - β) / 2)) *
        ((a + β) / 2 - p + (p + (a - β) / 2)) = 0 := by linarith
    rcases mul_eq_zero.mp h_diff with h0 | h0
    · linarith
    · have : ((a + β) / 2 - p) * (p + (a - β) / 2) = - (p + (a - β) / 2) ^ 2 := by
        have h_neg : (a + β) / 2 - p = -(p + (a - β) / 2) := by linarith
        rw [h_neg]; ring
      linarith [sq_nonneg (p + (a - β) / 2)]
  rw [distToLine_combo hu hCB hIB, hq, hp, hr_eq] at hdBC
  have h1 : (a - β) * (h / 2) - h * (β / 2 - β) = h * (a / 2) := by ring
  rw [h1, abs_mul] at hdBC
  have h_eq1 := mul_right_cancel₀ hu_pos.ne' hdBC
  have h_abs_a : |a| = Real.sqrt ((a - β) ^ 2 + h ^ 2) := by
    have hs_pos : 0 < Real.sqrt ((a - β) ^ 2 + h ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have h_half : |h / 2| = |h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h_a2 : |a / 2| = |a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h_half, h_a2] at h_eq1
    have h_abs_h : |h| ≠ 0 := abs_ne_zero.mpr hh
    field_simp at h_eq1
    linarith
  have ha_sq : a ^ 2 = (a - β) ^ 2 + h ^ 2 := by
    rw [← sq_abs a, h_abs_a, Real.sq_sqrt (by positivity)]
  have h_ah : h ^ 2 ≤ a ^ 2 := by linarith [sq_nonneg (a - β)]
  have h_dc : cross u (C - A) ^ 2 ≤ dot (C - A) u ^ 2 := by
    have h_eq : dot (C - A) u ^ 2 - cross u (C - A) ^ 2 = (dot u u) ^ 2 * (a ^ 2 - h ^ 2) := by
      simp only [a, h]
      have : dot u u ≠ 0 := hdu_pos.ne'
      field_simp
    have : 0 ≤ (dot u u) ^ 2 * (a ^ 2 - h ^ 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  exact sq_le_sq.mp h_dc

private lemma mpr_dir (A C u : Plane) (hu : u ≠ 0) :
    cross u (C - A) ≠ 0 ∧ |dot (C - A) u| ≥ |cross u (C - A)| →
      ∃ B D : Plane, isIsoscelesTrapezoid A B C D u ∧ hasIncircle A B C D := by
  rintro ⟨hcross, hineq⟩
  have hdu_pos : 0 < dot u u := dot_self_pos hu
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set a : ℝ := dot (C - A) u / dot u u
  set h : ℝ := cross u (C - A) / dot u u
  have hh : h ≠ 0 := div_ne_zero hcross hdu_pos.ne'
  have hCA : C - A = a • u + h • perp u := plane_decomp u (C - A) hu
  have h_ah : h ^ 2 ≤ a ^ 2 := by
    have h_dc : cross u (C - A) ^ 2 ≤ dot (C - A) u ^ 2 := sq_le_sq.mpr hineq
    have h_eq : a ^ 2 - h ^ 2 = (dot (C - A) u ^ 2 - cross u (C - A) ^ 2) / (dot u u) ^ 2 := by
      simp only [a, h]
      have : dot u u ≠ 0 := hdu_pos.ne'
      field_simp
    have : 0 ≤ (dot (C - A) u ^ 2 - cross u (C - A) ^ 2) / (dot u u) ^ 2 :=
      div_nonneg (by linarith) (by positivity)
    linarith
  set t : ℝ := Real.sqrt (a ^ 2 - h ^ 2)
  have ht_sq : t ^ 2 = a ^ 2 - h ^ 2 := Real.sq_sqrt (by linarith)
  set β : ℝ := a + t
  set γ : ℝ := a - t
  have hβγ : 0 < β * γ := by
    have : β * γ = h ^ 2 := by simp only [β, γ]; linarith
    rw [this]
    exact sq_pos_iff.mpr hh
  have hβ_ne : β ≠ 0 := fun h0 => by simp [h0] at hβγ
  have hγ_ne : γ ≠ 0 := fun h0 => by simp [h0] at hβγ
  have ha_ne : a ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at h_ah
    linarith [sq_pos_iff.mpr hh]
  have hγa_pos : 0 < γ * a := by
    have ht_lt : t < |a| := by
      rw [← Real.sqrt_sq_eq_abs a]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [sq_pos_iff.mpr hh])
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have : γ < 0 := by
        have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
        simp only [γ]; linarith
      exact mul_pos_of_neg_of_neg this ha_neg
    · have : 0 < γ := by
        rw [abs_of_pos ha_pos] at ht_lt
        simp only [γ]; linarith
      exact mul_pos this ha_pos
  have hβa_pos : 0 < β * a := by
    have : (β * a) * (γ * a) = (β * γ) * a ^ 2 := by ring
    have h_pos : 0 < (β * γ) * a ^ 2 := mul_pos hβγ (sq_pos_iff.mpr ha_ne)
    rw [← this] at h_pos
    exact pos_of_mul_pos_left h_pos hγa_pos.le
  set B : Plane := A + β • u
  set D : Plane := C - γ • u
  refine ⟨B, D, ⟨hu, hcross, β, γ, hβγ, rfl, rfl, ?_⟩, ?_⟩
  · have hmid_vec : midpoint A B - midpoint C D = (0 : ℝ) • u + (-h) • perp u := by
      have h1 : midpoint A B - midpoint C D = -(C - A) + ((β + γ) / 2) • u := by
        simp only [midpoint, B, D]
        module
      have hβγ_sum : (β + γ) / 2 = a := by simp only [β, γ]; ring
      rw [h1, hCA, hβγ_sum]; module
    rw [hmid_vec, dot_combo_u]
    ring
  · set I : Plane := A + (β / 2) • u + (h / 2) • perp u
    set r : ℝ := |h / 2| * ‖u‖
    have hr_pos : 0 < r := mul_pos (abs_pos.mpr (div_ne_zero hh (by norm_num))) hu_pos
    have hIA : I - A = (β / 2) • u + (h / 2) • perp u := by simp only [I]; module
    have hBA : B - A = β • u + (0 : ℝ) • perp u := by simp only [B]; module
    have hDC : D - C = (-γ) • u + (0 : ℝ) • perp u := by simp only [D]; module
    have hIC : I - C = (β / 2 - a) • u + (-h / 2) • perp u := by
      have : I - C = (I - A) - (C - A) := by abel
      rw [this, hIA, hCA]; module
    have hAC : A - C = (-a) • u + (-h) • perp u := by
      have : A - C = -(C - A) := by abel
      rw [this, hCA]; module
    have hCB : C - B = (-t) • u + h • perp u := by
      have : C - B = (C - A) - (B - A) := by abel
      rw [this, hCA, hBA]; simp only [β]; module
    have hIB : I - B = (-β / 2) • u + (h / 2) • perp u := by
      have : I - B = (I - A) - (B - A) := by abel
      rw [this, hIA, hBA]; module
    have hDB : D - B = (-a) • u + h • perp u := by
      have : D - B = (C - A) - γ • u - (B - A) := by simp only [D, B]; abel
      rw [this, hCA, hBA]; simp only [β, γ]; module
    have hAD : A - D = (-t) • u + (-h) • perp u := by
      have : A - D = -(C - A) + γ • u := by simp only [D]; abel
      rw [this, hCA]; simp only [γ]; module
    have hID : I - D = (β / 2 - t) • u + (-h / 2) • perp u := by
      have : I - D = (I - A) - (C - A) + γ • u := by simp only [D]; abel
      rw [this, hIA, hCA]; simp only [γ]; module
    have hBD : B - D = a • u + (-h) • perp u := by
      have : B - D = -(D - B) := by abel
      rw [this, hDB]; module
    refine ⟨I, r, hr_pos, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hBA, hIA, hCA, cross_combo, cross_combo]
      have : (β * (h / 2) - 0 * (β / 2)) * dot u u * ((β * h - 0 * a) * dot u u) =
          (β ^ 2 * h ^ 2 * (dot u u) ^ 2) / 2 := by ring
      rw [this]; positivity
    · rw [hCB, hIB, hDB, cross_combo, cross_combo]
      have : ((-t) * (h / 2) - h * (-β / 2)) * dot u u * (((-t) * h - h * (-a)) * dot u u) =
          (h ^ 2 * (dot u u) ^ 2) * (γ * a) / 2 := by
        simp only [β, γ]; ring
      rw [this]; exact div_pos (mul_pos (by positivity) hγa_pos) (by norm_num)
    · rw [hDC, hIC, hAC, cross_combo, cross_combo]
      have : ((-γ) * (-h / 2) - 0 * (β / 2 - a)) * dot u u * (((-γ) * (-h) - 0 * (-a)) * dot u u) =
          (γ ^ 2 * h ^ 2 * (dot u u) ^ 2) / 2 := by ring
      rw [this]; positivity
    · rw [hAD, hID, hBD, cross_combo, cross_combo]
      have : ((-t) * (-h / 2) - (-h) * (β / 2 - t)) * dot u u * (((-t) * (-h) - (-h) * a) * dot u u) =
          (h ^ 2 * (dot u u) ^ 2) * (β * a) / 2 := by
        simp only [β]; ring
      rw [this]; exact div_pos (mul_pos (by positivity) hβa_pos) (by norm_num)
    · rw [distToLine_combo hu hBA hIA]
      have h1 : β * (h / 2) - 0 * (β / 2) = β * (h / 2) := by ring
      rw [h1, sqrt_sq_add_zero_sq, abs_mul]
      have : |β| ≠ 0 := abs_ne_zero.mpr hβ_ne
      field_simp
      rfl
    · rw [distToLine_combo hu hCB hIB]
      have h1 : (-t) * (h / 2) - h * (-β / 2) = h * (a / 2) := by simp only [β]; ring
      have h2 : (-t) ^ 2 + h ^ 2 = a ^ 2 := by linarith
      rw [h1, h2, Real.sqrt_sq_eq_abs, abs_mul]
      have : |a / 2| = |a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |h / 2| = |h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a| ≠ 0 := abs_ne_zero.mpr ha_ne
      simp only [r, *]
      field_simp
    · rw [distToLine_combo hu hDC hIC]
      have h1 : (-γ) * (-h / 2) - 0 * (β / 2 - a) = γ * (h / 2) := by ring
      rw [h1, sqrt_sq_add_zero_sq, abs_mul, abs_neg]
      have : |γ| ≠ 0 := abs_ne_zero.mpr hγ_ne
      field_simp
      rfl
    · rw [distToLine_combo hu hAD hID]
      have h1 : (-t) * (-h / 2) - (-h) * (β / 2 - t) = h * (a / 2) := by simp only [β]; ring
      have h2 : (-t) ^ 2 + (-h) ^ 2 = a ^ 2 := by linarith
      rw [h1, h2, Real.sqrt_sq_eq_abs, abs_mul]
      have : |a / 2| = |a| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |h / 2| = |h| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |a| ≠ 0 := abs_ne_zero.mpr ha_ne
      simp only [r, *]
      field_simp

public theorem imo_1959_p6 : statement :=
  fun A C u hu => ⟨mp_dir A C u hu, mpr_dir A C u hu⟩

end Imo1959P6
