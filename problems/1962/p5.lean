/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1962/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1962P5` -> `Imo1962P5`; `public theorem main`
-> `public theorem imo_1962_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Imo1962P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The distance from `P` to the line through `X` and `Y`, namely
`|(Y - X) × (P - X)| / ‖Y - X‖`. It is used only when `X ≠ Y`. -/
@[expose] public noncomputable def distToLine (P X Y : Plane) : ℝ :=
  |cross (Y - X) (P - X)| / ‖Y - X‖

/-- `I` is strictly inside the convex quadrilateral `ABCD` given in cyclic
order. The sign test uses the orientation of `△ABC`; it is applicable because
the statement requires `D` to lie on the arc `CA` not containing `B`, so
`A, B, C, D` are in convex position in this order. -/
@[expose] public def insideQuad (A B C D I : Plane) : Prop :=
  (0 < cross (B - A) (C - A) ∧
      0 < cross (B - A) (I - A) ∧
        0 < cross (C - B) (I - B) ∧
          0 < cross (D - C) (I - C) ∧
            0 < cross (A - D) (I - D)) ∨
    (cross (B - A) (C - A) < 0 ∧
      cross (B - A) (I - A) < 0 ∧
        cross (C - B) (I - B) < 0 ∧
          cross (D - C) (I - C) < 0 ∧
            cross (A - D) (I - D) < 0)

/-- The cyclic quadrilateral `ABCD` has an incircle: there is a point `I` and
a radius `r > 0` such that `I` lies inside `ABCD` and is at distance `r` from
each of the four side lines. -/
@[expose] public noncomputable def IsTangential (A B C D : Plane) : Prop :=
  ∃ I : Plane, ∃ r : ℝ,
    0 < r ∧ insideQuad A B C D I ∧
      distToLine I A B = r ∧ distToLine I B C = r ∧
        distToLine I C D = r ∧ distToLine I D A = r

/-- Complete statement of IMO 1962 Problem 5.

For every circle with centre `O` and radius `R > 0`, and every three distinct
points `A, B, C` on it, there is a unique fourth point `D` on the circle, on
the arc `CA` not containing `B` (equivalently, on the side of the chord `AC`
opposite to `B`), such that the cyclic quadrilateral `ABCD` has an incircle.
The statement asserts existence and uniqueness of this construction target;
the straightedge-and-compass construction is given in
`years/1962/solutions/p5.tex`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (O : Plane) (R : ℝ) (A B C : Plane),
    0 < R →
      dist O A = R → dist O B = R → dist O C = R →
        A ≠ B → B ≠ C → C ≠ A →
          ∃! D : Plane,
            dist O D = R ∧
              cross (C - A) (B - A) * cross (C - A) (D - A) < 0 ∧
                IsTangential A B C D

/-! ### Plane geometry helpers -/

private def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private def rot90 (u : Plane) : Plane :=
  !₂[-u 1, u 0]

private lemma norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_eq (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp

private lemma lagrange_id (u v : Plane) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 = dot u v ^ 2 + cross u v ^ 2 := by
  rw [norm_sq_eq u, norm_sq_eq v]
  simp only [dot, cross]
  ring

private lemma cramer_2d (u v w : Plane) :
    cross u v • w = cross w v • u + cross u w • v := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp [dot]; ring

private lemma dot_self (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [norm_sq_eq]; simp [dot]; ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring

private lemma cross_antisymm (u v : Plane) : cross u v = - cross v u := by
  simp [cross]; ring

private lemma cross_area_quad (A B C D I : Plane) :
    cross (B - A) (I - A) + cross (C - B) (I - B) +
      cross (D - C) (I - C) + cross (A - D) (I - D) =
    cross (B - A) (C - A) + cross (C - A) (D - A) := by
  simp only [cross]
  simp only [PiLp.sub_apply]
  ring

/-! ### Unit circle parameterization -/

private noncomputable def pt (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

private lemma pt_apply_zero (θ : ℝ) : (pt θ) 0 = Real.cos θ := by simp [pt]
private lemma pt_apply_one (θ : ℝ) : (pt θ) 1 = Real.sin θ := by simp [pt]

private lemma dist_zero_pt (θ : ℝ) : dist 0 (pt θ) = 1 := by
  rw [dist_zero_left]
  have h : ‖pt θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [pt_apply_zero, pt_apply_one]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (pt θ)]

private lemma sin_neg_of_pi_lt {x : ℝ} (h1 : Real.pi < x) (h2 : x < 2 * Real.pi) :
    Real.sin x < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - x) (by linarith) (by linarith)
  rw [Real.sin_two_pi_sub] at h
  linarith

private lemma pt_eq_pt_iff {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 2 * Real.pi)
    (hβ0 : 0 ≤ β) (hβ1 : β < 2 * Real.pi) :
    pt α = pt β ↔ α = β := by
  constructor
  · intro h
    have hc : Real.cos α = Real.cos β := by
      simpa [pt] using congr_arg (fun p : Plane => p 0) h
    have hs : Real.sin α = Real.sin β := by
      simpa [pt] using congr_arg (fun p : Plane => p 1) h
    rcases le_or_gt α Real.pi with hαp | hαp <;> rcases le_or_gt β Real.pi with hβp | hβp
    · rw [← Real.arccos_cos hα0 hαp, ← Real.arccos_cos hβ0 hβp, hc]
    · have hs1 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαp
      have hs2 : Real.sin β < 0 := sin_neg_of_pi_lt hβp hβ1
      linarith
    · have hs1 : Real.sin α < 0 := sin_neg_of_pi_lt hαp hα1
      have hs2 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 hβp
      linarith
    · have hα' : 0 ≤ 2 * Real.pi - α := by linarith
      have hα'' : 2 * Real.pi - α ≤ Real.pi := by linarith
      have hβ' : 0 ≤ 2 * Real.pi - β := by linarith
      have hβ'' : 2 * Real.pi - β ≤ Real.pi := by linarith
      have hc' : Real.cos (2 * Real.pi - α) = Real.cos (2 * Real.pi - β) := by
        simpa [Real.cos_two_pi_sub] using hc
      have heq : 2 * Real.pi - α = 2 * Real.pi - β := by
        rw [← Real.arccos_cos hα' hα'', ← Real.arccos_cos hβ' hβ'', hc']
      linarith
  · rintro rfl; rfl

private lemma unit_vec_eq_pt (P : Plane) (hP : dist 0 P = 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ P = pt θ := by
  have hsq : P 0 ^ 2 + P 1 ^ 2 = 1 := by
    have h1 : ‖P‖ ^ 2 = 1 := by
      rw [← dist_zero_left P, hP]; norm_num
    rw [norm_sq_eq] at h1
    exact h1
  have h0_le : -1 ≤ P 0 ∧ P 0 ≤ 1 := by
    have h1 : P 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (P 1)]
    exact ⟨by nlinarith, by nlinarith⟩
  rcases le_or_gt 0 (P 1) with hP1 | hP1
  · refine ⟨Real.arccos (P 0), Real.arccos_nonneg _, ?_, ?_⟩
    · linarith [Real.arccos_le_pi (P 0), Real.pi_pos]
    · ext i
      fin_cases i
      · simp [pt, Real.cos_arccos h0_le.1 h0_le.2]
      · change P 1 = (pt (Real.arccos (P 0))) 1
        rw [pt_apply_one, Real.sin_arccos]
        have : P 1 ^ 2 = 1 - P 0 ^ 2 := by linarith
        rw [← this, Real.sqrt_sq hP1]
  · have hlt1 : P 0 < 1 := by nlinarith
    have hgt1 : -1 < P 0 := by nlinarith
    have ha_pos : 0 < Real.arccos (P 0) :=
      Real.arccos_pos.mpr hlt1
    have ha_lt : Real.arccos (P 0) < Real.pi :=
      Real.arccos_lt_pi.mpr hgt1
    refine ⟨2 * Real.pi - Real.arccos (P 0), by linarith, by linarith, ?_⟩
    ext i
    fin_cases i
    · simp [pt, Real.cos_two_pi_sub, Real.cos_arccos h0_le.1 h0_le.2]
    · change P 1 = (pt (2 * Real.pi - Real.arccos (P 0))) 1
      rw [pt_apply_one, Real.sin_two_pi_sub, Real.sin_arccos]
      have : P 1 ^ 2 = 1 - P 0 ^ 2 := by linarith
      rw [← this, Real.sqrt_sq_eq_abs, abs_of_neg hP1]
      ring

private lemma cross_pt (α β γ : ℝ) :
    cross (pt β - pt α) (pt γ - pt α) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  simp only [cross, PiLp.sub_apply, pt_apply_zero, pt_apply_one]
  set x := (β - α) / 2
  set y := (γ - β) / 2
  have h1 : Real.cos β * Real.sin γ - Real.sin β * Real.cos γ = Real.sin (2 * y) := by
    have : 2 * y = γ - β := by simp only [y]; ring
    rw [this, Real.sin_sub]; ring
  have h2 : Real.cos α * Real.sin γ - Real.sin α * Real.cos γ = Real.sin (2 * (x + y)) := by
    have : 2 * (x + y) = γ - α := by simp only [x, y]; ring
    rw [this, Real.sin_sub]; ring
  have h3 : Real.cos α * Real.sin β - Real.sin α * Real.cos β = Real.sin (2 * x) := by
    have : 2 * x = β - α := by simp only [x]; ring
    rw [this, Real.sin_sub]; ring
  have hxy : (γ - α) / 2 = x + y := by simp only [x, y]; ring
  rw [hxy]
  have lhs_eq :
      (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      Real.sin (2 * y) - Real.sin (2 * (x + y)) + Real.sin (2 * x) := by
    linear_combination h1 - h2 + h3
  rw [lhs_eq]
  simp only [Real.sin_two_mul, Real.sin_add, Real.cos_add]
  have hx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.cos_sq_add_sin_sq x]
  have hy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.cos_sq_add_sin_sq y]
  rw [← sub_eq_zero]
  ring_nf
  rw [hx, hy]
  ring

private lemma dist_pt (α β : ℝ) (h : α ≤ β) (h' : β - α ≤ 2 * Real.pi) :
    dist (pt α) (pt β) = 2 * Real.sin ((β - α) / 2) := by
  have hsq : dist (pt α) (pt β) ^ 2 = (2 * Real.sin ((β - α) / 2)) ^ 2 := by
    rw [dist_sq_eq]
    simp only [pt_apply_zero, pt_apply_one]
    set x := (β - α) / 2
    have hcos : Real.cos β * Real.cos α + Real.sin β * Real.sin α = Real.cos (2 * x) := by
      have : 2 * x = β - α := by simp only [x]; ring
      rw [this, Real.cos_sub]
    have hβ : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
    have hα : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have h2x : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
      linarith [Real.cos_two_mul' x, Real.cos_sq_add_sin_sq x]
    linarith
  have hsin : 0 ≤ Real.sin ((β - α) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  nlinarith [dist_nonneg (x := pt α) (y := pt β)]

/-! ### Pitot's theorem (necessity and sufficiency) -/

private lemma dot_pos_of_cross {u v w : Plane} {r : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hr : 0 < r)
    (huv : 0 < cross u v) (huw : cross u w = r) (hwv : cross w v = r) :
    0 < dot u w ∧ 0 < dot v w := by
  have hcr := cramer_2d u v w
  rw [huw, hwv] at hcr
  have h1 : dot u v ^ 2 + cross u v ^ 2 = 1 := by
    have := lagrange_id u v
    rw [hu, hv] at this
    linarith
  have hdot_lt : |dot u v| < 1 := by
    have hsq : dot u v ^ 2 < 1 := by nlinarith [sq_pos_of_pos huv]
    rw [abs_lt]
    constructor <;> nlinarith
  have h1p : 0 < 1 + dot u v := by linarith [abs_lt.mp hdot_lt]
  have hdu : cross u v * dot u w = r * (1 + dot u v) := by
    have := congr_arg (dot u) hcr
    simp only [dot_smul_right, dot_add_right, dot_self, hu, one_pow] at this
    linarith
  have hdv : cross u v * dot v w = r * (1 + dot u v) := by
    have := congr_arg (dot v) hcr
    simp only [dot_smul_right, dot_add_right, dot_self, hv, one_pow, dot_comm v u] at this
    linarith
  constructor
  · nlinarith [mul_pos hr h1p]
  · nlinarith [mul_pos hr h1p]

private lemma edge_len_of_tangential {X Y I : Plane} {r : ℝ}
    (hXY : X ≠ Y) (hdist : distToLine I X Y = r)
    (hX : 0 < dot (Y - X) (I - X)) (hY : 0 < dot (X - Y) (I - Y)) :
    dist X Y = √(‖I - X‖ ^ 2 - r ^ 2) + √(‖I - Y‖ ^ 2 - r ^ 2) := by
  have hne : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY.symm)
  have hpos : 0 < ‖Y - X‖ := lt_of_le_of_ne (norm_nonneg _) hne.symm
  have hcr : cross (Y - X) (I - X) ^ 2 = r ^ 2 * ‖Y - X‖ ^ 2 := by
    have h1 : |cross (Y - X) (I - X)| = r * ‖Y - X‖ := by
      unfold distToLine at hdist
      exact (div_eq_iff hne).mp hdist
    calc cross (Y - X) (I - X) ^ 2 = |cross (Y - X) (I - X)| ^ 2 := (sq_abs _).symm
      _ = (r * ‖Y - X‖) ^ 2 := by rw [h1]
      _ = r ^ 2 * ‖Y - X‖ ^ 2 := by ring
  have hcr' : cross (X - Y) (I - Y) ^ 2 = r ^ 2 * ‖Y - X‖ ^ 2 := by
    have heq : cross (X - Y) (I - Y) = - cross (Y - X) (I - X) := by
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq, neg_sq, hcr]
  have hlagX := lagrange_id (Y - X) (I - X)
  have hlagY := lagrange_id (X - Y) (I - Y)
  have hnorm_symm : ‖X - Y‖ = ‖Y - X‖ := norm_sub_rev X Y
  have hsqX : dot (Y - X) (I - X) ^ 2 = (‖I - X‖ ^ 2 - r ^ 2) * ‖Y - X‖ ^ 2 := by
    linarith
  have hsqY : dot (X - Y) (I - Y) ^ 2 = (‖I - Y‖ ^ 2 - r ^ 2) * ‖Y - X‖ ^ 2 := by
    rw [hnorm_symm] at hlagY; linarith
  have hnonnegX : 0 ≤ ‖I - X‖ ^ 2 - r ^ 2 := by
    have : 0 ≤ dot (Y - X) (I - X) ^ 2 := sq_nonneg _
    nlinarith [sq_pos_of_pos hpos]
  have hnonnegY : 0 ≤ ‖I - Y‖ ^ 2 - r ^ 2 := by
    have : 0 ≤ dot (X - Y) (I - Y) ^ 2 := sq_nonneg _
    nlinarith [sq_pos_of_pos hpos]
  have hrtX : dot (Y - X) (I - X) / ‖Y - X‖ = √(‖I - X‖ ^ 2 - r ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hX.le hpos.le), div_pow, hsqX,
      mul_div_cancel_right₀ _ (sq_pos_of_pos hpos).ne']
  have hrtY : dot (X - Y) (I - Y) / ‖Y - X‖ = √(‖I - Y‖ ^ 2 - r ^ 2) := by
    rw [← Real.sqrt_sq (div_nonneg hY.le hpos.le), div_pow, hsqY,
      mul_div_cancel_right₀ _ (sq_pos_of_pos hpos).ne']
  have hsum : dot (Y - X) (I - X) + dot (X - Y) (I - Y) = ‖Y - X‖ ^ 2 := by
    rw [norm_sq_eq]; simp only [dot, PiLp.sub_apply]; ring
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖Y - X‖ = (dot (Y - X) (I - X) + dot (X - Y) (I - Y)) / ‖Y - X‖ := by
        rw [hsum, sq, mul_div_cancel_right₀ _ hne]
    _ = dot (Y - X) (I - X) / ‖Y - X‖ + dot (X - Y) (I - Y) / ‖Y - X‖ := add_div _ _ _
    _ = √(‖I - X‖ ^ 2 - r ^ 2) + √(‖I - Y‖ ^ 2 - r ^ 2) := by rw [hrtX, hrtY]

private lemma pitot_necessity {β γ δ : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγδ : γ < δ) (hδ : δ < 2 * Real.pi)
    (hT : IsTangential (pt 0) (pt β) (pt γ) (pt δ)) :
    dist (pt 0) (pt β) + dist (pt γ) (pt δ) =
      dist (pt β) (pt γ) + dist (pt δ) (pt 0) := by
  set A := pt 0
  set B := pt β
  set C := pt γ
  set D := pt δ
  rcases hT with ⟨I, r, hr, hI, hAB, hBC, hCD, hDA⟩
  have hABC_pos : 0 < cross (B - A) (C - A) := by
    rw [cross_pt]
    have s1 : 0 < Real.sin ((β - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  rcases hI with ⟨_, h1, h2, h3, h4⟩ | ⟨hneg, _⟩
  swap
  · linarith
  have hAB_ne : A ≠ B := by
    intro h; rw [h, sub_self] at h1; simp [cross] at h1
  have hBC_ne : B ≠ C := by
    intro h; rw [h, sub_self] at h2; simp [cross] at h2
  have hCD_ne : C ≠ D := by
    intro h; rw [h, sub_self] at h3; simp [cross] at h3
  have hDA_ne : D ≠ A := by
    intro h; rw [h, sub_self] at h4; simp [cross] at h4
  have hnAB : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB_ne.symm)
  have hnBC : ‖C - B‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBC_ne.symm)
  have hnCD : ‖D - C‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hCD_ne.symm)
  have hnDA : ‖A - D‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hDA_ne.symm)
  have hnorm_AB : ‖(1 / ‖B - A‖) • (B - A)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnAB]
  have hnorm_BC : ‖(1 / ‖C - B‖) • (C - B)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnBC]
  have hnorm_CD : ‖(1 / ‖D - C‖) • (D - C)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnCD]
  have hnorm_DA : ‖(1 / ‖A - D‖) • (A - D)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), one_div_mul_cancel hnDA]
  have hnorm_BA : ‖(1 / ‖B - A‖) • (A - B)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), norm_sub_rev A B,
      one_div_mul_cancel hnAB]
  have hnorm_CB : ‖(1 / ‖C - B‖) • (B - C)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), norm_sub_rev B C,
      one_div_mul_cancel hnBC]
  have hnorm_DC : ‖(1 / ‖D - C‖) • (C - D)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), norm_sub_rev C D,
      one_div_mul_cancel hnCD]
  have hnorm_AD : ‖(1 / ‖A - D‖) • (D - A)‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (norm_nonneg _)), norm_sub_rev D A,
      one_div_mul_cancel hnDA]
  have hr1 : cross ((1 / ‖B - A‖) • (B - A)) (I - A) = r := by
    rw [cross_smul_left, one_div_mul_eq_div]
    unfold distToLine at hAB
    rwa [abs_of_pos h1] at hAB
  have hr2 : cross ((1 / ‖C - B‖) • (C - B)) (I - B) = r := by
    rw [cross_smul_left, one_div_mul_eq_div]
    unfold distToLine at hBC
    rwa [abs_of_pos h2] at hBC
  have hr3 : cross ((1 / ‖D - C‖) • (D - C)) (I - C) = r := by
    rw [cross_smul_left, one_div_mul_eq_div]
    unfold distToLine at hCD
    rwa [abs_of_pos h3] at hCD
  have hr4 : cross ((1 / ‖A - D‖) • (A - D)) (I - D) = r := by
    rw [cross_smul_left, one_div_mul_eq_div]
    unfold distToLine at hDA
    rwa [abs_of_pos h4] at hDA
  have hr4' : cross (I - A) ((1 / ‖A - D‖) • (D - A)) = r := by
    have heq : cross (I - A) ((1 / ‖A - D‖) • (D - A)) = cross ((1 / ‖A - D‖) • (A - D)) (I - D) := by
      simp only [cross_smul_right, cross_smul_left]
      congr 1
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq, hr4]
  have hr1' : cross (I - B) ((1 / ‖B - A‖) • (A - B)) = r := by
    have heq : cross (I - B) ((1 / ‖B - A‖) • (A - B)) = cross ((1 / ‖B - A‖) • (B - A)) (I - A) := by
      simp only [cross_smul_right, cross_smul_left]
      congr 1
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq, hr1]
  have hr2' : cross (I - C) ((1 / ‖C - B‖) • (B - C)) = r := by
    have heq : cross (I - C) ((1 / ‖C - B‖) • (B - C)) = cross ((1 / ‖C - B‖) • (C - B)) (I - B) := by
      simp only [cross_smul_right, cross_smul_left]
      congr 1
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq, hr2]
  have hr3' : cross (I - D) ((1 / ‖D - C‖) • (C - D)) = r := by
    have heq : cross (I - D) ((1 / ‖D - C‖) • (C - D)) = cross ((1 / ‖D - C‖) • (D - C)) (I - C) := by
      simp only [cross_smul_right, cross_smul_left]
      congr 1
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq, hr3]
  have hcA : 0 < cross ((1 / ‖B - A‖) • (B - A)) ((1 / ‖A - D‖) • (D - A)) := by
    rw [cross_smul_left, cross_smul_right]
    have hpos_cr : 0 < cross (B - A) (D - A) := by
      rw [cross_pt]
      have s1 : 0 < Real.sin ((β - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin ((δ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s3 : 0 < Real.sin ((δ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    positivity
  have hcB : 0 < cross ((1 / ‖C - B‖) • (C - B)) ((1 / ‖B - A‖) • (A - B)) := by
    rw [cross_smul_left, cross_smul_right]
    have hpos_cr : 0 < cross (C - B) (A - B) := by
      have : cross (C - B) (A - B) = cross (B - A) (C - A) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [this]; exact hABC_pos
    positivity
  have hcC : 0 < cross ((1 / ‖D - C‖) • (D - C)) ((1 / ‖C - B‖) • (B - C)) := by
    rw [cross_smul_left, cross_smul_right]
    have hpos_cr : 0 < cross (D - C) (B - C) := by
      have heq : cross (D - C) (B - C) = cross (C - B) (D - B) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [heq, cross_pt]
      have s1 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin ((δ - γ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s3 : 0 < Real.sin ((δ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    positivity
  have hcD : 0 < cross ((1 / ‖A - D‖) • (A - D)) ((1 / ‖D - C‖) • (C - D)) := by
    rw [cross_smul_left, cross_smul_right]
    have hpos_cr : 0 < cross (A - D) (C - D) := by
      have heq : cross (A - D) (C - D) = cross (C - A) (D - A) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [heq, cross_pt]
      have s1 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin ((δ - γ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s3 : 0 < Real.sin ((δ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    positivity
  have ⟨hdAB, hdAD⟩ := dot_pos_of_cross hnorm_AB hnorm_AD hr hcA hr1 hr4'
  have ⟨hdBC, hdBA⟩ := dot_pos_of_cross hnorm_BC hnorm_BA hr hcB hr2 hr1'
  have ⟨hdCD, hdCB⟩ := dot_pos_of_cross hnorm_CD hnorm_CB hr hcC hr3 hr2'
  have ⟨hdDA, hdDC⟩ := dot_pos_of_cross hnorm_DA hnorm_DC hr hcD hr4 hr3'
  have hpos_AB : 0 < 1 / ‖B - A‖ := one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hnAB.symm)
  have hpos_BC : 0 < 1 / ‖C - B‖ := one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hnBC.symm)
  have hpos_CD : 0 < 1 / ‖D - C‖ := one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hnCD.symm)
  have hpos_DA : 0 < 1 / ‖A - D‖ := one_div_pos.mpr (lt_of_le_of_ne (norm_nonneg _) hnDA.symm)
  have dAB : 0 < dot (B - A) (I - A) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdAB
    exact pos_of_mul_pos_right hdAB hpos_AB.le
  have dBA : 0 < dot (A - B) (I - B) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdBA
    exact pos_of_mul_pos_right hdBA hpos_AB.le
  have dBC : 0 < dot (C - B) (I - B) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdBC
    exact pos_of_mul_pos_right hdBC hpos_BC.le
  have dCB : 0 < dot (B - C) (I - C) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdCB
    exact pos_of_mul_pos_right hdCB hpos_BC.le
  have dCD : 0 < dot (D - C) (I - C) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdCD
    exact pos_of_mul_pos_right hdCD hpos_CD.le
  have dDC : 0 < dot (C - D) (I - D) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdDC
    exact pos_of_mul_pos_right hdDC hpos_CD.le
  have dDA : 0 < dot (A - D) (I - D) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdDA
    exact pos_of_mul_pos_right hdDA hpos_DA.le
  have dAD : 0 < dot (D - A) (I - A) := by
    rw [dot_comm, dot_smul_right, dot_comm] at hdAD
    exact pos_of_mul_pos_right hdAD hpos_DA.le
  have eAB := edge_len_of_tangential hAB_ne hAB dAB dBA
  have eBC := edge_len_of_tangential hBC_ne hBC dBC dCB
  have eCD := edge_len_of_tangential hCD_ne hCD dCD dDC
  have eDA := edge_len_of_tangential hDA_ne hDA dDA dAD
  linarith

private lemma sin_sq_sub_sin_sq (a b : ℝ) :
    Real.sin a ^ 2 + Real.sin b ^ 2 - 2 * Real.sin a * Real.sin b * Real.cos (a - b) =
      Real.sin (a - b) ^ 2 := by
  rw [Real.sin_sub, Real.cos_sub, ← sub_eq_zero]
  have ha : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.cos_sq_add_sin_sq a]
  have hb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.cos_sq_add_sin_sq b]
  ring_nf
  rw [ha, hb]
  ring

private lemma sin_sq_add_sin_sq (a b : ℝ) :
    Real.sin a ^ 2 + Real.sin b ^ 2 + 2 * Real.sin a * Real.sin b * Real.cos (a + b) =
      Real.sin (a + b) ^ 2 := by
  have h := sin_sq_sub_sin_sq a (-b)
  simpa [sub_neg_eq_add, Real.sin_neg] using h

private lemma pitot_sufficiency {β γ δ : ℝ}
    (hβ : 0 < β) (hβγ : β < γ) (hγδ : γ < δ) (hδ : δ < 2 * Real.pi)
    (hpitot : dist (pt 0) (pt β) + dist (pt γ) (pt δ) =
      dist (pt β) (pt γ) + dist (pt δ) (pt 0)) :
    IsTangential (pt 0) (pt β) (pt γ) (pt δ) := by
  set A := pt 0
  set B := pt β
  set C := pt γ
  set D := pt δ
  set x := 2 * Real.sin (β / 2)
  set y := 2 * Real.sin ((γ - β) / 2)
  set z := 2 * Real.sin ((δ - γ) / 2)
  set w := 2 * Real.sin (δ / 2)
  have hx_pos : 0 < x := by
    have : 0 < Real.sin (β / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hy_pos : 0 < y := by
    have : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hz_pos : 0 < z := by
    have : 0 < Real.sin ((δ - γ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hw_pos : 0 < w := by
    have : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hnAB : ‖B - A‖ = x := by
    rw [← dist_eq_norm, dist_comm, dist_pt 0 β (by linarith) (by linarith)]
    simp [x]
  have hnBC : ‖C - B‖ = y := by
    rw [← dist_eq_norm, dist_comm, dist_pt β γ (by linarith) (by linarith)]
  have hnCD : ‖D - C‖ = z := by
    rw [← dist_eq_norm, dist_comm, dist_pt γ δ (by linarith) (by linarith)]
  have hnDA : ‖A - D‖ = w := by
    rw [← dist_eq_norm, dist_pt 0 δ (by linarith) (by linarith)]
    simp [w]
  have hxyzw : x + z = y + w := by
    have d1 : dist A B = x := by rw [dist_eq_norm, norm_sub_rev, hnAB]
    have d2 : dist B C = y := by rw [dist_eq_norm, norm_sub_rev, hnBC]
    have d3 : dist C D = z := by rw [dist_eq_norm, norm_sub_rev, hnCD]
    have d4 : dist D A = w := by rw [dist_eq_norm, norm_sub_rev, hnDA]
    linarith
  set s := x + z
  have hs_pos : 0 < s := by positivity
  have hs_yw : s = y + w := hxyzw
  set p := x * w / s
  set q := x * y / s
  set ρ := √(x * y * z * w) / s
  have hρ_pos : 0 < ρ := by positivity
  set u : Plane := !₂[-Real.sin (β / 2), Real.cos (β / 2)]
  set n : Plane := rot90 u
  set I : Plane := A + p • u + ρ • n
  have hBA_vec : B - A = x • u := by
    ext i
    fin_cases i
    · change Real.cos β - Real.cos 0 = x * (-Real.sin (β / 2))
      rw [Real.cos_zero]
      have hcos : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
        have := Real.cos_two_mul' (β / 2)
        rw [show 2 * (β / 2) = β by ring] at this
        linarith [Real.cos_sq_add_sin_sq (β / 2)]
      rw [hcos]; simp only [x]; ring
    · change Real.sin β - Real.sin 0 = x * Real.cos (β / 2)
      rw [Real.sin_zero]
      have hsin : Real.sin β = 2 * Real.sin (β / 2) * Real.cos (β / 2) := by
        have := Real.sin_two_mul (β / 2)
        rwa [show 2 * (β / 2) = β by ring] at this
      rw [hsin]; simp only [x]; ring
  have hABC_pos : 0 < cross (B - A) (C - A) := by
    rw [cross_pt]
    have s1 : 0 < Real.sin ((β - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hcrAB : cross (B - A) (I - A) = x * ρ := by
    have hIA : I - A = p • u + ρ • n := by simp only [I]; abel
    rw [hBA_vec, hIA]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, n, rot90,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (β / 2)
    linear_combination x * ρ * hsc
  have hcrAB_pos : 0 < cross (B - A) (I - A) := by rw [hcrAB]; positivity
  -- Angle B = γ / 2 formulas
  have hcos_gamma : Real.cos (γ / 2) = (z * w - x * y) / (x * y + z * w) := by
    have h1 := sin_sq_add_sin_sq (β / 2) ((γ - β) / 2)
    rw [show β / 2 + (γ - β) / 2 = γ / 2 by ring] at h1
    have h2 := sin_sq_sub_sin_sq (δ / 2) ((δ - γ) / 2)
    rw [show δ / 2 - (δ - γ) / 2 = γ / 2 by ring] at h2
    have h1' : x ^ 2 + y ^ 2 + 2 * x * y * Real.cos (γ / 2) = 4 * Real.sin (γ / 2) ^ 2 := by
      simp only [x, y]; linear_combination 4 * h1
    have h2' : w ^ 2 + z ^ 2 - 2 * w * z * Real.cos (γ / 2) = 4 * Real.sin (γ / 2) ^ 2 := by
      simp only [w, z]; linear_combination 4 * h2
    have hdiff : x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2 = 2 * (x * y - z * w) := by
      linear_combination (x - y + w - z) * hxyzw
    have hden : x * y + z * w ≠ 0 := by positivity
    field_simp
    linarith
  have hsin_gamma : Real.sin (γ / 2) = 2 * √(x * y * z * w) / (x * y + z * w) := by
    have hpos_sin : 0 < Real.sin (γ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsq : Real.sin (γ / 2) ^ 2 = (2 * √(x * y * z * w) / (x * y + z * w)) ^ 2 := by
      have hsc : Real.sin (γ / 2) ^ 2 = 1 - Real.cos (γ / 2) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (γ / 2)]
      rw [hsc, hcos_gamma]
      have hden : x * y + z * w ≠ 0 := by positivity
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have hnonneg : 0 ≤ 2 * √(x * y * z * w) / (x * y + z * w) := by positivity
    nlinarith
  have hcrBC : cross (C - B) (I - B) = y * ρ := by
    have hIB : I - B = (-q) • u + ρ • n := by
      have hpx : p - x = -q := by
        simp only [p, q]; field_simp; linarith
      calc I - B = (I - A) - (B - A) := by abel
        _ = (p • u + ρ • n) - x • u := by simp only [I, hBA_vec]; abel
        _ = (p - x) • u + ρ • n := by module
        _ = (-q) • u + ρ • n := by rw [hpx]
    have hCB_vec : C - B = y • !₂[-Real.sin ((γ + β) / 2), Real.cos ((γ + β) / 2)] := by
      ext i
      fin_cases i
      · change Real.cos γ - Real.cos β = y * (-Real.sin ((γ + β) / 2))
        have := Real.cos_sub_cos γ β
        rw [this]; simp only [y]; ring
      · change Real.sin γ - Real.sin β = y * Real.cos ((γ + β) / 2)
        have := Real.sin_sub_sin γ β
        simp only [y]; linarith
    rw [hCB_vec, hIB]
    have hcr_trig : cross !₂[-Real.sin ((γ + β) / 2), Real.cos ((γ + β) / 2)] ((-q) • u + ρ • n) =
        q * Real.sin (γ / 2) + ρ * Real.cos (γ / 2) := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, n, rot90,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsin_diff : Real.sin ((γ + β) / 2) * Real.cos (β / 2) -
          Real.cos ((γ + β) / 2) * Real.sin (β / 2) = Real.sin (γ / 2) := by
        rw [← Real.sin_sub]; congr 1; ring
      have hcos_diff : Real.cos ((γ + β) / 2) * Real.cos (β / 2) +
          Real.sin ((γ + β) / 2) * Real.sin (β / 2) = Real.cos (γ / 2) := by
        rw [← Real.cos_sub]; congr 1; ring
      linear_combination q * hsin_diff + ρ * hcos_diff
    rw [cross_smul_left, hcr_trig]
    have hqr : q * Real.sin (γ / 2) + ρ * Real.cos (γ / 2) = ρ := by
      rw [hsin_gamma, hcos_gamma]
      simp only [q, ρ]
      have hden : x * y + z * w ≠ 0 := by positivity
      field_simp
      ring
    rw [hqr]
  have hcrBC_pos : 0 < cross (C - B) (I - B) := by rw [hcrBC]; positivity
  -- Angle A = (δ - β) / 2 formulas
  have hcos_db : Real.cos ((δ - β) / 2) = (x * w - y * z) / (x * w + y * z) := by
    have h1 := sin_sq_sub_sin_sq (δ / 2) (β / 2)
    rw [show δ / 2 - β / 2 = (δ - β) / 2 by ring] at h1
    have h2 := sin_sq_add_sin_sq ((γ - β) / 2) ((δ - γ) / 2)
    rw [show (γ - β) / 2 + (δ - γ) / 2 = (δ - β) / 2 by ring] at h2
    have h1' : w ^ 2 + x ^ 2 - 2 * w * x * Real.cos ((δ - β) / 2) = 4 * Real.sin ((δ - β) / 2) ^ 2 := by
      simp only [w, x]; linear_combination 4 * h1
    have h2' : y ^ 2 + z ^ 2 + 2 * y * z * Real.cos ((δ - β) / 2) = 4 * Real.sin ((δ - β) / 2) ^ 2 := by
      simp only [y, z]; linear_combination 4 * h2
    have hdiff : x ^ 2 + w ^ 2 - y ^ 2 - z ^ 2 = 2 * (x * w - y * z) := by
      linear_combination (x - w + y - z) * hxyzw
    have hden : x * w + y * z ≠ 0 := by positivity
    field_simp
    linarith
  have hsin_db : Real.sin ((δ - β) / 2) = 2 * √(x * y * z * w) / (x * w + y * z) := by
    have hpos_sin : 0 < Real.sin ((δ - β) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsq : Real.sin ((δ - β) / 2) ^ 2 = (2 * √(x * y * z * w) / (x * w + y * z)) ^ 2 := by
      have hsc : Real.sin ((δ - β) / 2) ^ 2 = 1 - Real.cos ((δ - β) / 2) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq ((δ - β) / 2)]
      rw [hsc, hcos_db]
      have hden : x * w + y * z ≠ 0 := by positivity
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have hnonneg : 0 ≤ 2 * √(x * y * z * w) / (x * w + y * z) := by positivity
    nlinarith
  have hcrDA : cross (A - D) (I - D) = w * ρ := by
    have heq : cross (A - D) (I - D) = cross (A - D) (I - A) := by
      simp only [cross, PiLp.sub_apply]; ring
    rw [heq]
    have hAD_vec : A - D = (-w) • !₂[-Real.sin (δ / 2), Real.cos (δ / 2)] := by
      ext i
      fin_cases i
      · change Real.cos 0 - Real.cos δ = (-w) * (-Real.sin (δ / 2))
        rw [Real.cos_zero]
        have hcos : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
          have := Real.cos_two_mul' (δ / 2)
          rw [show 2 * (δ / 2) = δ by ring] at this
          linarith [Real.cos_sq_add_sin_sq (δ / 2)]
        rw [hcos]; simp only [w]; ring
      · change Real.sin 0 - Real.sin δ = (-w) * Real.cos (δ / 2)
        rw [Real.sin_zero]
        have hsin : Real.sin δ = 2 * Real.sin (δ / 2) * Real.cos (δ / 2) := by
          have := Real.sin_two_mul (δ / 2)
          rwa [show 2 * (δ / 2) = δ by ring] at this
        rw [hsin]; simp only [w]; ring
    have hIA : I - A = p • u + ρ • n := by simp only [I]; abel
    rw [hAD_vec, hIA, cross_smul_left]
    have hcr_trig : cross !₂[-Real.sin (δ / 2), Real.cos (δ / 2)] (p • u + ρ • n) =
        -(p * Real.sin ((δ - β) / 2) - ρ * Real.cos ((δ - β) / 2)) := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, n, rot90,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsin_diff : Real.sin (δ / 2) * Real.cos (β / 2) -
          Real.cos (δ / 2) * Real.sin (β / 2) = Real.sin ((δ - β) / 2) := by
        rw [← Real.sin_sub]; congr 1; ring
      have hcos_diff : Real.cos (δ / 2) * Real.cos (β / 2) +
          Real.sin (δ / 2) * Real.sin (β / 2) = Real.cos ((δ - β) / 2) := by
        rw [← Real.cos_sub]; congr 1; ring
      linear_combination -p * hsin_diff + ρ * hcos_diff
    rw [hcr_trig]
    have hpr : p * Real.sin ((δ - β) / 2) - ρ * Real.cos ((δ - β) / 2) = ρ := by
      rw [hsin_db, hcos_db]
      simp only [p, ρ]
      have hden : x * w + y * z ≠ 0 := by positivity
      field_simp
      ring
    rw [hpr]; ring
  have hcrDA_pos : 0 < cross (A - D) (I - D) := by rw [hcrDA]; positivity
  have hcrCD : cross (D - C) (I - C) = z * ρ := by
    have harea := cross_area_quad A B C D I
    have hABC : cross (B - A) (C - A) = x * y * Real.sin (γ / 2) := by
      rw [cross_pt]; simp only [x, y]; ring
    have hACD : cross (C - A) (D - A) = z * w * Real.sin (γ / 2) := by
      rw [cross_pt]; simp only [z, w]; ring
    have hsum_area : cross (B - A) (C - A) + cross (C - A) (D - A) = (x + y + z + w) * ρ := by
      have hsum : x + y + z + w = 2 * s := by linarith
      rw [hABC, hACD, hsin_gamma, hsum]
      simp only [ρ]
      have hden : x * y + z * w ≠ 0 := by positivity
      field_simp
    linarith
  have hcrCD_pos : 0 < cross (D - C) (I - C) := by rw [hcrCD]; positivity
  refine ⟨I, ρ, hρ_pos, Or.inl ⟨hABC_pos, hcrAB_pos, hcrBC_pos, hcrCD_pos, hcrDA_pos⟩, ?_, ?_, ?_, ?_⟩
  · unfold distToLine; rw [abs_of_pos hcrAB_pos, hcrAB, hnAB, mul_div_cancel_left₀ _ hx_pos.ne']
  · unfold distToLine; rw [abs_of_pos hcrBC_pos, hcrBC, hnBC, mul_div_cancel_left₀ _ hy_pos.ne']
  · unfold distToLine; rw [abs_of_pos hcrCD_pos, hcrCD, hnCD, mul_div_cancel_left₀ _ hz_pos.ne']
  · unfold distToLine; rw [abs_of_pos hcrDA_pos, hcrDA, hnDA, mul_div_cancel_left₀ _ hw_pos.ne']

/-! ### Normalized existence and uniqueness -/

private lemma sin_sub_sin_half (γ δ : ℝ) :
    Real.sin (δ / 2) - Real.sin ((δ - γ) / 2) =
      2 * Real.sin (γ / 4) * Real.cos ((2 * δ - γ) / 4) := by
  have h := Real.sin_sub_sin (δ / 2) ((δ - γ) / 2)
  rw [show (δ / 2 - (δ - γ) / 2) / 2 = γ / 4 by ring,
      show (δ / 2 + (δ - γ) / 2) / 2 = (2 * δ - γ) / 4 by ring] at h
  linarith

private lemma sin_sub_sin_rhs (β γ : ℝ) :
    Real.sin (β / 2) - Real.sin ((γ - β) / 2) =
      2 * Real.sin ((2 * β - γ) / 4) * Real.cos (γ / 4) := by
  have h := Real.sin_sub_sin (β / 2) ((γ - β) / 2)
  rw [show (β / 2 - (γ - β) / 2) / 2 = (2 * β - γ) / 4 by ring,
      show (β / 2 + (γ - β) / 2) / 2 = γ / 4 by ring] at h
  linarith

private theorem statement_norm (β γ : ℝ)
    (hβ : 0 < β) (hβγ : β < γ) (hγ : γ < 2 * Real.pi) :
    ∃! D : Plane,
      dist 0 D = 1 ∧
        cross (pt γ - pt 0) (pt β - pt 0) * cross (pt γ - pt 0) (D - pt 0) < 0 ∧
          IsTangential (pt 0) (pt β) (pt γ) D := by
  set rhs := Real.sin (β / 2) - Real.sin ((γ - β) / 2)
  have hγ4_pos : 0 < Real.sin (γ / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_γ4_pos : 0 < Real.cos (γ / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos_γ4_le : Real.cos (γ / 4) ≤ 1 := Real.cos_le_one _
  have habs_sin : |Real.sin ((2 * β - γ) / 4)| < Real.sin (γ / 4) := by
    have h1 : -(γ / 4) < (2 * β - γ) / 4 := by linarith
    have h2 : (2 * β - γ) / 4 < γ / 4 := by linarith
    have hlt : Real.sin ((2 * β - γ) / 4) < Real.sin (γ / 4) :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h2
    have hgt : -Real.sin (γ / 4) < Real.sin ((2 * β - γ) / 4) := by
      rw [← Real.sin_neg]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ h1
    exact abs_lt.mpr ⟨hgt, hlt⟩
  set c := rhs / (2 * Real.sin (γ / 4))
  have hc_eq : c = Real.sin ((2 * β - γ) / 4) * Real.cos (γ / 4) / Real.sin (γ / 4) := by
    simp only [c, rhs, sin_sub_sin_rhs]
    field_simp
  have hc_abs : |c| < Real.cos (γ / 4) := by
    rw [hc_eq, abs_div, abs_mul, abs_of_pos hcos_γ4_pos, abs_of_pos hγ4_pos]
    rw [div_lt_iff₀ hγ4_pos]
    nlinarith
  have hc_bounds : -Real.cos (γ / 4) < c ∧ c < Real.cos (γ / 4) := abs_lt.mp hc_abs
  have hc_unit : -1 ≤ c ∧ c ≤ 1 := ⟨by linarith, by linarith⟩
  set φ := Real.arccos c
  have hφ_nonneg : 0 ≤ φ := Real.arccos_nonneg c
  have hφ_le_pi : φ ≤ Real.pi := Real.arccos_le_pi c
  have hcos_φ : Real.cos φ = c := Real.cos_arccos hc_unit.1 hc_unit.2
  have hφ_gt : γ / 4 < φ := by
    by_contra hle
    push Not at hle
    have hle' : Real.cos (γ / 4) ≤ Real.cos φ :=
      (Real.strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hφ_nonneg, hφ_le_pi⟩).mpr hle
    linarith
  have hφ_lt : φ < Real.pi - γ / 4 := by
    by_contra hle
    push Not at hle
    have hcos_sub : Real.cos (Real.pi - γ / 4) = -Real.cos (γ / 4) := Real.cos_pi_sub _
    have hle' : Real.cos φ ≤ Real.cos (Real.pi - γ / 4) :=
      (Real.strictAntiOn_cos.le_iff_ge ⟨hφ_nonneg, hφ_le_pi⟩ ⟨by linarith, by linarith⟩).mpr hle
    linarith
  set δ := 2 * φ + γ / 2
  have hγδ : γ < δ := by simp only [δ]; linarith
  have hδ : δ < 2 * Real.pi := by simp only [δ]; linarith
  have hpitot_δ : dist (pt 0) (pt β) + dist (pt γ) (pt δ) =
      dist (pt β) (pt γ) + dist (pt δ) (pt 0) := by
    rw [dist_pt 0 β (by linarith) (by linarith),
        dist_pt γ δ (by linarith) (by linarith),
        dist_pt β γ (by linarith) (by linarith),
        dist_comm (pt δ) (pt 0), dist_pt 0 δ (by linarith) (by linarith)]
    simp only [sub_zero]
    have hsin_eq : Real.sin (δ / 2) - Real.sin ((δ - γ) / 2) = rhs := by
      rw [sin_sub_sin_half, show (2 * δ - γ) / 4 = φ by simp only [δ]; ring, hcos_φ]
      simp only [c]
      field_simp
    linarith
  have hcross_δ : cross (pt γ - pt 0) (pt β - pt 0) * cross (pt γ - pt 0) (pt δ - pt 0) < 0 := by
    have h1 : cross (pt γ - pt 0) (pt β - pt 0) < 0 := by
      rw [cross_antisymm, cross_pt]
      have s1 : 0 < Real.sin ((β - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s3 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) s1) s2) s3]
    have h2 : 0 < cross (pt γ - pt 0) (pt δ - pt 0) := by
      rw [cross_pt]
      have s1 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s2 : 0 < Real.sin ((δ - γ) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have s3 : 0 < Real.sin ((δ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      positivity
    nlinarith
  refine ⟨pt δ, ⟨dist_zero_pt δ, hcross_δ, pitot_sufficiency hβ hβγ hγδ hδ hpitot_δ⟩, ?_⟩
  intro D' ⟨hD'_dist, hD'_cross, hD'_tang⟩
  rcases unit_vec_eq_pt D' hD'_dist with ⟨δ', hδ'_0, hδ'_2pi, rfl⟩
  have h1 : cross (pt γ - pt 0) (pt β - pt 0) < 0 := by
    rw [cross_antisymm, cross_pt]
    have s1 : 0 < Real.sin ((β - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith [mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) s1) s2) s3]
  have h2 : 0 < cross (pt γ - pt 0) (pt δ' - pt 0) := by nlinarith
  rw [cross_pt] at h2
  have sγ : 0 < Real.sin ((γ - 0) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sδ'_nonneg : 0 ≤ Real.sin ((δ' - 0) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hprod_pos : 0 < Real.sin ((δ' - γ) / 2) * Real.sin ((δ' - 0) / 2) := by nlinarith
  have hγδ' : γ < δ' := by
    by_contra hle
    push Not at hle
    have hsin_nonpos : Real.sin ((δ' - γ) / 2) ≤ 0 := by
      rw [show (δ' - γ) / 2 = -((γ - δ') / 2) by ring, Real.sin_neg]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := (γ - δ') / 2) (by linarith) (by linarith)
      linarith
    nlinarith
  have hpitot' := pitot_necessity hβ hβγ hγδ' hδ'_2pi hD'_tang
  rw [dist_pt 0 β (by linarith) (by linarith),
      dist_pt γ δ' (by linarith) (by linarith),
      dist_pt β γ (by linarith) (by linarith),
      dist_comm (pt δ') (pt 0), dist_pt 0 δ' (by linarith) (by linarith)] at hpitot'
  simp only [sub_zero] at hpitot'
  have hsin_eq' : Real.sin (δ' / 2) - Real.sin ((δ' - γ) / 2) = rhs := by linarith
  rw [sin_sub_sin_half] at hsin_eq'
  have hcos_eq' : Real.cos ((2 * δ' - γ) / 4) = c := by
    simp only [c]
    rw [← hsin_eq']
    field_simp
  have hφ' : (2 * δ' - γ) / 4 = φ := by
    rw [← Real.arccos_cos (by linarith : 0 ≤ (2 * δ' - γ) / 4) (by linarith : (2 * δ' - γ) / 4 ≤ Real.pi),
      hcos_eq']
  have hδ_eq : δ' = δ := by simp only [δ]; linarith
  rw [hδ_eq]

/-! ### Reduction via similarity and isometries -/

private lemma equiv_statement_of_sim
    (f g : Plane → Plane) (c σ : ℝ)
    (hc : 0 < c) (hσ : σ = 1 ∨ σ = -1)
    (hfg : ∀ P, g (f P) = P) (hgf : ∀ Q, f (g Q) = Q)
    (hnorm : ∀ u v, ‖f u - f v‖ = c * ‖u - v‖)
    (hcross : ∀ u v w, cross (f u - f v) (f w - f v) = σ * c ^ 2 * cross (u - v) (w - v))
    {A B C : Plane}
    (hnorm_target : ∃! D' : Plane,
      dist 0 D' = 1 ∧
        cross (f C - f A) (f B - f A) * cross (f C - f A) (D' - f A) < 0 ∧
          IsTangential (f A) (f B) (f C) D')
    {O : Plane} {R : ℝ} (hO : ∀ P, dist 0 (f P) = 1 ↔ dist O P = R) :
    ∃! D : Plane,
      dist O D = R ∧
        cross (C - A) (B - A) * cross (C - A) (D - A) < 0 ∧
          IsTangential A B C D := by
  have hdistToLine : ∀ P X Y, distToLine (f P) (f X) (f Y) = c * distToLine P X Y := by
    intro P X Y
    unfold distToLine
    rw [hcross Y X P, hnorm Y X, abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hσ_abs, one_mul]
    field_simp
  have hinside : ∀ D I, insideQuad (f A) (f B) (f C) (f D) (f I) ↔ insideQuad A B C D I := by
    intro D I
    unfold insideQuad
    rw [hcross B A C, hcross B A I, hcross C B I, hcross D C I, hcross A D I]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    rcases hσ with rfl | rfl
    · constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · constructor
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
      · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
        · exact Or.inr ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        · exact Or.inl ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have htang : ∀ D, IsTangential (f A) (f B) (f C) (f D) ↔ IsTangential A B C D := by
    intro D
    constructor
    · rintro ⟨I', r', hr', hI', h1, h2, h3, h4⟩
      refine ⟨g I', r' / c, div_pos hr' hc, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hinside, hgf]
        exact hI'
      · have := hdistToLine (g I') A B; rw [hgf] at this; rw [h1] at this
        exact (eq_div_iff hc.ne').mpr (by linarith)
      · have := hdistToLine (g I') B C; rw [hgf] at this; rw [h2] at this
        exact (eq_div_iff hc.ne').mpr (by linarith)
      · have := hdistToLine (g I') C D; rw [hgf] at this; rw [h3] at this
        exact (eq_div_iff hc.ne').mpr (by linarith)
      · have := hdistToLine (g I') D A; rw [hgf] at this; rw [h4] at this
        exact (eq_div_iff hc.ne').mpr (by linarith)
    · rintro ⟨I, r, hr, hI, h1, h2, h3, h4⟩
      refine ⟨f I, c * r, mul_pos hc hr, (hinside D I).mpr hI, ?_, ?_, ?_, ?_⟩
      · rw [hdistToLine, h1]
      · rw [hdistToLine, h2]
      · rw [hdistToLine, h3]
      · rw [hdistToLine, h4]
  have hcross_sign : ∀ D,
      (cross (f C - f A) (f B - f A) * cross (f C - f A) (f D - f A) < 0) ↔
        (cross (C - A) (B - A) * cross (C - A) (D - A) < 0) := by
    intro D
    rw [hcross C A B, hcross C A D]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hc4 : 0 < c ^ 4 := pow_pos hc 4
    have hfac : (σ * c ^ 2 * cross (C - A) (B - A)) * (σ * c ^ 2 * cross (C - A) (D - A)) =
        c ^ 4 * (cross (C - A) (B - A) * cross (C - A) (D - A)) := by
      linear_combination (c ^ 4 * cross (C - A) (B - A) * cross (C - A) (D - A)) * hσ2
    rw [hfac]
    constructor
    · intro h; nlinarith
    · intro h; exact mul_neg_of_pos_of_neg hc4 h
  rcases hnorm_target with ⟨D', ⟨hD'1, hD'2, hD'3⟩, hD'_uniq⟩
  refine ⟨g D', ⟨(hO (g D')).mp (by rwa [hgf]), ?_, ?_⟩, ?_⟩
  · rw [← hcross_sign, hgf]; exact hD'2
  · rw [← htang, hgf]; exact hD'3
  · intro D ⟨hD1, hD2, hD3⟩
    have hfeq : f D = D' := hD'_uniq (f D)
      ⟨(hO D).mpr hD1, (hcross_sign D).mpr hD2, (htang D).mpr hD3⟩
    calc D = g (f D) := (hfg D).symm
      _ = g D' := by rw [hfeq]

private noncomputable def scaleTrans (O : Plane) (R : ℝ) (P : Plane) : Plane :=
  (1 / R) • (P - O)

private noncomputable def invScaleTrans (O : Plane) (R : ℝ) (Q : Plane) : Plane :=
  O + R • Q

private noncomputable def rot (θ : ℝ) (P : Plane) : Plane :=
  !₂[Real.cos θ * P 0 - Real.sin θ * P 1, Real.sin θ * P 0 + Real.cos θ * P 1]

private def refl (P : Plane) : Plane :=
  !₂[P 0, -P 1]

private lemma rot_apply_zero (θ : ℝ) (P : Plane) :
    (rot θ P) 0 = Real.cos θ * P 0 - Real.sin θ * P 1 := by simp [rot]

private lemma rot_apply_one (θ : ℝ) (P : Plane) :
    (rot θ P) 1 = Real.sin θ * P 0 + Real.cos θ * P 1 := by simp [rot]

private lemma refl_apply_zero (P : Plane) : (refl P) 0 = P 0 := by simp [refl]
private lemma refl_apply_one (P : Plane) : (refl P) 1 = -P 1 := by simp [refl]

private lemma rot_neg_rot (θ : ℝ) (P : Plane) : rot (-θ) (rot θ P) = P := by
  ext i
  fin_cases i
  · change Real.cos (-θ) * (rot θ P) 0 - Real.sin (-θ) * (rot θ P) 1 = P 0
    rw [rot_apply_zero, rot_apply_one, Real.cos_neg, Real.sin_neg]
    have hsc := Real.cos_sq_add_sin_sq θ
    linear_combination P 0 * hsc
  · change Real.sin (-θ) * (rot θ P) 0 + Real.cos (-θ) * (rot θ P) 1 = P 1
    rw [rot_apply_zero, rot_apply_one, Real.cos_neg, Real.sin_neg]
    have hsc := Real.cos_sq_add_sin_sq θ
    linear_combination P 1 * hsc

private lemma rot_pt (θ α : ℝ) : rot θ (pt α) = pt (α + θ) := by
  ext i
  fin_cases i
  · change Real.cos θ * Real.cos α - Real.sin θ * Real.sin α = Real.cos (α + θ)
    rw [Real.cos_add]; ring
  · change Real.sin θ * Real.cos α + Real.cos θ * Real.sin α = Real.sin (α + θ)
    rw [Real.sin_add]; ring

private lemma refl_refl (P : Plane) : refl (refl P) = P := by
  ext i; fin_cases i <;> simp [refl]

private lemma refl_pt (α : ℝ) : refl (pt α) = pt (-α) := by
  ext i
  fin_cases i
  · simp [refl, pt, Real.cos_neg]
  · simp [refl, pt, Real.sin_neg]

private lemma refl_pt_two_pi (α : ℝ) : refl (pt α) = pt (2 * Real.pi - α) := by
  ext i
  fin_cases i
  · simp [refl, pt, Real.cos_two_pi_sub]
  · simp [refl, pt, Real.sin_two_pi_sub]

/-- Complete proof of IMO 1962 Problem 5. -/
public theorem imo_1962_p5 : statement := by
  intro O R A B C hR hOA hOB hOC hAB hBC hCA
  let f1 := scaleTrans O R
  let g1 := invScaleTrans O R
  have hf1g1 : ∀ P, g1 (f1 P) = P := by
    intro P; simp only [f1, g1, scaleTrans, invScaleTrans]
    rw [smul_smul, mul_one_div_cancel hR.ne', one_smul]; abel
  have hg1f1 : ∀ Q, f1 (g1 Q) = Q := by
    intro Q; simp only [f1, g1, scaleTrans, invScaleTrans]
    rw [add_sub_cancel_left, smul_smul, one_div_mul_cancel hR.ne', one_smul]
  have hf1_norm : ∀ u v, ‖f1 u - f1 v‖ = (1 / R) * ‖u - v‖ := by
    intro u v
    have hsub : f1 u - f1 v = (1 / R) • (u - v) := by
      simp only [f1, scaleTrans, ← smul_sub]
      congr 1; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (one_div_pos.mpr hR).le]
  have hf1_cross : ∀ u v w, cross (f1 u - f1 v) (f1 w - f1 v) =
      1 * (1 / R) ^ 2 * cross (u - v) (w - v) := by
    intro u v w
    simp only [f1, scaleTrans, cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hf1_O : ∀ P, dist 0 (f1 P) = 1 ↔ dist O P = R := by
    intro P
    rw [dist_zero_left, dist_eq_norm, norm_sub_rev O P]
    have hf1O : f1 O = 0 := by simp [f1, scaleTrans]
    rw [← sub_zero (f1 P), ← hf1O, hf1_norm, one_div_mul_eq_div, div_eq_one_iff_eq hR.ne']
  apply equiv_statement_of_sim f1 g1 (1 / R) 1 (one_div_pos.mpr hR) (Or.inl rfl)
    hf1g1 hg1f1 hf1_norm hf1_cross _ hf1_O
  set A' := f1 A
  set B' := f1 B
  set C' := f1 C
  have hA' : dist 0 A' = 1 := (hf1_O A).mpr hOA
  have hB' : dist 0 B' = 1 := (hf1_O B).mpr hOB
  have hC' : dist 0 C' = 1 := (hf1_O C).mpr hOC
  have hA'B' : A' ≠ B' := fun h => hAB (by simpa [A', B', hf1g1] using congr_arg g1 h)
  have hB'C' : B' ≠ C' := fun h => hBC (by simpa [B', C', hf1g1] using congr_arg g1 h)
  have hC'A' : C' ≠ A' := fun h => hCA (by simpa [C', A', hf1g1] using congr_arg g1 h)
  rcases unit_vec_eq_pt A' hA' with ⟨α, _, _, hA'_eq⟩
  let f2 := rot (-α)
  let g2 := rot α
  have hf2g2 : ∀ P, g2 (f2 P) = P := by
    intro P; simpa [f2, g2, neg_neg] using rot_neg_rot (-α) P
  have hg2f2 : ∀ Q, f2 (g2 Q) = Q := by
    intro Q; exact rot_neg_rot α Q
  have hf2_norm : ∀ u v, ‖f2 u - f2 v‖ = 1 * ‖u - v‖ := by
    intro u v
    rw [one_mul]
    have hsq : ‖f2 u - f2 v‖ ^ 2 = ‖u - v‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]
      simp only [PiLp.sub_apply, f2, rot_apply_zero, rot_apply_one]
      have hsc := Real.cos_sq_add_sin_sq (-α)
      linear_combination ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) * hsc
    nlinarith [norm_nonneg (f2 u - f2 v), norm_nonneg (u - v)]
  have hf2_cross : ∀ u v w, cross (f2 u - f2 v) (f2 w - f2 v) =
      1 * 1 ^ 2 * cross (u - v) (w - v) := by
    intro u v w
    simp only [cross, PiLp.sub_apply, f2, rot_apply_zero, rot_apply_one]
    have hsc := Real.cos_sq_add_sin_sq (-α)
    linear_combination ((u 0 - v 0) * (w 1 - v 1) - (u 1 - v 1) * (w 0 - v 0)) * hsc
  have hf2_O : ∀ P, dist 0 (f2 P) = 1 ↔ dist 0 P = 1 := by
    intro P
    rw [dist_zero_left, dist_zero_left]
    have h0 : f2 0 = 0 := by ext i; fin_cases i <;> simp [f2, rot]
    have := hf2_norm P 0
    rw [h0, sub_zero, sub_zero, one_mul] at this
    rw [this]
  apply equiv_statement_of_sim f2 g2 1 1 one_pos (Or.inl rfl)
    hf2g2 hg2f2 hf2_norm hf2_cross _ hf2_O
  have hA'' : f2 A' = pt 0 := by
    rw [hA'_eq]; simpa [f2, add_neg_cancel] using rot_pt (-α) α
  have hB'' : dist 0 (f2 B') = 1 := (hf2_O B').mpr hB'
  have hC'' : dist 0 (f2 C') = 1 := (hf2_O C').mpr hC'
  have hA''B'' : f2 A' ≠ f2 B' := fun h => hA'B' (by simpa [hf2g2] using congr_arg g2 h)
  have hB''C'' : f2 B' ≠ f2 C' := fun h => hB'C' (by simpa [hf2g2] using congr_arg g2 h)
  have hC''A'' : f2 C' ≠ f2 A' := fun h => hC'A' (by simpa [hf2g2] using congr_arg g2 h)
  rcases unit_vec_eq_pt (f2 B') hB'' with ⟨β, hβ0, hβ2pi, hB''_eq⟩
  rcases unit_vec_eq_pt (f2 C') hC'' with ⟨γ, hγ0, hγ2pi, hC''_eq⟩
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ0 ?_
    intro h0; apply hA''B''; rw [hA'', hB''_eq, ← h0]
  have hγ_pos : 0 < γ := by
    refine lt_of_le_of_ne hγ0 ?_
    intro h0; apply hC''A''; rw [hA'', hC''_eq, ← h0]
  have hβγ_ne : β ≠ γ := by
    intro h; apply hB''C''; rw [hB''_eq, hC''_eq, h]
  rw [hA'', hB''_eq, hC''_eq]
  rcases lt_or_gt_of_ne hβγ_ne with hβγ | hγβ
  · exact statement_norm β γ hβ_pos hβγ hγ2pi
  · have hrefl_norm : ∀ u v, ‖refl u - refl v‖ = 1 * ‖u - v‖ := by
      intro u v
      rw [one_mul]
      have hsq : ‖refl u - refl v‖ ^ 2 = ‖u - v‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        simp only [PiLp.sub_apply, refl_apply_zero, refl_apply_one]
        ring
      nlinarith [norm_nonneg (refl u - refl v), norm_nonneg (u - v)]
    have hrefl_cross : ∀ u v w, cross (refl u - refl v) (refl w - refl v) =
        (-1) * 1 ^ 2 * cross (u - v) (w - v) := by
      intro u v w
      simp only [cross, PiLp.sub_apply, refl_apply_zero, refl_apply_one]
      ring
    have hrefl_O : ∀ P, dist 0 (refl P) = 1 ↔ dist 0 P = 1 := by
      intro P
      rw [dist_zero_left, dist_zero_left]
      have h0 : refl 0 = 0 := by ext i; fin_cases i <;> simp [refl]
      have := hrefl_norm P 0
      rw [h0, sub_zero, sub_zero, one_mul] at this
      rw [this]
    apply equiv_statement_of_sim refl refl 1 (-1) one_pos (Or.inr rfl)
      refl_refl refl_refl hrefl_norm hrefl_cross _ hrefl_O
    rw [refl_pt 0, neg_zero, refl_pt_two_pi β, refl_pt_two_pi γ]
    exact statement_norm (2 * Real.pi - β) (2 * Real.pi - γ)
      (by linarith) (by linarith) (by linarith)

end Imo1962P5
