/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1989/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1989P4` -> `Imo1989P4`; `public theorem main`
-> `public theorem imo_1989_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

namespace Imo1989P4

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The distance from the point `X` to the line through `P` and `Q`. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- The four points `A, B, C, D`, in that cyclic order, form a strictly convex
quadrilateral: all four consecutive turns have the same strict sign. -/
@[expose] public def convexQuad (A B C D : Plane) : Prop :=
  (0 < cross (B - A) (C - B) ∧
      0 < cross (C - B) (D - C) ∧
        0 < cross (D - C) (A - D) ∧
          0 < cross (A - D) (B - A)) ∨
    (cross (B - A) (C - B) < 0 ∧
      cross (C - B) (D - C) < 0 ∧
        cross (D - C) (A - D) < 0 ∧
          cross (A - D) (B - A) < 0)

/-- `P` lies strictly inside the convex hull of `A, B, C, D`: it is a convex
combination of the four vertices with all four coefficients strictly positive.
For a convex quadrilateral this is exactly strict interior membership. -/
@[expose] public def insideQuad (P A B C D : Plane) : Prop :=
  ∃ α β γ δ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧
      α + β + γ + δ = 1 ∧
        P = α • A + β • B + γ • C + δ • D

/-- Complete statement of IMO 1989 Problem 4. The hypotheses are the convex
quadrilateral, `AB = AD + BC`, the interior point `P`, the distance `h` from
`P` to the line `CD`, and `AP = h + AD`, `BP = h + BC`. The conclusion is
`1/√h ≥ 1/√AD + 1/√BC`. The quantity `h` is represented by
`lineDist C D P`; the condition `0 < h` is implied by strict interiority and
is also listed explicitly for readability. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D P : Plane,
    convexQuad A B C D →
      dist A B = dist A D + dist B C →
        insideQuad P A B C D →
          0 < lineDist C D P →
            dist A P = lineDist C D P + dist A D →
              dist B P = lineDist C D P + dist B C →
                1 / Real.sqrt (lineDist C D P) ≥
                  1 / Real.sqrt (dist A D) + 1 / Real.sqrt (dist B C)

open Real

/-! ### Proof-stage auxiliary lemmas: coordinates and basic algebra -/

private def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, PiLp.sub_apply]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, PiLp.sub_apply]; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp [dot, PiLp.smul_apply]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp [dot, PiLp.smul_apply]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross, PiLp.sub_apply]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross, PiLp.sub_apply]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp [cross, PiLp.smul_apply]; ring

private lemma dot_self_eq_dist_sq (X Y : Plane) :
    dot (X - Y) (X - Y) = dist X Y ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

private lemma dist_sq_decomp (e : Plane) (he : dot e e = 1) (X Y : Plane) :
    dist X Y ^ 2 = (dot (X - Y) e) ^ 2 + (cross e (X - Y)) ^ 2 := by
  rw [← dot_self_eq_dist_sq]
  have hx0 := congrArg (fun z => z) (show X - Y = X - Y from rfl)
  -- expand in coordinates using e 0 ^ 2 + e 1 ^ 2 = 1
  have he' : e 0 * e 0 + e 1 * e 1 = 1 := by simpa [dot] using he
  simp only [dot, cross, PiLp.sub_apply]
  nlinarith [he']


/-- The unit vector along the line `CD`, oriented so that `P` has positive
signed distance from the line. -/
private noncomputable def lineUnit (C D P : Plane) : Plane :=
  let v := D - C
  let L := dist C D
  if 0 < cross v (P - C) then (1 / L) • v else (-(1 / L)) • v

private lemma lineUnit_dot (C D P : Plane) (hCD : C ≠ D) :
    dot (lineUnit C D P) (lineUnit C D P) = 1 := by
  have hL : 0 < dist C D := dist_pos.mpr hCD
  have hv : dot (D - C) (D - C) = (dist C D) ^ 2 := by
    have h := dot_self_eq_dist_sq D C
    rw [dist_comm] at h
    exact h
  dsimp [lineUnit]
  split_ifs
  · rw [dot_smul_left, dot_smul_right, hv]
    field_simp [hL.ne']
  · rw [dot_smul_left, dot_smul_right, hv]
    field_simp [hL.ne']

private lemma lineUnit_cross_CD (C D P : Plane) :
    cross (lineUnit C D P) (D - C) = 0 := by
  have hvv : cross (D - C) (D - C) = 0 := by
    simp [cross]
    ring
  dsimp [lineUnit]
  split_ifs
  · rw [cross_smul_left, hvv, mul_zero]
  · rw [cross_smul_left, hvv, mul_zero]

private lemma lineUnit_cross_P (C D P : Plane) (hpos : 0 < lineDist C D P) :
    cross (lineUnit C D P) (P - C) = lineDist C D P := by
  let c0 := cross (D - C) (P - C)
  have hh : lineDist C D P = |c0| / dist C D := rfl
  have hL : 0 < dist C D := dist_pos.mpr (by
    intro hCD
    have : lineDist C D P = 0 := by simp [lineDist, hCD]
    linarith)
  have hc0ne : c0 ≠ 0 := by
    intro hc0
    have : lineDist C D P = 0 := by rw [hh, hc0]; simp
    linarith
  dsimp [lineUnit]
  by_cases h0 : 0 < cross (D - C) (P - C)
  · rw [ite_eq_left h0, cross_smul_left]
    rw [hh, abs_of_pos h0]
    field_simp [hL.ne']
  · have hneg : cross (D - C) (P - C) < 0 := by
      exact lt_of_le_of_ne (le_of_not_gt h0) (by simpa [c0] using hc0ne)
    rw [ite_eq_right h0, cross_smul_left]
    rw [hh, abs_of_neg hneg]
    field_simp [hL.ne']

private lemma cross_CD_eq (A C D : Plane) :
    cross (D - C) (A - C) = cross (D - C) (A - D) := by
  simp [cross, PiLp.sub_apply]
  ring

private lemma cross_CB_DC_eq (B C D : Plane) :
    cross (C - B) (D - C) = cross (D - C) (B - C) := by
  simp [cross, PiLp.sub_apply]
  ring

private lemma convexQuad_side_CD {A B C D : Plane} (h : convexQuad A B C D) :
    (0 < cross (D - C) (A - C) ∧ 0 < cross (D - C) (B - C)) ∨
      (cross (D - C) (A - C) < 0 ∧ cross (D - C) (B - C) < 0) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    constructor
    · rwa [cross_CD_eq A C D]
    · rwa [← cross_CB_DC_eq B C D]
  · right
    constructor
    · rwa [cross_CD_eq A C D]
    · rwa [← cross_CB_DC_eq B C D]


private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross, PiLp.add_apply]; ring

private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross, PiLp.add_apply]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot, PiLp.add_apply]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot, PiLp.add_apply]; ring

private lemma inside_sub_C {α β γ δ : ℝ} (hsum : α + β + γ + δ = 1)
    {A B C D P : Plane} (hP : P = α • A + β • B + γ • C + δ • D) :
    P - C = α • (A - C) + β • (B - C) + δ • (D - C) := by
  rw [hP]
  ext i
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  linear_combination (C i) * hsum

private lemma inside_sub_P {α β γ δ : ℝ} (hsum : α + β + γ + δ = 1)
    {A B C D P : Plane} (hP : P = α • A + β • B + γ • C + δ • D) :
    (0 : Plane) = α • (A - P) + β • (B - P) + γ • (C - P) + δ • (D - P) := by
  rw [hP]
  ext i
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  linear_combination (α * A i + β * B i + γ * C i + δ * D i) * hsum

private lemma convexQuad_C_ne_D {A B C D : Plane} (h : convexQuad A B C D) : C ≠ D := by
  intro hCD
  rcases h with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩
  · rw [hCD] at h2; simp [cross] at h2
  · rw [hCD] at h2; simp [cross] at h2

private lemma convexQuad_A_ne_D {A B C D : Plane} (h : convexQuad A B C D) : A ≠ D := by
  intro hAD
  rcases h with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
  · rw [hAD] at h3; simp [cross] at h3
  · rw [hAD] at h3; simp [cross] at h3

private lemma convexQuad_B_ne_C {A B C D : Plane} (h : convexQuad A B C D) : B ≠ C := by
  intro hBC
  rcases h with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩
  · rw [hBC] at h2; simp [cross] at h2
  · rw [hBC] at h2; simp [cross] at h2


private lemma lineUnit_eq_smul (C D P : Plane) (hCD : C ≠ D) :
    ∃ κ : ℝ, κ ≠ 0 ∧ lineUnit C D P = κ • (D - C) := by
  have hL : 0 < dist C D := dist_pos.mpr hCD
  dsimp [lineUnit]
  by_cases h0 : 0 < cross (D - C) (P - C)
  · refine ⟨1 / dist C D, one_div_ne_zero hL.ne', ?_⟩
    rw [ite_eq_left h0]
  · refine ⟨-(1 / dist C D), neg_ne_zero.mpr (one_div_ne_zero hL.ne'), ?_⟩
    rw [ite_eq_right h0]

private lemma dist_sq_coords (e : Plane) (he : dot e e = 1) (P C X Y : Plane) :
    dist X Y ^ 2 = (dot (X - P) e - dot (Y - P) e) ^ 2 +
      (cross e (X - C) - cross e (Y - C)) ^ 2 := by
  rw [dist_sq_decomp e he X Y]
  congr 1
  · rw [show X - Y = (X - P) - (Y - P) by abel, dot_sub_left]
  · rw [show X - Y = (X - C) - (Y - C) by abel, cross_sub_right]

private lemma sign_pair_of_mul_pos {a d : ℝ} (h : 0 < d * (2 * a - d)) :
    (0 < a ∧ 0 < d) ∨ (a < 0 ∧ d < 0) := by
  have hiff : 0 < d ↔ 0 < 2 * a - d := pos_iff_pos_of_mul_pos h
  rcases lt_trichotomy d 0 with hd | hd | hd
  · right
    have hnot : ¬ 0 < d := by linarith
    have hnot2 : ¬ 0 < 2 * a - d := hiff.not.mp hnot
    have hne : d * (2 * a - d) ≠ 0 := ne_of_gt h
    have h2ne : 2 * a - d ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hne
      exact hne rfl
    have h2 : 2 * a - d < 0 := lt_of_le_of_ne (le_of_not_gt hnot2) h2ne
    constructor <;> linarith
  · rw [hd] at h; linarith
  · left
    have h2 : 0 < 2 * a - d := hiff.mp hd
    constructor <;> linarith

private lemma dot_inside_zero {α β γ δ : ℝ} (hsum : α + β + γ + δ = 1)
    {A B C D P : Plane} (hP : P = α • A + β • B + γ • C + δ • D) (e : Plane) :
    (0 : ℝ) = α * dot (A - P) e + β * dot (B - P) e +
      γ * dot (C - P) e + δ * dot (D - P) e := by
  have h0 := congrArg (fun z => dot z e) (inside_sub_P hsum hP)
  have hzero : dot (0 : Plane) e = 0 := by simp [dot]
  have hlin : dot (α • (A - P) + β • (B - P) + γ • (C - P) + δ • (D - P)) e =
      α * dot (A - P) e + β * dot (B - P) e + γ * dot (C - P) e + δ * dot (D - P) e := by
    simp [dot_add_left, dot_smul_left, add_assoc]
  rw [hzero, hlin] at h0
  exact h0


private lemma sign_both_of_mul_pos {u v : ℝ} (h : 0 < u * v) :
    (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) := by
  rcases lt_or_gt_of_ne (show u ≠ 0 by intro h0; rw [h0, zero_mul] at h; linarith)
    with hu | hu
  · right
    have hv : v < 0 := by
      by_contra hvnot
      have : u * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu) (le_of_not_gt hvnot)
      linarith
    exact ⟨hu, hv⟩
  · left
    have hv : 0 < v := by
      by_contra hvnot
      have hvle : v ≤ 0 := le_of_not_gt hvnot
      have : u * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu) hvle
      linarith
    exact ⟨hu, hv⟩

private lemma dot_zero_left (e : Plane) : dot (0 : Plane) e = 0 := by
  simp [dot]

private lemma cross_zero_right (e : Plane) : cross e (0 : Plane) = 0 := by
  simp [cross]

private lemma sq_lt_sq_of_pos_of_lt {x u : ℝ} (hx : 0 < x) (hu : 0 < u) (h : x < u) :
    x ^ 2 < u ^ 2 := by
  nlinarith

private lemma sq_le_sq_of_eq_add {x u s : ℝ} (h : x ^ 2 = s ^ 2 + u ^ 2) : u ^ 2 ≤ x ^ 2 := by
  nlinarith [sq_nonneg s]

private lemma sin_arccos_ratio_a {a u h x : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hAP : (x + h) ^ 2 = a ^ 2 + (u - h) ^ 2) :
    Real.sin (Real.arccos ((h - u) / (x + h))) = |a| / (x + h) := by
  have hxp : 0 < x + h := by linarith
  have hsq : 1 - ((h - u) / (x + h)) ^ 2 = (a / (x + h)) ^ 2 := by
    field_simp [hxp.ne']
    nlinarith [hAP]
  rw [Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hxp]

private lemma sin_arccos_ratio_lam {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Real.sin (Real.arccos (h / (x + h))) =
      Real.sqrt (x * (x + 2 * h)) / (x + h) := by
  have hxp : 0 < x + h := by linarith
  have hnonneg : 0 ≤ x * (x + 2 * h) := by positivity
  have hsq : 1 - (h / (x + h)) ^ 2 = x * (x + 2 * h) / (x + h) ^ 2 := by
    field_simp [hxp.ne']
    ring
  rw [Real.sin_arccos, hsq, Real.sqrt_div hnonneg ((x + h) ^ 2), Real.sqrt_sq (le_of_lt hxp)]

private lemma sin_arccos_ratio_mu {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    Real.sin (Real.arccos ((h - x) / (x + h))) =
      2 * Real.sqrt (x * h) / (x + h) := by
  have hxp : 0 < x + h := by linarith
  have hnonneg : 0 ≤ x * h := by positivity
  have hsq : 1 - ((h - x) / (x + h)) ^ 2 = 4 * (x * h) / (x + h) ^ 2 := by
    field_simp [hxp.ne']
    ring
  have hsqrt : Real.sqrt (4 * (x * h)) = 2 * Real.sqrt (x * h) := by
    rw [show (4 : ℝ) * (x * h) = 2 ^ 2 * (x * h) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Real.sin_arccos, hsq, Real.sqrt_div (by positivity) ((x + h) ^ 2), hsqrt,
    Real.sqrt_sq (le_of_lt hxp)]

private lemma pair_numer {a b u v x y h : ℝ}
    (hAP : (x + h) ^ 2 = a ^ 2 + (u - h) ^ 2)
    (hBP : (y + h) ^ 2 = b ^ 2 + (v - h) ^ 2)
    (hAB : (x + y) ^ 2 = (a - b) ^ 2 + (u - v) ^ 2) :
    (h - u) * (h - v) + a * b = h * (x + y + h) - x * y := by
  nlinarith [hAP, hBP, hAB]


private lemma cos_arccos_sum_lam {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    Real.cos (Real.arccos (h / (x + h)) + Real.arccos (h / (y + h))) =
      (h ^ 2 - Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) /
        ((x + h) * (y + h)) := by
  have hxp : 0 < x + h := by linarith
  have hyp : 0 < y + h := by linarith
  have hlx1 : h / (x + h) < 1 := by rw [div_lt_one hxp]; linarith
  have hly1 : h / (y + h) < 1 := by rw [div_lt_one hyp]; linarith
  have hlx0 : 0 < h / (x + h) := by positivity
  have hly0 : 0 < h / (y + h) := by positivity
  rw [Real.cos_add,
    Real.cos_arccos (by linarith) (le_of_lt hlx1),
    Real.cos_arccos (by linarith) (le_of_lt hly1),
    sin_arccos_ratio_lam hx hh, sin_arccos_ratio_lam hy hh]
  field_simp [hxp.ne', hyp.ne']

private lemma cos_arccos_sum_mu {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    Real.cos (Real.arccos ((h - x) / (x + h)) + Real.arccos ((h - y) / (y + h))) =
      ((h - x) * (h - y) - 4 * h * Real.sqrt (x * y)) / ((x + h) * (y + h)) := by
  have hxp : 0 < x + h := by linarith
  have hyp : 0 < y + h := by linarith
  have hμx_gt : -1 < (h - x) / (x + h) := by rw [lt_div_iff₀ hxp]; linarith [hh]
  have hμx_lt : (h - x) / (x + h) < 1 := by rw [div_lt_one hxp]; linarith [hx]
  have hμy_gt : -1 < (h - y) / (y + h) := by rw [lt_div_iff₀ hyp]; linarith [hh]
  have hμy_lt : (h - y) / (y + h) < 1 := by rw [div_lt_one hyp]; linarith [hy]
  rw [Real.cos_add, Real.cos_arccos (le_of_lt hμx_gt) (le_of_lt hμx_lt),
    Real.cos_arccos (le_of_lt hμy_gt) (le_of_lt hμy_lt),
    sin_arccos_ratio_mu hx hh, sin_arccos_ratio_mu hy hh]
  have hsqrtprod : Real.sqrt (h * x) * Real.sqrt (h * y) = h * Real.sqrt (x * y) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ h * x)]
    rw [show (h * x) * (h * y) = h ^ 2 * (x * y) by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ h ^ 2), Real.sqrt_sq (le_of_lt hh)]
  field_simp [hxp.ne', hyp.ne']
  nlinarith [hsqrtprod]

private lemma cos_sum_formula {a b u v x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hAPsq : (x + h) ^ 2 = a ^ 2 + (u - h) ^ 2)
    (hBPsq : (y + h) ^ 2 = b ^ 2 + (v - h) ^ 2)
    (hABsq : (x + y) ^ 2 = (a - b) ^ 2 + (u - v) ^ 2)
    (hab_neg : a * b < 0) :
    (h - u) / (x + h) * ((h - v) / (y + h)) - |a| / (x + h) * (|b| / (y + h)) =
      (h * (x + y + h) - x * y) / ((x + h) * (y + h)) := by
  have hxp : 0 < x + h := by linarith
  have hyp : 0 < y + h := by linarith
  have hnum := pair_numer hAPsq hBPsq hABsq
  have habs : |a| * |b| = -(a * b) := by
    rw [← abs_mul]
    exact abs_of_neg hab_neg
  field_simp [hxp.ne', hyp.ne']
  nlinarith [hnum, habs]

private lemma claim1_sqrt {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    x * y - h * (x + y) <
      Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h)) := by
  have hprod : 0 ≤ Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h)) := by positivity
  by_cases hle : x * y - h * (x + y) ≤ 0
  · have hpos : 0 < Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h)) := by positivity
    linarith
  · have hpos : 0 < x * y - h * (x + y) := lt_of_not_ge hle
    have hxy : h * (x + y) < x * y := by linarith
    have hxyp : 0 < x * y := mul_pos hx hy
    have hxypos : 0 < x + y := by linarith
    have hdiff : 0 < x * (x + 2 * h) * (y * (y + 2 * h)) - (x * y - h * (x + y)) ^ 2 := by
      have h1 : h * (x + y) ^ 2 < x * y * (x + y) := by
        have := mul_lt_mul_of_pos_right hxy hxypos
        nlinarith [this]
      have h2 : 0 < 4 * x * y * (x + y + h) - x * y * (x + y) := by
        nlinarith [hxyp, hx, hy, hh]
      have h3 : 0 < h * (4 * x * y * (x + y + h) - h * (x + y) ^ 2) := by
        have hbracket : 0 < 4 * x * y * (x + y + h) - h * (x + y) ^ 2 := by
          nlinarith [h1, h2]
        exact mul_pos hh hbracket
      nlinarith [h3]
    have hBsq : (Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) ^ 2 =
        x * (x + 2 * h) * (y * (y + 2 * h)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hsq : (x * y - h * (x + y)) ^ 2 <
        (Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) ^ 2 := by
      rw [hBsq]; linarith [hdiff]
    exact (sq_lt_sq₀ (le_of_lt hpos) hprod).mp hsq

private lemma claim2_num {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hbig : x * y < h * (Real.sqrt x + Real.sqrt y) ^ 2) :
    (h - x) * (h - y) - 4 * h * Real.sqrt (x * y) < h * (x + y + h) - x * y := by
  have hsq : (Real.sqrt x + Real.sqrt y) ^ 2 = x + y + 2 * Real.sqrt (x * y) := by
    rw [add_sq, Real.sq_sqrt (le_of_lt hx), Real.sq_sqrt (le_of_lt hy),
      Real.sqrt_mul (le_of_lt hx)]
    ring
  nlinarith [hbig, hsq]

private lemma claim1_div {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    (h ^ 2 - Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) /
        ((x + h) * (y + h)) <
      (h * (x + y + h) - x * y) / ((x + h) * (y + h)) := by
  have hden : 0 < (x + h) * (y + h) := by positivity
  have hnum := claim1_sqrt hx hy hh
  rw [div_lt_div_iff_of_pos_right hden]
  linarith

private lemma claim2_div {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hbig : x * y < h * (Real.sqrt x + Real.sqrt y) ^ 2) :
    ((h - x) * (h - y) - 4 * h * Real.sqrt (x * y)) / ((x + h) * (y + h)) <
      (h * (x + y + h) - x * y) / ((x + h) * (y + h)) := by
  have hden : 0 < (x + h) * (y + h) := by positivity
  have hnum := claim2_num hx hy hh hbig
  rw [div_lt_div_iff_of_pos_right hden]
  linarith


private lemma claim1_angle {x y h lamx lamy γ : ℝ}
    (hlamx_pos : 0 < lamx) (hlamy_pos : 0 < lamy)
    (_hγ0 : 0 ≤ γ) (hγπ : γ ≤ π)
    (hcosγ : Real.cos γ = (h * (x + y + h) - x * y) / ((x + h) * (y + h)))
    (hcosLam : Real.cos (lamx + lamy) =
      (h ^ 2 - Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) /
        ((x + h) * (y + h)))
    (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) :
    γ < lamx + lamy := by
  have hlamsum0 : 0 ≤ lamx + lamy := by linarith
  have hcos_gt : Real.cos (lamx + lamy) < Real.cos γ := by
    rw [hcosLam, hcosγ]
    exact claim1_div hx hy hh
  by_contra hnot
  have hle : lamx + lamy ≤ γ := le_of_not_gt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hlamsum0 hγπ hlt
    linarith [hcos_gt, hc]
  · rw [heq] at hcos_gt
    exact lt_irrefl _ hcos_gt

private lemma claim2_angle {x y h μx μy γ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hh : 0 < h) (hγπ : γ ≤ π)
    (hcosγ : Real.cos γ = (h * (x + y + h) - x * y) / ((x + h) * (y + h)))
    (hcosMu : Real.cos (μx + μy) =
      ((h - x) * (h - y) - 4 * h * Real.sqrt (x * y)) / ((x + h) * (y + h)))
    (hμx_ltπ : μx < π) (hμy_ltπ : μy < π)
    (hbig : x * y < h * (Real.sqrt x + Real.sqrt y) ^ 2) :
    γ < 2 * π - (μx + μy) := by
  by_cases hμlt : μx + μy < π
  · linarith [hγπ]
  · have hμsum_lt2π : μx + μy < 2 * π := by linarith
    have htarget0 : 0 ≤ 2 * π - (μx + μy) := by linarith
    have hcos_gt : Real.cos (μx + μy) < Real.cos γ := by
      rw [hcosMu, hcosγ]
      exact claim2_div hx hy hh hbig
    have hcos_target : Real.cos (2 * π - (μx + μy)) = Real.cos (μx + μy) :=
      Real.cos_two_pi_sub _
    by_contra hnot
    have hle : 2 * π - (μx + μy) ≤ γ := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi htarget0 hγπ hlt
      rw [hcos_target] at hc
      linarith [hcos_gt, hc]
    · rw [← heq] at hcos_gt
      rw [hcos_target] at hcos_gt
      exact lt_irrefl _ hcos_gt

private lemma step4_contra {S γ lamx lamy μx μy : ℝ}
    (hclaim1 : γ < lamx + lamy) (hS_low : lamx + lamy ≤ S)
    (hS_cases : S = γ ∨ S = 2 * π - γ)
    (hclaim2 : γ < 2 * π - (μx + μy)) (hS_high : S ≤ μx + μy) : False := by
  rcases hS_cases with h | h
  · have h1 : lamx + lamy ≤ γ := hS_low.trans_eq h
    linarith [hclaim1, h1]
  · have h1 : μx + μy < S := by linarith [hclaim2, h]
    linarith [h1, hS_high]

private lemma eq_or_two_pi_sub_of_cos_eq {S γ : ℝ} (hS0 : 0 < S) (hS2 : S < 2 * π)
    (hγ0 : 0 ≤ γ) (hγπ : γ ≤ π) (hcos : Real.cos S = Real.cos γ) :
    S = γ ∨ S = 2 * π - γ := by
  by_cases hle : S ≤ π
  · left
    exact Real.injOn_cos ⟨le_of_lt hS0, hle⟩ ⟨hγ0, hγπ⟩ hcos
  · right
    have hSgt : π < S := lt_of_not_ge hle
    have h2πS0 : 0 ≤ 2 * π - S := by linarith
    have h2πSπ : 2 * π - S ≤ π := by linarith
    have hcos2 : Real.cos (2 * π - S) = Real.cos γ := by
      rw [Real.cos_two_pi_sub, hcos]
    have h := Real.injOn_cos ⟨h2πS0, h2πSπ⟩ ⟨hγ0, hγπ⟩ hcos2
    linarith

private lemma final_ineq {x y h : ℝ} (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hhle : h ≤ x * y / (Real.sqrt x + Real.sqrt y) ^ 2) :
    1 / Real.sqrt h ≥ 1 / Real.sqrt x + 1 / Real.sqrt y := by
  have hsum : 0 < Real.sqrt x + Real.sqrt y := by positivity
  have hstar : 0 < x * y / (Real.sqrt x + Real.sqrt y) ^ 2 := by positivity
  have hsqrt_le : Real.sqrt h ≤ Real.sqrt (x * y / (Real.sqrt x + Real.sqrt y) ^ 2) :=
    Real.sqrt_le_sqrt hhle
  have hhpos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  have hinv : 1 / Real.sqrt (x * y / (Real.sqrt x + Real.sqrt y) ^ 2) ≤ 1 / Real.sqrt h :=
    one_div_le_one_div_of_le hhpos hsqrt_le
  have hsqrt_xy : Real.sqrt (x * y) = Real.sqrt x * Real.sqrt y := Real.sqrt_mul (le_of_lt hx) y
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsqrt_hstar : Real.sqrt (x * y / (Real.sqrt x + Real.sqrt y) ^ 2) =
      Real.sqrt (x * y) / (Real.sqrt x + Real.sqrt y) := by
    rw [Real.sqrt_div (by positivity) ((Real.sqrt x + Real.sqrt y) ^ 2),
      Real.sqrt_sq (le_of_lt hsum)]
  have heq : 1 / Real.sqrt (x * y / (Real.sqrt x + Real.sqrt y) ^ 2) =
      1 / Real.sqrt x + 1 / Real.sqrt y := by
    rw [hsqrt_hstar, hsqrt_xy]
    field_simp [hsum.ne', hsx.ne', hsy.ne']
    ring
  linarith


private lemma p4_core {A B C D P : Plane} (hconv : convexQuad A B C D)
    (hAB : dist A B = dist A D + dist B C) (hinside : insideQuad P A B C D)
    (hhpos : 0 < lineDist C D P)
    (hAP : dist A P = lineDist C D P + dist A D)
    (hBP : dist B P = lineDist C D P + dist B C) :
    1 / Real.sqrt (lineDist C D P) ≥ 1 / Real.sqrt (dist A D) + 1 / Real.sqrt (dist B C) := by
  classical
  let e := lineUnit C D P
  let h := lineDist C D P
  let x := dist A D
  let y := dist B C
  let a := dot (A - P) e
  let b := dot (B - P) e
  let c := dot (C - P) e
  let d := dot (D - P) e
  let u := cross e (A - C)
  let v := cross e (B - C)
  have hCD : C ≠ D := convexQuad_C_ne_D hconv
  have hAD : A ≠ D := convexQuad_A_ne_D hconv
  have hBC : B ≠ C := convexQuad_B_ne_C hconv
  have hpos : 0 < h := hhpos
  have hx : 0 < x := dist_pos.mpr hAD
  have hy : 0 < y := dist_pos.mpr hBC
  have he_dot : dot e e = 1 := lineUnit_dot C D P hCD
  have heD : cross e (D - C) = 0 := lineUnit_cross_CD C D P
  have heP : cross e (P - C) = h := lineUnit_cross_P C D P hpos
  have hAP_eq : dist A P = x + h := by dsimp [x, h]; linarith
  have hBP_eq : dist B P = y + h := by dsimp [y, h]; linarith
  have hAB_eq : dist A B = x + y := by dsimp [x, y]; linarith
  have hADsq : x ^ 2 = (a - d) ^ 2 + u ^ 2 := by
    have h1 := dist_sq_coords e he_dot P C A D
    simpa [x, a, d, u, heD] using h1
  have hAPsq : (x + h) ^ 2 = a ^ 2 + (u - h) ^ 2 := by
    have h1 := dist_sq_coords e he_dot P C A P
    rw [hAP_eq] at h1
    simpa [a, u, heP, dot_zero_left] using h1
  have hBCsq : y ^ 2 = (b - c) ^ 2 + v ^ 2 := by
    have h1 := dist_sq_coords e he_dot P C B C
    simpa [y, b, c, v, cross_zero_right] using h1
  have hBPsq : (y + h) ^ 2 = b ^ 2 + (v - h) ^ 2 := by
    have h1 := dist_sq_coords e he_dot P C B P
    rw [hBP_eq] at h1
    simpa [b, v, heP, dot_zero_left] using h1
  have hABsq : (x + y) ^ 2 = (a - b) ^ 2 + (u - v) ^ 2 := by
    have h1 := dist_sq_coords e he_dot P C A B
    rw [hAB_eq] at h1
    simpa [a, b, u, v] using h1
  have heqA : d * (2 * a - d) = 2 * h * (x + u) := by
    nlinarith [hAPsq, hADsq]
  have heqB : c * (2 * b - c) = 2 * h * (y + v) := by
    nlinarith [hBPsq, hBCsq]
  obtain ⟨α, β, γ, δ, hα, hβ, hγ, hδ, hsum, hP⟩ := hinside
  have h_in_u : h = α * u + β * v := by
    have hPC := inside_sub_C hsum hP
    have hlin := congrArg (fun z => cross e z) hPC
    rw [heP] at hlin
    have hexp : cross e (α • (A - C) + β • (B - C) + δ • (D - C)) =
        α * u + β * v := by
      simp [cross_add_right, cross_smul_right, u, v, heD, add_assoc]
    rw [hexp] at hlin
    exact hlin
  have h_coord0 : (0 : ℝ) = α * a + β * b + γ * c + δ * d := by
    simpa [a, b, c, d] using dot_inside_zero hsum hP e
  have h_uv_pos : 0 < u * v := by
    obtain ⟨κ, hκ, heκ⟩ := lineUnit_eq_smul C D P hCD
    have hside := convexQuad_side_CD hconv
    have hprod : 0 < cross (D - C) (A - C) * cross (D - C) (B - C) := by
      rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact mul_pos hA hB
      · exact mul_pos_of_neg_of_neg hA hB
    have hu : u = κ * cross (D - C) (A - C) := by
      dsimp [u, e]; rw [heκ, cross_smul_left]
    have hv : v = κ * cross (D - C) (B - C) := by
      dsimp [v, e]; rw [heκ, cross_smul_left]
    rw [hu, hv]
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
    have hprod' : 0 < κ ^ 2 * (cross (D - C) (A - C) * cross (D - C) (B - C)) :=
      mul_pos hκ2 hprod
    rwa [show (κ * cross (D - C) (A - C)) * (κ * cross (D - C) (B - C)) =
      κ ^ 2 * (cross (D - C) (A - C) * cross (D - C) (B - C)) by ring]
  have hu_pos : 0 < u := by
    rcases sign_both_of_mul_pos h_uv_pos with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hu
    · exfalso
      have h1 : α * u < 0 := mul_neg_of_pos_of_neg hα hu
      have h2 : β * v < 0 := mul_neg_of_pos_of_neg hβ hv
      linarith [h_in_u, h1, h2, hpos]
  have hv_pos : 0 < v := by
    rcases sign_both_of_mul_pos h_uv_pos with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hv
    · exfalso
      have h1 : α * u < 0 := mul_neg_of_pos_of_neg hα hu
      have h2 : β * v < 0 := mul_neg_of_pos_of_neg hβ hv
      linarith [h_in_u, h1, h2, hpos]
  have hu_le_x : u ≤ x := by
    by_contra hnot
    have hlt : x < u := lt_of_not_ge hnot
    have hsq : x ^ 2 < u ^ 2 := sq_lt_sq_of_pos_of_lt hx hu_pos hlt
    have hle : u ^ 2 ≤ x ^ 2 := sq_le_sq_of_eq_add hADsq
    linarith
  have hv_le_y : v ≤ y := by
    by_contra hnot
    have hlt : y < v := lt_of_not_ge hnot
    have hsq : y ^ 2 < v ^ 2 := sq_lt_sq_of_pos_of_lt hy hv_pos hlt
    have hle : v ^ 2 ≤ y ^ 2 := sq_le_sq_of_eq_add hBCsq
    linarith
  have heqA_pos : 0 < d * (2 * a - d) := by
    rw [heqA]
    have hxu : 0 < x + u := by linarith
    exact mul_pos (by linarith) hxu
  have heqB_pos : 0 < c * (2 * b - c) := by
    rw [heqB]
    have hyv : 0 < y + v := by linarith
    exact mul_pos (by linarith) hyv
  have hsignA := sign_pair_of_mul_pos heqA_pos
  have hsignB := sign_pair_of_mul_pos heqB_pos
  have hab_opp : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
    rcases hsignA with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> rcases hsignB with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · exfalso
      have h1 : 0 < α * a := mul_pos hα ha
      have h2 : 0 < β * b := mul_pos hβ hb
      have h3 : 0 < γ * c := mul_pos hγ hc
      have h4 : 0 < δ * d := mul_pos hδ hd
      linarith [h_coord0, h1, h2, h3, h4]
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exfalso
      have h1 : α * a < 0 := mul_neg_of_pos_of_neg hα ha
      have h2 : β * b < 0 := mul_neg_of_pos_of_neg hβ hb
      have h3 : γ * c < 0 := mul_neg_of_pos_of_neg hγ hc
      have h4 : δ * d < 0 := mul_neg_of_pos_of_neg hδ hd
      linarith [h_coord0, h1, h2, h3, h4]
  have hab_neg : a * b < 0 := by
    rcases hab_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact mul_neg_of_pos_of_neg ha hb
    · exact mul_neg_of_neg_of_pos ha hb
  have hxp : 0 < x + h := by linarith
  have hyp : 0 < y + h := by linarith
  have hcA_lo : (h - x) / (x + h) ≤ (h - u) / (x + h) :=
    div_le_div_of_nonneg_right (by linarith [hu_le_x]) (le_of_lt hxp)
  have hcA_hi : (h - u) / (x + h) ≤ h / (x + h) :=
    div_le_div_of_nonneg_right (by linarith [hu_pos]) (le_of_lt hxp)
  have hcB_lo : (h - y) / (y + h) ≤ (h - v) / (y + h) :=
    div_le_div_of_nonneg_right (by linarith [hv_le_y]) (le_of_lt hyp)
  have hcB_hi : (h - v) / (y + h) ≤ h / (y + h) :=
    div_le_div_of_nonneg_right (by linarith [hv_pos]) (le_of_lt hyp)
  have hcA_lt1 : (h - u) / (x + h) < 1 := by
    rw [div_lt_one hxp]
    linarith [hx, hu_pos]
  have hcA_gt : -1 < (h - u) / (x + h) := by
    rw [lt_div_iff₀ hxp]
    linarith [hu_le_x, hhpos]
  have hcB_lt1 : (h - v) / (y + h) < 1 := by
    rw [div_lt_one hyp]
    linarith [hy, hv_pos]
  have hcB_gt : -1 < (h - v) / (y + h) := by
    rw [lt_div_iff₀ hyp]
    linarith [hv_le_y, hhpos]
  let φA := Real.arccos ((h - u) / (x + h))
  let φB := Real.arccos ((h - v) / (y + h))
  let lamx := Real.arccos (h / (x + h))
  let lamy := Real.arccos (h / (y + h))
  let μx := Real.arccos ((h - x) / (x + h))
  let μy := Real.arccos ((h - y) / (y + h))
  let S := φA + φB
  let γ := Real.arccos (Real.cos S)
  have hφA_pos : 0 < φA := by dsimp [φA]; exact Real.arccos_pos.mpr hcA_lt1
  have hφA_ltπ : φA < π := by dsimp [φA]; exact Real.arccos_lt_pi.mpr hcA_gt
  have hφB_pos : 0 < φB := by dsimp [φB]; exact Real.arccos_pos.mpr hcB_lt1
  have hφB_ltπ : φB < π := by dsimp [φB]; exact Real.arccos_lt_pi.mpr hcB_gt
  have hlamx_pos : 0 < lamx := by
    dsimp [lamx]
    exact Real.arccos_pos.mpr (by rw [div_lt_one hxp]; linarith)
  have hlamy_pos : 0 < lamy := by
    dsimp [lamy]
    exact Real.arccos_pos.mpr (by rw [div_lt_one hyp]; linarith)
  have hlamx_lt : lamx < π / 2 := by
    dsimp [lamx]
    exact Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hlamy_lt : lamy < π / 2 := by
    dsimp [lamy]
    exact Real.arccos_lt_pi_div_two.mpr (by positivity)
  have hlamφA : lamx ≤ φA := by
    dsimp [lamx, φA]
    exact Real.arccos_le_arccos hcA_hi
  have hlamφB : lamy ≤ φB := by
    dsimp [lamy, φB]
    exact Real.arccos_le_arccos hcB_hi
  have hφAμ : φA ≤ μx := by
    dsimp [φA, μx]
    exact Real.arccos_le_arccos hcA_lo
  have hφBμ : φB ≤ μy := by
    dsimp [φB, μy]
    exact Real.arccos_le_arccos hcB_lo
  have hS0 : 0 < S := by dsimp [S]; linarith
  have hS2π : S < 2 * π := by dsimp [S]; linarith
  have hμx_gt : -1 < (h - x) / (x + h) := by
    rw [lt_div_iff₀ hxp]
    linarith [hhpos]
  have hμx_lt : (h - x) / (x + h) < 1 := by
    rw [div_lt_one hxp]
    linarith [hx]
  have hμy_gt : -1 < (h - y) / (y + h) := by
    rw [lt_div_iff₀ hyp]
    linarith [hhpos]
  have hμy_lt : (h - y) / (y + h) < 1 := by
    rw [div_lt_one hyp]
    linarith [hy]
  have hμx_ltπ : μx < π := by dsimp [μx]; exact Real.arccos_lt_pi.mpr hμx_gt
  have hμy_ltπ : μy < π := by dsimp [μy]; exact Real.arccos_lt_pi.mpr hμy_gt
  have hcosφA : Real.cos φA = (h - u) / (x + h) := by
    dsimp [φA]
    exact Real.cos_arccos (le_of_lt hcA_gt) (le_of_lt hcA_lt1)
  have hcosφB : Real.cos φB = (h - v) / (y + h) := by
    dsimp [φB]
    exact Real.cos_arccos (le_of_lt hcB_gt) (le_of_lt hcB_lt1)
  have hsinA : Real.sin φA = |a| / (x + h) := by
    dsimp [φA]
    exact sin_arccos_ratio_a hx hpos hAPsq
  have hsinB : Real.sin φB = |b| / (y + h) := by
    dsimp [φB]
    exact sin_arccos_ratio_a hy hpos hBPsq
  have hcosγS : Real.cos γ = Real.cos S := by
    dsimp [γ]
    exact Real.cos_arccos (Real.neg_one_le_cos S) (Real.cos_le_one S)
  have hγ0 : 0 ≤ γ := by dsimp [γ]; exact Real.arccos_nonneg _
  have hγπ : γ ≤ π := by dsimp [γ]; exact Real.arccos_le_pi _
  have hcosS : Real.cos S = (h * (x + y + h) - x * y) / ((x + h) * (y + h)) := by
    dsimp [S]
    rw [Real.cos_add, hcosφA, hcosφB, hsinA, hsinB]
    exact cos_sum_formula hx hy hpos hAPsq hBPsq hABsq hab_neg
  have hcosLam : Real.cos (lamx + lamy) =
      (h ^ 2 - Real.sqrt (x * (x + 2 * h)) * Real.sqrt (y * (y + 2 * h))) /
        ((x + h) * (y + h)) := by
    simpa [lamx, lamy] using cos_arccos_sum_lam hx hy hpos
  have hcosMu : Real.cos (μx + μy) =
      ((h - x) * (h - y) - 4 * h * Real.sqrt (x * y)) / ((x + h) * (y + h)) := by
    simpa [μx, μy] using cos_arccos_sum_mu hx hy hpos



  have hlamsum0 : 0 ≤ lamx + lamy := by linarith [hlamx_pos, hlamy_pos]
  have hlamsum_lt_pi : lamx + lamy ≤ π := by linarith [hlamx_lt, hlamy_lt]
  have hcosγ : Real.cos γ = (h * (x + y + h) - x * y) / ((x + h) * (y + h)) := by
    rw [hcosγS, hcosS]
  have hclaim1 : γ < lamx + lamy :=
    claim1_angle hlamx_pos hlamy_pos hγ0 hγπ hcosγ hcosLam hx hy hpos
  have hclaim2 : x * y < h * (Real.sqrt x + Real.sqrt y) ^ 2 →
      γ < 2 * π - (μx + μy) := by
    intro hbig
    exact claim2_angle hx hy hpos hγπ hcosγ hcosMu hμx_ltπ hμy_ltπ hbig
  have hS_low : lamx + lamy ≤ S := by
    dsimp [S]
    exact add_le_add hlamφA hlamφB
  have hS_high : S ≤ μx + μy := by
    dsimp [S]
    exact add_le_add hφAμ hφBμ
  have hS_cases : S = γ ∨ S = 2 * π - γ :=
    eq_or_two_pi_sub_of_cos_eq hS0 hS2π hγ0 hγπ (by rw [hcosγS])
  have hhle : h ≤ x * y / (Real.sqrt x + Real.sqrt y) ^ 2 := by
    by_contra hnot
    have hlt : x * y / (Real.sqrt x + Real.sqrt y) ^ 2 < h := lt_of_not_ge hnot
    have hsum_pos : 0 < (Real.sqrt x + Real.sqrt y) ^ 2 := by positivity
    have hbig : x * y < h * (Real.sqrt x + Real.sqrt y) ^ 2 :=
      (div_lt_iff₀ hsum_pos).mp hlt
    exact step4_contra hclaim1 hS_low hS_cases (hclaim2 hbig) hS_high
  have hfinal := final_ineq hx hy hpos hhle
  simpa [h, x, y] using hfinal

public theorem imo_1989_p4 : statement := by
  intro A B C D P hconv hAB hinside hhpos hAP hBP
  exact p4_core hconv hAB hinside hhpos hAP hBP


end Imo1989P4
