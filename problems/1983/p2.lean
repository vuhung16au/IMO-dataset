/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1983/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1983P2` -> `Imo1983P2`; `public theorem main`
-> `public theorem imo_1983_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

open scoped RealInnerProductSpace

namespace Imo1983P2

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- `X` lies on the circle with center `O` and radius `r`. -/
@[expose] public def onCircle (O : Plane) (r : ℝ) (X : Plane) : Prop :=
  dist O X = r

/-- The line through `P` and `X` is tangent to the circle with center `O` at
`P`: the radius `OP` is perpendicular to the line. -/
@[expose] public def tangentAt (O : Plane) (P X : Plane) : Prop :=
  dot (P - O) (X - P) = 0

/-- `P₁P₂` is a common tangent to the two circles, touching them at `P₁` and
`P₂`. The two contact points are distinct, and the line is tangent to each
circle at its contact point. -/
@[expose] public def commonTangent
    (O₁ O₂ : Plane) (r₁ r₂ : ℝ) (P₁ P₂ : Plane) : Prop :=
  onCircle O₁ r₁ P₁ ∧ onCircle O₂ r₂ P₂ ∧ P₁ ≠ P₂ ∧
    tangentAt O₁ P₁ P₂ ∧ tangentAt O₂ P₂ P₁

/-- The midpoint of the segment `XY`. -/
@[expose] public noncomputable def midpoint (X Y : Plane) : Plane :=
  (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y

/-- The non-oriented angle `∠XVY` in radians, with the vertex `V` as the first
argument. Thus `angleAt A O₁ O₂` is `∠O₁AO₂`, and
`angleAt A M₁ M₂` is `∠M₁AM₂`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- Complete statement of IMO 1983 Problem 2.

Two unequal circles have centers `O₁`, `O₂` and positive radii `r₁`, `r₂`.
The point `A` lies on both circles and there is a second distinct point `B`
of intersection. For the two distinct common tangents `P₁P₂` and `Q₁Q₂`
(touching the first circle at `P₁`, `Q₁` and the second at `P₂`, `Q₂`), with
midpoints `M₁` of `P₁Q₁` and `M₂` of `P₂Q₂`, the claim is
`∠O₁AO₂ = ∠M₁AM₂`. The condition `P₁ ≠ Q₁` says that the two tangents are
distinct; for two intersecting circles there are exactly two common tangents,
so these are the two tangents of the source. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (O₁ O₂ : Plane) (r₁ r₂ : ℝ),
    0 < r₁ → 0 < r₂ → r₁ ≠ r₂ →
    ∀ A : Plane,
      onCircle O₁ r₁ A → onCircle O₂ r₂ A →
      (∃ B : Plane,
        B ≠ A ∧ onCircle O₁ r₁ B ∧ onCircle O₂ r₂ B) →
      ∀ P₁ P₂ Q₁ Q₂ : Plane,
        commonTangent O₁ O₂ r₁ r₂ P₁ P₂ →
        commonTangent O₁ O₂ r₁ r₂ Q₁ Q₂ →
        P₁ ≠ Q₁ →
        angleAt A O₁ O₂ = angleAt A (midpoint P₁ Q₁) (midpoint P₂ Q₂)

private def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by simp [dot]; ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

private lemma inner_eq_dot (u v : Plane) : ⟪u, v⟫ = dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, dotProduct, Fin.sum_univ_two]
  ring

private lemma eq_smul_of_cross_eq_zero {w x : Plane} (hw : w ≠ 0)
    (h : cross w x = 0) : ∃ l : ℝ, x = l • w := by
  by_cases hw0 : w 0 = 0
  · have hw1 : w 1 ≠ 0 := by
      intro hw1
      apply hw
      ext i
      fin_cases i <;> simp [hw0, hw1]
    refine ⟨x 1 / w 1, ?_⟩
    ext i
    fin_cases i
    · have hx0 : x 0 = 0 := by
        unfold cross at h
        rw [hw0] at h
        have := (mul_eq_zero.mp (by linarith : w 1 * x 0 = 0)).resolve_left hw1
        linarith
      simp [hx0, hw0]
    · simp [PiLp.smul_apply]
      field_simp [hw1]
  · refine ⟨x 0 / w 0, ?_⟩
    ext i
    fin_cases i
    · simp [PiLp.smul_apply]
      field_simp [hw0]
    · have hcross : w 0 * x 1 = w 1 * x 0 := by
        unfold cross at h; linarith
      simp [PiLp.smul_apply]
      field_simp [hw0]
      linarith

private lemma cross_eq_zero_of_dot_eq_zero {y w x : Plane}
    (hy : y ≠ 0) (hyw : dot y w = 0) (hyx : dot y x = 0) :
    cross w x = 0 := by
  by_cases hy1 : y 1 = 0
  · have hy0 : y 0 ≠ 0 := by
      intro hy0
      apply hy
      ext i; fin_cases i <;> simp [hy0, hy1]
    have hw0 : w 0 = 0 := by
      unfold dot at hyw; rw [hy1, zero_mul, add_zero] at hyw
      exact (mul_eq_zero.mp hyw).resolve_left hy0
    have hx0 : x 0 = 0 := by
      unfold dot at hyx; rw [hy1, zero_mul, add_zero] at hyx
      exact (mul_eq_zero.mp hyx).resolve_left hy0
    unfold cross; rw [hw0, hx0]; ring
  · have hcross : w 0 * x 1 = w 1 * x 0 := by
      unfold dot at hyw hyx
      have h1 : y 0 * w 0 * x 0 + y 1 * w 1 * x 0 = 0 := by
        linear_combination (x 0) * hyw
      have h2 : y 0 * x 0 * w 0 + y 1 * x 1 * w 0 = 0 := by
        linear_combination (w 0) * hyx
      have h3 : y 1 * (w 1 * x 0 - x 1 * w 0) = 0 := by
        linear_combination h1 - h2
      have h4 : w 1 * x 0 - x 1 * w 0 = 0 := (mul_eq_zero.mp h3).resolve_left hy1
      linarith
    unfold cross; linarith

private lemma eq_or_eq_neg_of_dot_eq_zero {w x y : Plane} (hw : w ≠ 0)
    (hx : dot w x = 0) (hy : dot w y = 0) (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    x = y ∨ x = -y := by
  have hxne : x ≠ 0 := by
    intro h0
    rw [h0] at hx1
    simp at hx1
  have hcross : cross x y = 0 := cross_eq_zero_of_dot_eq_zero hw hx hy
  obtain ⟨l, hl⟩ := eq_smul_of_cross_eq_zero hxne hcross
  have hlnorm : |l| = 1 := by
    have h : ‖y‖ = ‖l • x‖ := by rw [hl]
    rw [norm_smul, Real.norm_eq_abs, hx1] at h
    rw [hy1] at h
    linarith
  have hlsq : l ^ 2 = 1 := by
    rw [← sq_abs, hlnorm]
    norm_num
  have hfac : (l - 1) * (l + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfac with h | h
  · left
    have hl1 : l = 1 := by linarith
    rw [hl, hl1, one_smul]
  · right
    have hlm : l = -1 := by linarith
    rw [hl, hlm, neg_smul, one_smul, neg_neg]

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma dot_smul_left (r : ℝ) (u v : Plane) : dot (r • u) v = r * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (r : ℝ) (u v : Plane) : dot u (r • v) = r * dot u v := by
  simp [dot]; ring

private lemma dot_neg_left (u v : Plane) : dot (-u) v = -dot u v := by
  simp [dot]; ring

private lemma dot_neg_right (u v : Plane) : dot u (-v) = -dot u v := by
  simp [dot]; ring

private lemma eq_smul_of_orthogonal_eq_zero {y w x : Plane} (hy : y ≠ 0) (hw : w ≠ 0)
    (hyw : dot y w = 0) (hyx : dot y x = 0) : ∃ l : ℝ, x = l • w := by
  have hcross : cross w x = 0 := cross_eq_zero_of_dot_eq_zero hy hyw hyx
  exact eq_smul_of_cross_eq_zero hw hcross

private lemma add_eq_of_unit_dot_eq {w n m : Plane} (hw : w ≠ 0)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hneq : n ≠ m)
    {c : ℝ} (hnw : dot n w = c) (hmw : dot m w = c) :
    n + m = (2 * c / ‖w‖ ^ 2) • w := by
  have hdiff : n - m ≠ 0 := sub_ne_zero.mpr hneq
  have hperp_w : dot (n - m) w = 0 := by
    rw [dot_sub_left, hnw, hmw, sub_self]
  have hn2 : dot n n = 1 := by rw [← norm_sq_eq_dot, hn]; norm_num
  have hm2 : dot m m = 1 := by rw [← norm_sq_eq_dot, hm]; norm_num
  have hperp_sum : dot (n - m) (n + m) = 0 := by
    rw [dot_add_right, dot_sub_left, dot_sub_left, dot_comm m n]
    nlinarith
  obtain ⟨l, hl⟩ := eq_smul_of_orthogonal_eq_zero hdiff hw hperp_w hperp_sum
  have hdot : dot (n + m) w = 2 * c := by
    rw [dot_add_left, hnw, hmw]; ring
  rw [hl, dot_smul_left, ← norm_sq_eq_dot] at hdot
  have hw2 : 0 < ‖w‖ ^ 2 := by positivity
  have hlval : l = 2 * c / ‖w‖ ^ 2 := (eq_div_iff (ne_of_gt hw2)).mpr hdot
  rw [hl, hlval]

private lemma norm_sub_eq_of_dist {O X : Plane} {r : ℝ} (h : onCircle O r X) :
    ‖X - O‖ = r := by
  unfold onCircle at h
  rw [dist_eq_norm, norm_sub_rev] at h
  exact h

private lemma unit_smul_sub {O P : Plane} {r : ℝ} (hr : 0 < r) :
    r • ((1 / r) • (P - O)) = P - O := by
  rw [smul_smul, mul_one_div_cancel (ne_of_gt hr), one_smul]

private lemma tangent_normal {O₁ O₂ A : Plane} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA₁ : onCircle O₁ r₁ A) (hA₂ : onCircle O₂ r₂ A)
    {P₁ P₂ : Plane} (h : commonTangent O₁ O₂ r₁ r₂ P₁ P₂) :
    ∃ n : Plane, ‖n‖ = 1 ∧ dot n (O₂ - O₁) = r₁ - r₂ ∧
      P₁ = O₁ + r₁ • n ∧ P₂ = O₂ + r₂ • n := by
  obtain ⟨hP₁c, hP₂c, hP₁₂, ht₁, ht₂⟩ := h
  have hP₁n : ‖P₁ - O₁‖ = r₁ := norm_sub_eq_of_dist hP₁c
  have hP₂n : ‖P₂ - O₂‖ = r₂ := norm_sub_eq_of_dist hP₂c
  let n₁ : Plane := (1 / r₁) • (P₁ - O₁)
  let n₂ : Plane := (1 / r₂) • (P₂ - O₂)
  have hn₁ : ‖n₁‖ = 1 := by
    dsimp [n₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr₁), hP₁n]
    field_simp
  have hn₂ : ‖n₂‖ = 1 := by
    dsimp [n₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr₂), hP₂n]
    field_simp
  have hperp₁ : dot n₁ (P₂ - P₁) = 0 := by
    dsimp [n₁]
    rw [dot_smul_left, ht₁, mul_zero]
  have hperp₂ : dot n₂ (P₂ - P₁) = 0 := by
    have hneg : P₂ - P₁ = -(P₁ - P₂) := by module
    dsimp [n₂]
    rw [hneg, dot_smul_left, dot_neg_right, ht₂, neg_zero, mul_zero]
  have hw12 : P₂ - P₁ ≠ 0 := sub_ne_zero.mpr hP₁₂.symm
  have h1' : dot (P₂ - P₁) n₁ = 0 := by rw [dot_comm]; exact hperp₁
  have h2' : dot (P₂ - P₁) n₂ = 0 := by rw [dot_comm]; exact hperp₂
  have hcases : n₁ = n₂ ∨ n₁ = -n₂ :=
    eq_or_eq_neg_of_dot_eq_zero hw12 h1' h2' hn₁ hn₂
  have hP₁eq : P₁ = O₁ + r₁ • n₁ := by
    dsimp [n₁]
    rw [unit_smul_sub hr₁]
    module
  have hP₂eq : P₂ = O₂ + r₂ • n₂ := by
    dsimp [n₂]
    rw [unit_smul_sub hr₂]
    module
  rcases hcases with hpos | hneg
  · refine ⟨n₁, hn₁, ?_, hP₁eq, ?_⟩
    · have hdiff : P₂ - P₁ = (O₂ - O₁) + (r₂ - r₁) • n₁ := by
        rw [hP₂eq, hP₁eq, hpos]
        module
      have h0 : dot n₁ (P₂ - P₁) = 0 := hperp₁
      rw [hdiff, dot_add_right, dot_smul_right, ← norm_sq_eq_dot, hn₁] at h0
      linarith
    · rw [hP₂eq, hpos]
  · exfalso
    have hn₂eq : n₂ = -n₁ := by rw [hneg]; simp
    have hP₂eq' : P₂ = O₂ - r₂ • n₁ := by
      rw [hP₂eq, hn₂eq, smul_neg]
      module
    have hdiff : P₂ - P₁ = (O₂ - O₁) - (r₁ + r₂) • n₁ := by
      rw [hP₂eq', hP₁eq]
      module
    have h0 : dot n₁ (P₂ - P₁) = 0 := hperp₁
    rw [hdiff, dot_sub_right, dot_smul_right, ← norm_sq_eq_dot, hn₁] at h0
    have hdotw : dot n₁ (O₂ - O₁) = r₁ + r₂ := by linarith
    have hAle : ‖O₂ - O₁‖ ≤ r₁ + r₂ := by
      have htri : ‖O₂ - O₁‖ ≤ ‖A - O₁‖ + ‖O₂ - A‖ := by
        have h := dist_triangle O₁ A O₂
        simpa [dist_eq_norm, norm_sub_rev] using h
      have hA₁n : ‖A - O₁‖ = r₁ := norm_sub_eq_of_dist hA₁
      have hA₂n : ‖O₂ - A‖ = r₂ := by
        rw [norm_sub_rev]
        exact norm_sub_eq_of_dist hA₂
      rw [hA₁n, hA₂n] at htri
      exact htri
    have hcauchy : |dot n₁ (O₂ - O₁)| ≤ ‖O₂ - O₁‖ := by
      have h := abs_real_inner_le_norm n₁ (O₂ - O₁)
      simpa [inner_eq_dot, hn₁] using h
    have hd : ‖O₂ - O₁‖ = r₁ + r₂ := by
      have hsumpos : 0 < r₁ + r₂ := by linarith
      rw [hdotw, abs_of_pos hsumpos] at hcauchy
      linarith
    have hinner_eq : ⟪n₁, O₂ - O₁⟫ = ‖n₁‖ * ‖O₂ - O₁‖ := by
      rw [inner_eq_dot, hdotw, hd, hn₁, one_mul]
    have hEq := (inner_eq_norm_mul_iff_real).mp hinner_eq
    rw [hd, hn₁, one_smul] at hEq
    have hn1val : n₁ = (1 / (r₁ + r₂)) • (O₂ - O₁) := by
      have hsumne : r₁ + r₂ ≠ 0 := by linarith
      calc n₁ = (1 / (r₁ + r₂)) • ((r₁ + r₂) • n₁) := by
            rw [smul_smul, one_div_mul_cancel hsumne, one_smul]
        _ = (1 / (r₁ + r₂)) • (O₂ - O₁) := by rw [hEq]
    have hP1val : P₁ = O₁ + (r₁ / (r₁ + r₂)) • (O₂ - O₁) := by
      rw [hP₁eq, hn1val, smul_smul]
      congr 1
      congr 1
      field_simp
    have hP2val : P₂ = O₁ + (r₁ / (r₁ + r₂)) • (O₂ - O₁) := by
      rw [hP₂eq', hn1val, smul_smul]
      have hO2 : O₂ = O₁ + (O₂ - O₁) := by module
      rw [hO2]
      have hcoef : (1 : ℝ) - r₂ * (1 / (r₁ + r₂)) = r₁ / (r₁ + r₂) := by
        field_simp
        ring
      rw [← hcoef]
      module
    exact absurd (hP1val.trans hP2val.symm) hP₁₂


private lemma dot_pw_self (p w : Plane) (a b : ℝ) :
    dot (p + a • w) (p + b • w) =
      dot p p + (a + b) * dot p w + (a * b) * dot w w := by
  rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_left,
    dot_smul_right, dot_smul_right, dot_comm w p]
  ring

public theorem imo_1983_p2 : statement := by
  intro O₁ O₂ r₁ r₂ hr₁ hr₂ hrne A hA₁ hA₂ hB P₁ P₂ Q₁ Q₂ hP hQ hP₁Q₁
  let w : Plane := O₂ - O₁
  let d : ℝ := ‖w‖
  -- normals of the two common tangents
  obtain ⟨n, hn, hnw, hP₁n, hP₂n⟩ := tangent_normal hr₁ hr₂ hA₁ hA₂ hP
  obtain ⟨m, hm, hmw, hQ₁m, hQ₂m⟩ := tangent_normal hr₁ hr₂ hA₁ hA₂ hQ
  -- w is nonzero
  have hwne : w ≠ 0 := by
    intro hw0
    have hO : O₁ = O₂ := (sub_eq_zero.mp hw0).symm
    have h1 : dist O₁ A = r₁ := hA₁
    have h2 : dist O₁ A = r₂ := by rw [hO]; exact hA₂
    exact hrne (by linarith)
  have hdpos : 0 < d := by dsimp [d]; exact norm_pos_iff.mpr hwne
  -- the two tangent normals are distinct
  have hnm_ne : n ≠ m := by
    intro hnm
    have : P₁ = Q₁ := by rw [hP₁n, hQ₁m, hnm]
    exact hP₁Q₁ this
  -- sum of the two normals
  have hnm : n + m = (2 * (r₁ - r₂) / ‖w‖ ^ 2) • w :=
    add_eq_of_unit_dot_eq hwne hn hm hnm_ne hnw hmw
  have hw2 : ‖w‖ ^ 2 = d ^ 2 := by dsimp [d]
  -- h² := d² - (r₁-r₂)² is positive
  have hhpos : 0 < d ^ 2 - (r₁ - r₂) ^ 2 := by
    have hle : ‖n + m‖ ≤ 2 := by
      calc ‖n + m‖ ≤ ‖n‖ + ‖m‖ := norm_add_le n m
        _ = 2 := by rw [hn, hm]; norm_num
    have hsqle : ‖n + m‖ ^ 2 ≤ 4 := by
      have hnn : 0 ≤ ‖n + m‖ := norm_nonneg _
      nlinarith
    have hsqeq : ‖n + m‖ ^ 2 = 4 * (r₁ - r₂) ^ 2 / d ^ 2 := by
      rw [norm_sq_eq_dot, hnm, dot_smul_left, dot_smul_right]
      rw [← norm_sq_eq_dot, hw2]
      have hdne : d ≠ 0 := ne_of_gt hdpos
      field_simp [hdne]
      ring
    have hle2 : 4 * (r₁ - r₂) ^ 2 / d ^ 2 ≤ 4 := by rw [← hsqeq]; exact hsqle
    have hlt : (r₁ - r₂) ^ 2 < d ^ 2 := by
      have hd2pos : 0 < d ^ 2 := by positivity
      have : 4 * (r₁ - r₂) ^ 2 ≤ 4 * d ^ 2 := by
        have := (div_le_iff₀ hd2pos).mp hle2
        linarith
      have hne : (r₁ - r₂) ^ 2 ≠ d ^ 2 := by
        intro heq
        have hnormeq : ‖n + m‖ = 2 := by
          have : ‖n + m‖ ^ 2 = 4 := by rw [hsqeq, heq]; field_simp
          have hnn : 0 ≤ ‖n + m‖ := norm_nonneg _
          nlinarith
        have htri : ‖n + m‖ = ‖n‖ + ‖m‖ := by rw [hnormeq, hn, hm]; norm_num
        have hEq := (norm_add_eq_iff_real).mp htri
        rw [hn, hm, one_smul, one_smul] at hEq
        exact hnm_ne hEq
      have hle' : (r₁ - r₂) ^ 2 ≤ d ^ 2 := by nlinarith
      exact lt_of_le_of_ne hle' hne
    linarith
  let p : Plane := O₁ - A
  let q : Plane := O₂ - A
  let k1 : ℝ := r₁ * (r₁ - r₂) / d ^ 2
  let k2 : ℝ := r₂ * (r₁ - r₂) / d ^ 2
  have hpnorm : ‖p‖ = r₁ := by
    have h := hA₁
    unfold onCircle at h
    rw [dist_eq_norm] at h
    exact h
  have hqnorm : ‖q‖ = r₂ := by
    have h := hA₂
    unfold onCircle at h
    rw [dist_eq_norm] at h
    exact h
  have dp : dot p p = r₁ ^ 2 := by
    rw [← norm_sq_eq_dot, hpnorm]
  have dq : dot q q = r₂ ^ 2 := by
    rw [← norm_sq_eq_dot, hqnorm]
  have dw : dot w w = d ^ 2 := by
    dsimp [d]
    rw [norm_sq_eq_dot]
  have hqw : q = p + w := by dsimp [p, q, w]; module
  have hrel : dot q q = dot p p + 2 * dot p w + dot w w := by
    rw [hqw, dot_add_left, dot_add_right, dot_add_right, dot_comm w p]
    ring
  have dpw : dot p w = (r₂ ^ 2 - r₁ ^ 2 - d ^ 2) / 2 := by
    rw [dp, dq, dw] at hrel
    linarith
  have hpq : dot p q = (r₁ ^ 2 + r₂ ^ 2 - d ^ 2) / 2 := by
    rw [hqw, dot_add_right, dp, dpw]
    ring
  -- midpoint formulas
  have hM₁ : midpoint P₁ Q₁ = O₁ + k1 • w := by
    dsimp [midpoint, k1]
    rw [hP₁n, hQ₁m]
    have hsum : (1 / 2 : ℝ) • (O₁ + r₁ • n) + (1 / 2 : ℝ) • (O₁ + r₁ • m) =
        O₁ + (r₁ / 2) • (n + m) := by module
    rw [hsum, hnm, hw2, smul_smul]
    congr 1
    field_simp [ne_of_gt hdpos]
  have hM₂ : midpoint P₂ Q₂ = O₂ + k2 • w := by
    dsimp [midpoint, k2]
    rw [hP₂n, hQ₂m]
    have hsum : (1 / 2 : ℝ) • (O₂ + r₂ • n) + (1 / 2 : ℝ) • (O₂ + r₂ • m) =
        O₂ + (r₂ / 2) • (n + m) := by module
    rw [hsum, hnm, hw2, smul_smul]
    congr 1
    field_simp [ne_of_gt hdpos]
  have hY1 : midpoint P₁ Q₁ - A = p + k1 • w := by
    rw [hM₁]
    dsimp [p]
    module
  have hq' : O₂ - A = p + w := by dsimp [p, q, w]; module
  have hY2 : midpoint P₂ Q₂ - A = p + (1 + k2) • w := by
    rw [hM₂]
    have h1 : (O₂ + k2 • w) - A = (O₂ - A) + k2 • w := by module
    rw [h1, hq', add_smul, one_smul]
    module
  -- squared norms and inner product of the midpoint vectors
  have hY1sq : dot (midpoint P₁ Q₁ - A) (midpoint P₁ Q₁ - A) =
      r₁ * r₂ * (d ^ 2 - (r₁ - r₂) ^ 2) / d ^ 2 := by
    rw [hY1, dot_pw_self, dp, dpw, dw]
    dsimp [k1]
    field_simp [ne_of_gt hdpos]
    ring
  have hY2sq : dot (midpoint P₂ Q₂ - A) (midpoint P₂ Q₂ - A) =
      r₁ * r₂ * (d ^ 2 - (r₁ - r₂) ^ 2) / d ^ 2 := by
    rw [hY2, dot_pw_self, dp, dpw, dw]
    dsimp [k2]
    field_simp [ne_of_gt hdpos]
    ring
  have hYdot : dot (midpoint P₁ Q₁ - A) (midpoint P₂ Q₂ - A) =
      r₁ * r₂ * (d ^ 2 - (r₁ - r₂) ^ 2) / d ^ 2 -
        (d ^ 2 - (r₁ - r₂) ^ 2) ^ 2 / (2 * d ^ 2) := by
    rw [hY1, hY2, dot_pw_self, dp, dpw, dw]
    dsimp [k1, k2]
    field_simp [ne_of_gt hdpos]
    ring
  have hYnorm : ‖midpoint P₁ Q₁ - A‖ = ‖midpoint P₂ Q₂ - A‖ := by
    have hsq : ‖midpoint P₁ Q₁ - A‖ ^ 2 = ‖midpoint P₂ Q₂ - A‖ ^ 2 := by
      rw [norm_sq_eq_dot, norm_sq_eq_dot, hY1sq, hY2sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hprod : ‖midpoint P₁ Q₁ - A‖ * ‖midpoint P₂ Q₂ - A‖ =
      dot (midpoint P₁ Q₁ - A) (midpoint P₁ Q₁ - A) := by
    rw [hYnorm, ← sq, norm_sq_eq_dot, hY2sq, hY1sq]
  unfold angleAt
  have hcos : Real.cos (InnerProductGeometry.angle (O₁ - A) (O₂ - A)) =
      Real.cos (InnerProductGeometry.angle (midpoint P₁ Q₁ - A) (midpoint P₂ Q₂ - A)) := by
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    rw [inner_eq_dot, inner_eq_dot, hpnorm, hqnorm, hprod, hpq, hY1sq, hYdot]
    have h1ne : r₁ ≠ 0 := ne_of_gt hr₁
    have h2ne : r₂ ≠ 0 := ne_of_gt hr₂
    have hdne : d ≠ 0 := ne_of_gt hdpos
    have hhne : d ^ 2 - (r₁ - r₂) ^ 2 ≠ 0 := ne_of_gt hhpos
    field_simp [h1ne, h2ne, hdne, hhne]
    ring
  have hxmem : InnerProductGeometry.angle (O₁ - A) (O₂ - A) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hymem : InnerProductGeometry.angle (midpoint P₁ Q₁ - A) (midpoint P₂ Q₂ - A) ∈
      Set.Icc (0 : ℝ) Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  exact Real.injOn_cos hxmem hymem hcos




end Imo1983P2
