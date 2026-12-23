/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2021/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2021P4` -> `Imo2021P4`; `public theorem main`
-> `public theorem imo_2021_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Imo2021P4

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Three points are non-collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `P` lies on the closed segment `AB`. -/
@[expose] public noncomputable def onSegment (A B P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = (1 - t) • A + t • B

/-- `X` lies on the ray from `B` through `A`, strictly beyond `A`:
`X = B + t (A - B)` with `t > 1`. -/
@[expose] public noncomputable def beyond (A B X : Plane) : Prop :=
  ∃ t : ℝ, 1 < t ∧ X = B + t • (A - B)

/-- The four sides of `ABCD`, in cyclic order, turn strictly in the same
direction. This is the usual strict convexity condition for a convex
quadrilateral named in cyclic order; both orientations are allowed. -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  let s1 := cross (B - A) (C - B)
  let s2 := cross (C - B) (D - C)
  let s3 := cross (D - C) (A - D)
  let s4 := cross (A - D) (B - A)
  (0 < s1 ∧ 0 < s2 ∧ 0 < s3 ∧ 0 < s4) ∨
    (s1 < 0 ∧ s2 < 0 ∧ s3 < 0 ∧ s4 < 0)

/-- The segment `AB` is tangent to the circle with centre `I` and radius `r`:
there is a point `P` on the segment with `IP = r` and `IP ⟂ AB`. -/
@[expose] public noncomputable def tangentSegment (I : Plane) (r : ℝ)
    (A B : Plane) : Prop :=
  ∃ P : Plane, onSegment A B P ∧ dist I P = r ∧ dot (B - A) (P - I) = 0

/-- `O` is the centre of a circle of radius `R` through `A`, `I`, and `C`.
The non-collinearity clause says that `AIC` is a genuine triangle. -/
@[expose] public noncomputable def isCircumcircle (O : Plane) (R : ℝ)
    (A I C : Plane) : Prop :=
  0 < R ∧ noncollinear A I C ∧
    dist O A = R ∧ dist O I = R ∧ dist O C = R

/-- Complete statement of IMO 2021 Problem 4.

`I` is the centre and `r > 0` the radius of `Γ`. The quadrilateral `ABCD` is
strictly convex in the given cyclic order, and each of its four sides is a
tangent segment to `Γ`; `tangentSegment` includes the condition that the
contact point lies on the segment. `O` and `R` describe the circumcircle `Ω`
of the non-degenerate triangle `AIC`. The points `X`, `Z`, `Y`, and `T` lie
on the specified rays beyond `A`, `C`, `D`, and `D`, respectively, and on `Ω`.
For each of these rays the point on `Ω` other than the already-known vertex is
unique. The conclusion is the equality of the four-term length sums
`AD + DT + TX + XA = CD + DY + YZ + ZC`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (I : Plane) (r : ℝ), 0 < r →
  ∀ (A B C D O : Plane) (R : ℝ),
    convexQuadrilateral A B C D →
    tangentSegment I r A B →
    tangentSegment I r B C →
    tangentSegment I r C D →
    tangentSegment I r D A →
    isCircumcircle O R A I C →
  ∀ (X Y Z T : Plane),
    beyond A B X →
    dist O X = R →
    beyond C B Z →
    dist O Z = R →
    beyond D A Y →
    dist O Y = R →
    beyond D C T →
    dist O T = R →
    dist A D + dist D T + dist T X + dist X A =
      dist C D + dist D Y + dist Y Z + dist Z C

/-! ### Proof helpers -/

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dot, Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma dist_sq_eq_dot (u v : Plane) : dist u v ^ 2 = dot (u - v) (u - v) := by
  rw [dist_eq_norm, norm_sq_eq_dot]

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp only [dot]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, PiLp.add_apply]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, PiLp.add_apply]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_sub_self (u v : Plane) :
    dot (u - v) (u - v) = dot u u - 2 * dot u v + dot v v := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u]; ring

private lemma dot_neg_right (u v : Plane) : dot u (-v) = -dot u v := by
  simp only [dot, PiLp.neg_apply]; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_self_nonneg (u : Plane) : 0 ≤ dot u u := by
  simp only [dot]; nlinarith

private lemma dot_self_eq_zero (u : Plane) : dot u u = 0 ↔ u = 0 := by
  rw [← norm_sq_eq_dot, sq_eq_zero_iff, norm_eq_zero]

private lemma cross_ne_zero_left {u v : Plane} (h : cross u v ≠ 0) : u ≠ 0 := by
  intro hu; apply h; simp [cross, hu]

private lemma cross_ne_zero_right {u v : Plane} (h : cross u v ≠ 0) : v ≠ 0 := by
  intro hv; apply h; simp [cross, hv]

private lemma ortho_2d {u v w : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : dot u v = 0) (huw : dot u w = 0) : ∃ c : ℝ, w = c • v := by
  have hdu : dot u u ≠ 0 := by rwa [ne_eq, dot_self_eq_zero]
  have hdv : dot v v ≠ 0 := by rwa [ne_eq, dot_self_eq_zero]
  have hcr : cross v w = 0 := by
    have h0 : u 0 * cross v w = 0 := by
      simp only [cross, dot] at *
      linear_combination w 1 * huv - v 1 * huw
    have h1 : u 1 * cross v w = 0 := by
      simp only [cross, dot] at *
      linear_combination -w 0 * huv + v 0 * huw
    have htot : dot u u * cross v w = 0 := by
      simp only [dot]
      linear_combination u 0 * h0 + u 1 * h1
    exact (mul_eq_zero.mp htot).resolve_left hdu
  refine ⟨dot v w / dot v v, ?_⟩
  have hdv' : dot v v ≠ 0 := by rwa [ne_eq, dot_self_eq_zero]
  have h0 : w 0 = (dot v w / dot v v) * v 0 := by
    rw [div_mul_eq_mul_div, eq_div_iff hdv']
    simp only [dot, cross] at hcr ⊢
    linear_combination -v 1 * hcr
  have h1 : w 1 = (dot v w / dot v v) * v 1 := by
    rw [div_mul_eq_mul_div, eq_div_iff hdv']
    simp only [dot, cross] at hcr ⊢
    linear_combination v 0 * hcr
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma unit_sum_dot_pos {e1 e2 : Plane} (h1 : dot e1 e1 = 1) (h2 : dot e2 e2 = 1)
    (hc : cross e1 e2 ≠ 0) : 0 < 1 + dot e1 e2 := by
  have hnn : 0 ≤ dot (e1 + e2) (e1 + e2) := dot_self_nonneg _
  have hsum : dot (e1 + e2) (e1 + e2) = 2 * (1 + dot e1 e2) := by
    rw [dot_add_left, dot_add_right, dot_add_right, h1, h2, dot_comm e2 e1]; ring
  have hpos : 0 ≤ 1 + dot e1 e2 := by linarith
  have hne : 1 + dot e1 e2 ≠ 0 := by
    intro h0
    have hz : dot (e1 + e2) (e1 + e2) = 0 := by rw [hsum, h0]; ring
    rw [dot_self_eq_zero] at hz
    have heq : e2 = -e1 := eq_neg_of_add_eq_zero_right hz
    apply hc
    rw [heq]
    simp only [cross, PiLp.neg_apply]; ring
  exact lt_of_le_of_ne hpos (Ne.symm hne)

private lemma onSegment_symm {A B P : Plane} (h : onSegment A B P) : onSegment B A P := by
  rcases h with ⟨t, ht0, ht1, rfl⟩
  refine ⟨1 - t, by linarith, by linarith, ?_⟩
  module

private lemma dist_onSegment {A B P : Plane} (h : onSegment A B P) :
    dist A P + dist P B = dist A B := by
  rcases h with ⟨t, ht0, ht1, rfl⟩
  have h1 : (1 - t) • A + t • B - A = t • (B - A) := by module
  have h2 : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
  rw [dist_comm A _, dist_eq_norm, h1, dist_comm _ B, dist_eq_norm, h2,
      dist_comm A B, dist_eq_norm, norm_smul, norm_smul,
      Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith)]
  ring

private lemma dist_beyond_onSegment {A B P X : Plane} (hx : beyond A B X)
    (hp : onSegment A B P) : dist X P = dist X A + dist A P := by
  rcases hx with ⟨t, ht1, rfl⟩
  rcases hp with ⟨s, hs0, hs1, rfl⟩
  have h1 : B + t • (A - B) - ((1 - s) • A + s • B) = (t - 1 + s) • (A - B) := by module
  have h2 : B + t • (A - B) - A = (t - 1) • (A - B) := by module
  have h3 : (1 - s) • A + s • B - A = (-s) • (A - B) := by module
  rw [dist_eq_norm, h1, dist_eq_norm, h2, dist_comm A _, dist_eq_norm, h3,
      norm_smul, norm_smul, norm_smul,
      Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonneg (by linarith),
      Real.norm_of_nonpos (by linarith)]
  ring

private lemma beyond_ne_of_noncollinear {A B D X Y : Plane}
    (hc : cross (B - A) (D - A) ≠ 0) (hx : beyond A B X) (hy : beyond D A Y) : X ≠ Y := by
  intro hxy
  rcases hx with ⟨t, ht1, rfl⟩
  rcases hy with ⟨s, hs1, hY⟩
  have heq : (t - 1) • (A - B) = s • (D - A) := by
    have : B + t • (A - B) - A = Y - A := by rw [hxy]
    rw [hY] at this
    calc (t - 1) • (A - B) = B + t • (A - B) - A := by module
      _ = A + s • (D - A) - A := this
      _ = s • (D - A) := by module
  apply hc
  have hcr : cross ((t - 1) • (A - B)) (D - A) = 0 := by
    rw [heq]
    simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
  have hcr' : -(t - 1) * cross (B - A) (D - A) = 0 := by
    rw [← hcr]
    simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have ht0 : -(t - 1) ≠ 0 := by linarith
  exact (mul_eq_zero.mp hcr').resolve_left ht0

private lemma tangent_leg_eq {A B D I P S : Plane} {r : ℝ}
    (hr : 0 < r) (hc : cross (B - A) (D - A) ≠ 0)
    (hp_seg : onSegment A B P) (hp_dist : dist I P = r) (hp_orth : dot (B - A) (P - I) = 0)
    (hs_seg : onSegment D A S) (hs_dist : dist I S = r) (hs_orth : dot (A - D) (S - I) = 0) :
    dist A P = dist A S ∧ 0 < dist A P := by
  rcases hp_seg with ⟨tp, _, _, rfl⟩
  rcases hs_seg with ⟨ts, _, _, rfl⟩
  set P := (1 - tp) • A + tp • B
  set S := (1 - ts) • D + ts • A
  have hPA : P - A = tp • (B - A) := by dsimp [P]; module
  have hSA : S - A = (1 - ts) • (D - A) := by dsimp [S]; module
  have hP_orth : dot (A - P) (P - I) = 0 := by
    have : A - P = (-tp) • (B - A) := by rw [← neg_sub, hPA]; module
    rw [this, dot_smul_left]
    dsimp [P] at hp_orth
    rw [hp_orth, mul_zero]
  have hS_orth : dot (A - S) (S - I) = 0 := by
    have : A - S = (1 - ts) • (A - D) := by rw [← neg_sub, hSA]; module
    rw [this, dot_smul_left]
    dsimp [S] at hs_orth
    rw [hs_orth, mul_zero]
  have hAI_P : dist A I ^ 2 = dist A P ^ 2 + r ^ 2 := by
    rw [dist_sq_eq_dot A I, dist_sq_eq_dot A P, ← hp_dist, dist_sq_eq_dot I P]
    have hsplit : A - I = (A - P) + (P - I) := by module
    have hIP : dot (I - P) (I - P) = dot (P - I) (P - I) := by
      have : I - P = -(P - I) := by module
      simp only [this, dot, PiLp.neg_apply]; ring
    rw [hsplit, dot_add_left, dot_add_right, dot_add_right, hP_orth, dot_comm (P - I) (A - P),
        hP_orth, hIP]
    ring
  have hAI_S : dist A I ^ 2 = dist A S ^ 2 + r ^ 2 := by
    rw [dist_sq_eq_dot A I, dist_sq_eq_dot A S, ← hs_dist, dist_sq_eq_dot I S]
    have hsplit : A - I = (A - S) + (S - I) := by module
    have hIS : dot (I - S) (I - S) = dot (S - I) (S - I) := by
      have : I - S = -(S - I) := by module
      simp only [this, dot, PiLp.neg_apply]; ring
    rw [hsplit, dot_add_left, dot_add_right, dot_add_right, hS_orth, dot_comm (S - I) (A - S),
        hS_orth, hIS]
    ring
  have hsq : dist A P ^ 2 = dist A S ^ 2 := by linarith
  have heq : dist A P = dist A S := by
    have h1 : 0 ≤ dist A P := dist_nonneg
    have h2 : 0 ≤ dist A S := dist_nonneg
    nlinarith
  refine ⟨heq, ?_⟩
  by_contra hle
  have h0 : dist A P = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
  have hS0 : dist A S = 0 := heq ▸ h0
  have hPA0 : P = A := (dist_eq_zero.mp h0).symm
  have hSA0 : S = A := (dist_eq_zero.mp hS0).symm
  have hIA_ne : A - I ≠ 0 := by
    intro hAI0
    have : dist I A = 0 := by rw [dist_comm, dist_eq_norm, hAI0, norm_zero]
    rw [← hPA0, hp_dist] at this
    linarith
  have hBA_orth : dot (A - I) (B - A) = 0 := by
    rw [dot_comm]
    rwa [hPA0] at hp_orth
  have hDA_orth : dot (A - I) (D - A) = 0 := by
    have : D - A = -(A - D) := by module
    rw [this, dot_neg_right, dot_comm (A - I) (A - D)]
    rw [hSA0] at hs_orth
    rw [hs_orth, neg_zero]
  obtain ⟨c, hc_eq⟩ := ortho_2d hIA_ne (cross_ne_zero_left hc) hBA_orth hDA_orth
  apply hc
  rw [hc_eq]
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dist_I_eq_aux {A I X Y O e1 e2 : Plane} {R α β c : ℝ}
    (he1 : dot e1 e1 = 1) (he2 : dot e2 e2 = 1)
    (hα : 0 < α) (hβ : 0 < β) (hc_ne : c ≠ 0)
    (hXA : X - A = (-α) • e1) (hYA : Y - A = β • e2) (hc_IA : I - A = c • (e1 + e2))
    (hOA : dist O A = R) (hOI : dist O I = R) (hOX : dist O X = R) (hOY : dist O Y = R) :
    dist I X = dist I Y := by
  let v : Plane := O - A
  have hv_norm : dot v v = R ^ 2 := by
    change dot (O - A) (O - A) = R ^ 2
    rw [← dist_sq_eq_dot, hOA]
  have hX_v : dot (X - A) (X - A) = 2 * dot (X - A) v := by
    have hsq : dot (X - A - v) (X - A - v) = R ^ 2 := by
      have : X - A - v = X - O := by change X - A - (O - A) = X - O; module
      rw [this, ← dist_sq_eq_dot, dist_comm, hOX]
    rw [dot_sub_self (X - A) v, hv_norm] at hsq
    linarith only [hsq]
  have hY_v : dot (Y - A) (Y - A) = 2 * dot (Y - A) v := by
    have hsq : dot (Y - A - v) (Y - A - v) = R ^ 2 := by
      have : Y - A - v = Y - O := by change Y - A - (O - A) = Y - O; module
      rw [this, ← dist_sq_eq_dot, dist_comm, hOY]
    rw [dot_sub_self (Y - A) v, hv_norm] at hsq
    linarith only [hsq]
  have hI_v : dot (I - A) (I - A) = 2 * dot (I - A) v := by
    have hsq : dot (I - A - v) (I - A - v) = R ^ 2 := by
      have : I - A - v = I - O := by change I - A - (O - A) = I - O; module
      rw [this, ← dist_sq_eq_dot, dist_comm, hOI]
    rw [dot_sub_self (I - A) v, hv_norm] at hsq
    linarith only [hsq]
  have hα_v : α = -2 * dot e1 v := by
    have h1 : dot (X - A) (X - A) = α ^ 2 := by
      rw [hXA, dot_smul_left, dot_smul_right, he1]; ring
    have h2 : dot (X - A) v = -α * dot e1 v := by
      rw [hXA, dot_smul_left]
    rw [h1, h2] at hX_v
    have hmul : α * (α + 2 * dot e1 v) = 0 := by linarith only [hX_v]
    have h0 := (mul_eq_zero.mp hmul).resolve_left hα.ne'
    linarith only [h0]
  have hβ_v : β = 2 * dot e2 v := by
    have h1 : dot (Y - A) (Y - A) = β ^ 2 := by
      rw [hYA, dot_smul_left, dot_smul_right, he2]; ring
    have h2 : dot (Y - A) v = β * dot e2 v := by
      rw [hYA, dot_smul_left]
    rw [h1, h2] at hY_v
    have hmul : β * (β - 2 * dot e2 v) = 0 := by linarith only [hY_v]
    have h0 := (mul_eq_zero.mp hmul).resolve_left hβ.ne'
    linarith only [h0]
  have hsum_dot : dot (e1 + e2) (e1 + e2) = 2 * (1 + dot e1 e2) := by
    rw [dot_add_left, dot_add_right, dot_add_right, he1, he2, dot_comm e2 e1]; ring
  have hc_eq : 2 * c * (1 + dot e1 e2) = β - α := by
    have h1 : dot (I - A) (I - A) = 2 * c ^ 2 * (1 + dot e1 e2) := by
      rw [hc_IA, dot_smul_left, dot_smul_right, hsum_dot]; ring
    have h2 : dot (I - A) v = c * (dot e1 v + dot e2 v) := by
      rw [hc_IA, dot_smul_left, dot_add_left]
    rw [h1, h2] at hI_v
    have hmul : c * (2 * c * (1 + dot e1 e2) - (β - α)) = 0 := by
      linear_combination hI_v + c * hα_v - c * hβ_v
    have h0 := (mul_eq_zero.mp hmul).resolve_left hc_ne
    linarith only [h0]
  have hIX_sq : dist I X ^ 2 =
      α ^ 2 + 2 * α * c * (1 + dot e1 e2) + dot (I - A) (I - A) := by
    rw [dist_comm, dist_sq_eq_dot]
    have hsplit : X - I = (X - A) - (I - A) := by module
    rw [hsplit, dot_sub_self]
    have h1 : dot (X - A) (X - A) = α ^ 2 := by
      rw [hXA, dot_smul_left, dot_smul_right, he1]; ring
    have h2 : dot (X - A) (I - A) = -α * c * (1 + dot e1 e2) := by
      rw [hXA, hc_IA, dot_smul_left, dot_smul_right, dot_add_right, he1]; ring
    rw [h1, h2]; ring
  have hIY_sq : dist I Y ^ 2 =
      β ^ 2 - 2 * β * c * (1 + dot e1 e2) + dot (I - A) (I - A) := by
    rw [dist_comm, dist_sq_eq_dot]
    have hsplit : Y - I = (Y - A) - (I - A) := by module
    rw [hsplit, dot_sub_self]
    have h1 : dot (Y - A) (Y - A) = β ^ 2 := by
      rw [hYA, dot_smul_left, dot_smul_right, he2]; ring
    have h2 : dot (Y - A) (I - A) = β * c * (1 + dot e1 e2) := by
      rw [hYA, hc_IA, dot_smul_left, dot_smul_right, dot_add_right, he2, dot_comm e2 e1]; ring
    rw [h1, h2]; ring
  have hsq_eq : dist I X ^ 2 = dist I Y ^ 2 := by
    rw [hIX_sq, hIY_sq]
    linear_combination (α + β) * hc_eq
  have h1 : 0 ≤ dist I X := dist_nonneg
  have h2 : 0 ≤ dist I Y := dist_nonneg
  nlinarith only [hsq_eq, h1, h2]

private lemma dist_I_eq {A B D I O P S X Y : Plane} {r R : ℝ}
    (hr : 0 < r) (hc : cross (B - A) (D - A) ≠ 0)
    (hp_seg : onSegment A B P) (hp_dist : dist I P = r) (hp_orth : dot (B - A) (P - I) = 0)
    (hs_seg : onSegment D A S) (hs_dist : dist I S = r) (hs_orth : dot (A - D) (S - I) = 0)
    (hOA : dist O A = R) (hOI : dist O I = R) (hOX : dist O X = R) (hOY : dist O Y = R)
    (hx : beyond A B X) (hy : beyond D A Y) :
    dist I X = dist I Y := by
  have hBA : B - A ≠ 0 := cross_ne_zero_left hc
  have hDA : D - A ≠ 0 := cross_ne_zero_right hc
  have hnBA : 0 < ‖B - A‖ := norm_pos_iff.mpr hBA
  have hnDA : 0 < ‖D - A‖ := norm_pos_iff.mpr hDA
  set e1 : Plane := (‖B - A‖⁻¹) • (B - A)
  set e2 : Plane := (‖D - A‖⁻¹) • (D - A)
  have he1 : dot e1 e1 = 1 := by
    dsimp [e1]
    rw [dot_smul_left, dot_smul_right, ← norm_sq_eq_dot]
    field_simp [hnBA.ne']
  have he2 : dot e2 e2 = 1 := by
    dsimp [e2]
    rw [dot_smul_left, dot_smul_right, ← norm_sq_eq_dot]
    field_simp [hnDA.ne']
  have hce : cross e1 e2 ≠ 0 := by
    dsimp [e1, e2]
    have hcr : cross (‖B - A‖⁻¹ • (B - A)) (‖D - A‖⁻¹ • (D - A)) =
        ‖B - A‖⁻¹ * ‖D - A‖⁻¹ * cross (B - A) (D - A) := by
      simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hcr]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hnBA.ne') (inv_ne_zero hnDA.ne')) hc
  have h1pos : 0 < 1 + dot e1 e2 := unit_sum_dot_pos he1 he2 hce
  obtain ⟨hd_eq, hd_pos⟩ := tangent_leg_eq hr hc hp_seg hp_dist hp_orth hs_seg hs_dist hs_orth
  set d : ℝ := dist A P
  have hIA_e1 : dot (I - A) e1 = d := by
    rcases hp_seg with ⟨tp, htp0, htp1, rfl⟩
    have hPA : (1 - tp) • A + tp • B - A = tp • (B - A) := by module
    have hd_val : d = tp * ‖B - A‖ := by
      dsimp [d]
      rw [dist_comm, dist_eq_norm, hPA, norm_smul, Real.norm_of_nonneg htp0]
    have hPA_e1 : (1 - tp) • A + tp • B - A = d • e1 := by
      rw [hPA, hd_val]
      dsimp [e1]
      rw [smul_smul]
      congr 1
      field_simp [hnBA.ne']
    have hIP_e1 : dot (I - ((1 - tp) • A + tp • B)) e1 = 0 := by
      dsimp [e1]
      rw [dot_smul_right, dot_comm _ (B - A)]
      have : I - ((1 - tp) • A + tp • B) = -(((1 - tp) • A + tp • B) - I) := by module
      rw [this, dot_neg_right, hp_orth, neg_zero, mul_zero]
    have hsplit : I - A = (I - ((1 - tp) • A + tp • B)) + (((1 - tp) • A + tp • B) - A) := by
      module
    rw [hsplit, dot_add_left, hIP_e1, zero_add, hPA_e1, dot_smul_left, he1, mul_one]
  have hIA_e2 : dot (I - A) e2 = d := by
    rcases hs_seg with ⟨ts, hts0, hts1, rfl⟩
    have hSA : (1 - ts) • D + ts • A - A = (1 - ts) • (D - A) := by module
    have hd_val : d = (1 - ts) * ‖D - A‖ := by
      dsimp [d] at hd_eq ⊢
      rw [hd_eq, dist_comm, dist_eq_norm, hSA, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hSA_e2 : (1 - ts) • D + ts • A - A = d • e2 := by
      rw [hSA, hd_val]
      dsimp [e2]
      rw [smul_smul]
      congr 1
      field_simp [hnDA.ne']
    have hIS_e2 : dot (I - ((1 - ts) • D + ts • A)) e2 = 0 := by
      dsimp [e2]
      rw [dot_smul_right, dot_comm _ (D - A)]
      have h1 : D - A = -(A - D) := by module
      have h2 : I - ((1 - ts) • D + ts • A) = -(((1 - ts) • D + ts • A) - I) := by module
      rw [h1, h2, dot_neg_right, dot_comm (-(A - D)), dot_neg_right, dot_comm _ (A - D),
          hs_orth, neg_zero, neg_zero, mul_zero]
    have hsplit : I - A = (I - ((1 - ts) • D + ts • A)) + (((1 - ts) • D + ts • A) - A) := by
      module
    rw [hsplit, dot_add_left, hIS_e2, zero_add, hSA_e2, dot_smul_left, he2, mul_one]
  have h_orth_IA : dot (e1 - e2) (I - A) = 0 := by
    rw [dot_sub_left, dot_comm e1, hIA_e1, dot_comm e2, hIA_e2, sub_self]
  have h_orth_sum : dot (e1 - e2) (e1 + e2) = 0 := by
    rw [dot_sub_left, dot_add_right, dot_add_right, he1, he2, dot_comm e2 e1]; ring
  have hsub_ne : e1 - e2 ≠ 0 := by
    intro h0
    apply hce
    have heq : e1 = e2 := sub_eq_zero.mp h0
    rw [heq]
    simp [cross]; ring
  have hsum_ne : e1 + e2 ≠ 0 := by
    intro h0
    have hz : dot (e1 + e2) (e1 + e2) = 0 := by rw [h0]; simp [dot]
    have h2 : dot (e1 + e2) (e1 + e2) = 2 * (1 + dot e1 e2) := by
      rw [dot_add_left, dot_add_right, dot_add_right, he1, he2, dot_comm e2 e1]; ring
    linarith
  obtain ⟨c, hc_IA⟩ := ortho_2d hsub_ne hsum_ne h_orth_sum h_orth_IA
  rcases hx with ⟨tX, htX1, rfl⟩
  rcases hy with ⟨tY, htY1, rfl⟩
  set α : ℝ := (tX - 1) * ‖B - A‖
  set β : ℝ := tY * ‖D - A‖
  have hα : 0 < α := mul_pos (by linarith) hnBA
  have hβ : 0 < β := mul_pos (by linarith) hnDA
  have hXA : B + tX • (A - B) - A = (-α) • e1 := by
    have h1 : B + tX • (A - B) - A = (-(tX - 1)) • (B - A) := by module
    rw [h1]
    dsimp [α, e1]
    rw [smul_smul]
    congr 1
    field_simp [hnBA.ne']
  have hYA : A + tY • (D - A) - A = β • e2 := by
    have h1 : A + tY • (D - A) - A = tY • (D - A) := by module
    rw [h1]
    dsimp [β, e2]
    rw [smul_smul]
    congr 1
    field_simp [hnDA.ne']
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc_IA, hc0, zero_smul] at hIA_e1
    simp only [dot, PiLp.zero_apply] at hIA_e1
    linarith
  exact dist_I_eq_aux he1 he2 hα hβ hc_ne hXA hYA hc_IA hOA hOI hOX hOY

private lemma right_triangle_leg_eq {A B D I P S X Y : Plane} {r : ℝ}
    (hp_seg : onSegment A B P) (hp_dist : dist I P = r) (hp_orth : dot (B - A) (P - I) = 0)
    (hs_seg : onSegment D A S) (hs_dist : dist I S = r) (hs_orth : dot (A - D) (S - I) = 0)
    (hx : beyond A B X) (hy : beyond D A Y) (hIXY : dist I X = dist I Y) :
    dist X P = dist Y S := by
  rcases hp_seg with ⟨tp, _, _, rfl⟩
  rcases hs_seg with ⟨ts, _, _, rfl⟩
  rcases hx with ⟨tX, _, rfl⟩
  rcases hy with ⟨tY, _, rfl⟩
  have hXP_orth : dot (B + tX • (A - B) - ((1 - tp) • A + tp • B))
      (((1 - tp) • A + tp • B) - I) = 0 := by
    have : B + tX • (A - B) - ((1 - tp) • A + tp • B) = (-(tX - 1 + tp)) • (B - A) := by module
    rw [this, dot_smul_left, hp_orth, mul_zero]
  have hYS_orth : dot (A + tY • (D - A) - ((1 - ts) • D + ts • A))
      (((1 - ts) • D + ts • A) - I) = 0 := by
    have : A + tY • (D - A) - ((1 - ts) • D + ts • A) = (-(tY - 1 + ts)) • (A - D) := by module
    rw [this, dot_smul_left, hs_orth, mul_zero]
  have hIX_sq : dist I (B + tX • (A - B)) ^ 2 =
      dist (B + tX • (A - B)) ((1 - tp) • A + tp • B) ^ 2 + r ^ 2 := by
    rw [dist_comm I _, dist_sq_eq_dot, dist_sq_eq_dot, ← hp_dist, dist_sq_eq_dot]
    have hsplit : B + tX • (A - B) - I =
        (B + tX • (A - B) - ((1 - tp) • A + tp • B)) + (((1 - tp) • A + tp • B) - I) := by module
    have hIP : dot (I - ((1 - tp) • A + tp • B)) (I - ((1 - tp) • A + tp • B)) =
        dot (((1 - tp) • A + tp • B) - I) (((1 - tp) • A + tp • B) - I) := by
      have : I - ((1 - tp) • A + tp • B) = -(((1 - tp) • A + tp • B) - I) := by module
      simp only [this, dot, PiLp.neg_apply]; ring
    rw [hsplit, dot_add_left, dot_add_right, dot_add_right, hXP_orth,
        dot_comm (((1 - tp) • A + tp • B) - I), hXP_orth, hIP]
    ring
  have hIY_sq : dist I (A + tY • (D - A)) ^ 2 =
      dist (A + tY • (D - A)) ((1 - ts) • D + ts • A) ^ 2 + r ^ 2 := by
    rw [dist_comm I _, dist_sq_eq_dot, dist_sq_eq_dot, ← hs_dist, dist_sq_eq_dot]
    have hsplit : A + tY • (D - A) - I =
        (A + tY • (D - A) - ((1 - ts) • D + ts • A)) + (((1 - ts) • D + ts • A) - I) := by module
    have hIS : dot (I - ((1 - ts) • D + ts • A)) (I - ((1 - ts) • D + ts • A)) =
        dot (((1 - ts) • D + ts • A) - I) (((1 - ts) • D + ts • A) - I) := by
      have : I - ((1 - ts) • D + ts • A) = -(((1 - ts) • D + ts • A) - I) := by module
      simp only [this, dot, PiLp.neg_apply]; ring
    rw [hsplit, dot_add_left, dot_add_right, dot_add_right, hYS_orth,
        dot_comm (((1 - ts) • D + ts • A) - I), hYS_orth, hIS]
    ring
  have hsq : dist (B + tX • (A - B)) ((1 - tp) • A + tp • B) ^ 2 =
      dist (A + tY • (D - A)) ((1 - ts) • D + ts • A) ^ 2 := by
    have hIXY_sq : dist I (B + tX • (A - B)) ^ 2 = dist I (A + tY • (D - A)) ^ 2 := by rw [hIXY]
    linarith
  have h1 : 0 ≤ dist (B + tX • (A - B)) ((1 - tp) • A + tp • B) := dist_nonneg
  have h2 : 0 ≤ dist (A + tY • (D - A)) ((1 - ts) • D + ts • A) := dist_nonneg
  nlinarith

private lemma lagrange_2d (i u v : Plane) :
    dot i i * dot u v = dot i u * dot i v + cross i u * cross i v := by
  simp only [dot, cross]; ring

private lemma circle_chord_eq {O I X Y T Z : Plane} {R : ℝ}
    (hR : 0 < R) (hOI : dist O I = R)
    (hOX : dist O X = R) (hOY : dist O Y = R) (hOT : dist O T = R) (hOZ : dist O Z = R)
    (hXY : dist I X = dist I Y) (hTZ : dist I T = dist I Z)
    (hneXY : X ≠ Y) (hneTZ : T ≠ Z) :
    dist T X = dist Y Z := by
  let i := I - O
  let x := X - O
  let y := Y - O
  let t := T - O
  let z := Z - O
  have hi : dot i i = R ^ 2 := by change dot (I - O) (I - O) = R ^ 2; rw [← dist_sq_eq_dot, dist_comm, hOI]
  have hx : dot x x = R ^ 2 := by change dot (X - O) (X - O) = R ^ 2; rw [← dist_sq_eq_dot, dist_comm, hOX]
  have hy : dot y y = R ^ 2 := by change dot (Y - O) (Y - O) = R ^ 2; rw [← dist_sq_eq_dot, dist_comm, hOY]
  have ht : dot t t = R ^ 2 := by change dot (T - O) (T - O) = R ^ 2; rw [← dist_sq_eq_dot, dist_comm, hOT]
  have hz : dot z z = R ^ 2 := by change dot (Z - O) (Z - O) = R ^ 2; rw [← dist_sq_eq_dot, dist_comm, hOZ]
  have hixy : dot i x = dot i y := by
    have h1 : dot (x - i) (x - i) = dot (y - i) (y - i) := by
      have hxi : x - i = X - I := by change (X - O) - (I - O) = X - I; module
      have hyi : y - i = Y - I := by change (Y - O) - (I - O) = Y - I; module
      rw [hxi, hyi, ← dist_sq_eq_dot X I, ← dist_sq_eq_dot Y I, dist_comm X I, dist_comm Y I, hXY]
    rw [dot_sub_self x i, dot_sub_self y i, hx, hy, hi] at h1
    rw [dot_comm x i, dot_comm y i] at h1
    linarith only [h1]
  have hitz : dot i t = dot i z := by
    have h1 : dot (t - i) (t - i) = dot (z - i) (z - i) := by
      have hti : t - i = T - I := by change (T - O) - (I - O) = T - I; module
      have hzi : z - i = Z - I := by change (Z - O) - (I - O) = Z - I; module
      rw [hti, hzi, ← dist_sq_eq_dot T I, ← dist_sq_eq_dot Z I, dist_comm T I, dist_comm Z I, hTZ]
    rw [dot_sub_self t i, dot_sub_self z i, ht, hz, hi] at h1
    rw [dot_comm t i, dot_comm z i] at h1
    linarith only [h1]
  have hcxy_sq : cross i x ^ 2 = cross i y ^ 2 := by
    have lx := lagrange_2d i x x
    have ly := lagrange_2d i y y
    rw [hi, hx] at lx
    rw [hi, hy] at ly
    have h2 : dot i x * dot i x + cross i x * cross i x =
        dot i y * dot i y + cross i y * cross i y := by linear_combination -lx + ly
    rw [hixy] at h2
    linear_combination h2
  have hctz_sq : cross i t ^ 2 = cross i z ^ 2 := by
    have lt := lagrange_2d i t t
    have lz := lagrange_2d i z z
    rw [hi, ht] at lt
    rw [hi, hz] at lz
    have h2 : dot i t * dot i t + cross i t * cross i t =
        dot i z * dot i z + cross i z * cross i z := by linear_combination -lt + lz
    rw [hitz] at h2
    linear_combination h2
  have hcxy : cross i y = -cross i x := by
    have hfac : (cross i x - cross i y) * (cross i x + cross i y) = 0 := by
      linear_combination hcxy_sq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exfalso; apply hneXY
      have hd0 : dot (x - y) (x - y) = 0 := by
        have l := lagrange_2d i (x - y) (x - y)
        have hd : dot i (x - y) = 0 := by rw [dot_sub_right, hixy, sub_self]
        have hc : cross i (x - y) = 0 := by
          simp only [cross, PiLp.sub_apply] at hsub ⊢; linarith only [hsub]
        rw [hi, hd, hc] at l
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        nlinarith only [l, hR2, dot_self_nonneg (x - y)]
      rw [dot_self_eq_zero] at hd0
      have : X - Y = x - y := by change X - Y = (X - O) - (Y - O); module
      exact sub_eq_zero.mp (this ▸ hd0)
    · linarith only [hadd]
  have hctz : cross i z = -cross i t := by
    have hfac : (cross i t - cross i z) * (cross i t + cross i z) = 0 := by
      linear_combination hctz_sq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exfalso; apply hneTZ
      have hd0 : dot (t - z) (t - z) = 0 := by
        have l := lagrange_2d i (t - z) (t - z)
        have hd : dot i (t - z) = 0 := by rw [dot_sub_right, hitz, sub_self]
        have hc : cross i (t - z) = 0 := by
          simp only [cross, PiLp.sub_apply] at hsub ⊢; linarith only [hsub]
        rw [hi, hd, hc] at l
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
        nlinarith only [l, hR2, dot_self_nonneg (t - z)]
      rw [dot_self_eq_zero] at hd0
      have : T - Z = t - z := by change T - Z = (T - O) - (Z - O); module
      exact sub_eq_zero.mp (this ▸ hd0)
    · linarith only [hadd]
  have hTX_YZ_sq : dist T X ^ 2 = dist Y Z ^ 2 := by
    have ltx := lagrange_2d i (t - x) (t - x)
    have lyz := lagrange_2d i (y - z) (y - z)
    have htx_eq : t - x = T - X := by change (T - O) - (X - O) = T - X; module
    have hyz_eq : y - z = Y - Z := by change (Y - O) - (Z - O) = Y - Z; module
    rw [htx_eq, ← dist_sq_eq_dot T X, hi] at ltx
    rw [hyz_eq, ← dist_sq_eq_dot Y Z, hi] at lyz
    have hd_eq : dot i (T - X) = -dot i (Y - Z) := by
      rw [← htx_eq, ← hyz_eq, dot_sub_right i t x, dot_sub_right i y z, hixy, hitz]; ring
    have hc_eq : cross i (T - X) = cross i (Y - Z) := by
      rw [← htx_eq, ← hyz_eq]
      simp only [cross, PiLp.sub_apply] at hcxy hctz ⊢; linarith only [hcxy, hctz]
    have hmul : R ^ 2 * (dist T X ^ 2 - dist Y Z ^ 2) = 0 := by
      have hsq1 : dot i (T - X) * dot i (T - X) + cross i (T - X) * cross i (T - X) =
          dot i (Y - Z) * dot i (Y - Z) + cross i (Y - Z) * cross i (Y - Z) := by
        rw [hd_eq, hc_eq]; ring
      rw [hsq1] at ltx
      linear_combination ltx - lyz
    have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
    have h0 := (mul_eq_zero.mp hmul).resolve_left hR2
    linarith only [h0]
  have h1 : 0 ≤ dist T X := dist_nonneg
  have h2 : 0 ≤ dist Y Z := dist_nonneg
  nlinarith only [hTX_YZ_sq, h1, h2]

public theorem imo_2021_p4 : statement := by
  intro I r hr A B C D O R hconv hAB hBC hCD hDA hcirc X Y Z T hX hOX hZ hOZ hY hOY hT hOT
  rcases hAB with ⟨P, hP_seg, hP_dist, hP_orth⟩
  rcases hBC with ⟨Q, hQ_seg, hQ_dist, hQ_orth⟩
  rcases hCD with ⟨R₀, hR_seg, hR_dist, hR_orth⟩
  rcases hDA with ⟨S, hS_seg, hS_dist, hS_orth⟩
  rcases hcirc with ⟨hR, _, hOA, hOI, hOC⟩
  have hs2 : cross (C - B) (D - C) ≠ 0 := by
    rcases hconv with ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩ <;> linarith only [h2]
  have hs3 : cross (D - C) (A - D) ≠ 0 := by
    rcases hconv with ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩ <;> linarith only [h3]
  have hs4 : cross (A - D) (B - A) ≠ 0 := by
    rcases hconv with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ <;> linarith only [h4]
  have hcr_A : cross (B - A) (D - A) ≠ 0 := by
    have : cross (A - D) (B - A) = cross (B - A) (D - A) := by
      simp only [cross, PiLp.sub_apply]; ring
    rwa [← this]
  have hcr_C : cross (B - C) (D - C) ≠ 0 := by
    have : cross (C - B) (D - C) = -cross (B - C) (D - C) := by
      simp only [cross, PiLp.sub_apply]; ring
    intro h0; apply hs2; rw [this, h0, neg_zero]
  have hcr_D : cross (C - D) (A - D) ≠ 0 := by
    have : cross (D - C) (A - D) = -cross (C - D) (A - D) := by
      simp only [cross, PiLp.sub_apply]; ring
    intro h0; apply hs3; rw [this, h0, neg_zero]
  have hQ_orth' : dot (B - C) (Q - I) = 0 := by
    have : B - C = -(C - B) := by module
    rw [this]; simp only [dot, PiLp.neg_apply] at hQ_orth ⊢; linarith only [hQ_orth]
  have hR_orth' : dot (C - D) (R₀ - I) = 0 := by
    have : C - D = -(D - C) := by module
    rw [this]; simp only [dot, PiLp.neg_apply] at hR_orth ⊢; linarith only [hR_orth]
  have hS_orth' : dot (D - A) (S - I) = 0 := by
    have : D - A = -(A - D) := by module
    rw [this]; simp only [dot, PiLp.neg_apply] at hS_orth ⊢; linarith only [hS_orth]
  have hAP_AS : dist A P = dist A S :=
    (tangent_leg_eq hr hcr_A hP_seg hP_dist hP_orth hS_seg hS_dist hS_orth).1
  have hCQ_CR : dist C Q = dist C R₀ :=
    (tangent_leg_eq hr hcr_C (onSegment_symm hQ_seg) hQ_dist hQ_orth'
      (onSegment_symm hR_seg) hR_dist hR_orth').1
  have hDR_DS : dist D R₀ = dist D S :=
    (tangent_leg_eq hr hcr_D (onSegment_symm hR_seg) hR_dist hR_orth'
      (onSegment_symm hS_seg) hS_dist hS_orth').1
  have hIXY : dist I X = dist I Y :=
    dist_I_eq hr hcr_A hP_seg hP_dist hP_orth hS_seg hS_dist hS_orth hOA hOI hOX hOY hX hY
  have hIZT : dist I Z = dist I T :=
    dist_I_eq hr hcr_C (onSegment_symm hQ_seg) hQ_dist hQ_orth'
      (onSegment_symm hR_seg) hR_dist hR_orth' hOC hOI hOZ hOT hZ hT
  have hneXY : X ≠ Y := beyond_ne_of_noncollinear hcr_A hX hY
  have hneTZ : T ≠ Z := (beyond_ne_of_noncollinear hcr_C hZ hT).symm
  have hTX_YZ : dist T X = dist Y Z :=
    circle_chord_eq hR hOI hOX hOY hOT hOZ hIXY hIZT.symm hneXY hneTZ
  have hXP_YS : dist X P = dist Y S :=
    right_triangle_leg_eq hP_seg hP_dist hP_orth hS_seg hS_dist hS_orth hX hY hIXY
  have hZQ_TR : dist Z Q = dist T R₀ :=
    right_triangle_leg_eq (onSegment_symm hQ_seg) hQ_dist hQ_orth'
      (onSegment_symm hR_seg) hR_dist hR_orth' hZ hT hIZT
  have hAD : dist A D = dist A S + dist S D := (dist_onSegment (onSegment_symm hS_seg)).symm
  have hCD : dist C D = dist C R₀ + dist R₀ D := (dist_onSegment hR_seg).symm
  have hXP : dist X P = dist X A + dist A P := dist_beyond_onSegment hX hP_seg
  have hYS : dist Y S = dist Y D + dist D S := dist_beyond_onSegment hY hS_seg
  have hZQ : dist Z Q = dist Z C + dist C Q := dist_beyond_onSegment hZ (onSegment_symm hQ_seg)
  have hTR : dist T R₀ = dist T D + dist D R₀ := dist_beyond_onSegment hT (onSegment_symm hR_seg)
  rw [dist_comm D T] at *
  rw [dist_comm D Y] at *
  rw [dist_comm S D] at hAD
  rw [dist_comm R₀ D] at hCD
  linarith only [hAP_AS, hCQ_CR, hDR_DS, hTX_YZ, hXP_YS, hZQ_TR, hAD, hCD, hXP, hYS, hZQ, hTR]

end Imo2021P4
