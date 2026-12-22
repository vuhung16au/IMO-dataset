/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1962/P7.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1962P7` -> `Imo1962P7`; `public theorem main`
-> `public theorem imo_1962_p7`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

namespace Imo1962P7

/-- Three-dimensional Euclidean space, in Cartesian coordinates. -/
public abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate dot product in three dimensions. -/
@[expose] public def dot3 (u v : Space3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The three-dimensional cross product. -/
@[expose] public def cross3 (u v : Space3) : Space3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The distance from `P` to the line through `X` and `Y`, computed as
`‖(Y - X) × (P - X)‖ / ‖Y - X‖`. For `X ≠ Y` this is the distance to the whole
line, so it encodes tangency to the edge or to its extension. -/
@[expose] public noncomputable def distToLine3 (P X Y : Space3) : ℝ :=
  ‖cross3 (Y - X) (P - X)‖ / ‖Y - X‖

/-- The four points `S, A, B, C` are affinely independent: the scalar triple
product `(A - S) · ((B - S) × (C - S))` is nonzero. -/
@[expose] public def nondegenerate (S A B C : Space3) : Prop :=
  dot3 (A - S) (cross3 (B - S) (C - S)) ≠ 0

/-- The tetrahedron `SABC` is regular: it is non-degenerate and all six edges
have the same length. -/
@[expose] public def regular (S A B C : Space3) : Prop :=
  nondegenerate S A B C ∧
    dist S A = dist S B ∧ dist S A = dist S C ∧
      dist S A = dist A B ∧ dist S A = dist B C ∧ dist S A = dist C A

/-- A sphere with centre `O` and radius `r` is tangent to each of the six
edge lines of `SABC`; the tangency point may lie on the edge or on its
extension, which is exactly the condition that the distance from `O` to each
edge line equals `r`. -/
@[expose] public noncomputable def tangentToEdges
    (S A B C O : Space3) (r : ℝ) : Prop :=
  0 < r ∧
    distToLine3 O S A = r ∧ distToLine3 O S B = r ∧
      distToLine3 O S C = r ∧
        distToLine3 O A B = r ∧ distToLine3 O B C = r ∧
          distToLine3 O C A = r

/-- There exist five distinct spheres, each tangent to all six edge lines of
`SABC`. Distinctness of spheres is expressed by injectivity of the map
`i ↦ (centre i, radius i)`. -/
@[expose] public noncomputable def hasFiveSpheres (S A B C : Space3) : Prop :=
  ∃ (O : Fin 5 → Space3) (r : Fin 5 → ℝ),
    Function.Injective (fun i : Fin 5 => (O i, r i)) ∧
      ∀ i : Fin 5, tangentToEdges S A B C (O i) (r i)

/-- Complete statement of IMO 1962 Problem 7, both parts.

(a) For every non-degenerate tetrahedron `SABC`, if there exist five distinct
spheres each tangent to all six edge lines (`SA, SB, SC, BC, CA, AB`,
possibly at points on their extensions), then `SABC` is regular.
(b) Conversely, for every non-degenerate regular tetrahedron `SABC`, five such
spheres exist.

The official English PDF prints the edge list as `BCCA`; the intended six
edges are `BC, CA, AB`, which are the six edges together with `SA, SB, SC`.
Tangency to an edge "or to its extension" is encoded by distance to the full
edge line. -/
@[expose] public noncomputable def statement : Prop :=
  (∀ S A B C : Space3,
      nondegenerate S A B C → hasFiveSpheres S A B C → regular S A B C) ∧
    (∀ S A B C : Space3,
      nondegenerate S A B C → regular S A B C → hasFiveSpheres S A B C)

private lemma norm_sq_eq_dot3 (u : Space3) : ‖u‖ ^ 2 = dot3 u u := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dot3, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

private lemma dist_sq_eq_dot3 (X Y : Space3) :
    dist X Y ^ 2 = dot3 (Y - X) (Y - X) := by
  rw [dist_eq_norm, norm_sub_rev, norm_sq_eq_dot3]

private lemma norm_cross3_sq (u v : Space3) :
    ‖cross3 u v‖ ^ 2 = dot3 u u * dot3 v v - dot3 u v ^ 2 := by
  rw [norm_sq_eq_dot3]
  simp [dot3, cross3]
  ring

private lemma dot3_comm (u v : Space3) : dot3 u v = dot3 v u := by
  simp [dot3]; ring

private lemma dot3_self_eq_zero_iff (u : Space3) : dot3 u u = 0 ↔ u = 0 := by
  rw [← norm_sq_eq_dot3]
  simp

private lemma cross3_self (u : Space3) : cross3 u u = 0 := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

private lemma strict_triangle_ineq (a b : Space3) (h : cross3 a b ≠ 0) :
    ‖a + b‖ < ‖a‖ + ‖b‖ := by
  have hle : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsq : ‖a + b‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by rw [heq]
  rw [norm_sq_eq_dot3, add_sq, norm_sq_eq_dot3, norm_sq_eq_dot3] at hsq
  have hdot : dot3 (a + b) (a + b) = dot3 a a + 2 * dot3 a b + dot3 b b := by
    simp [dot3]; ring
  rw [hdot] at hsq
  have hdot_eq : dot3 a b = ‖a‖ * ‖b‖ := by linarith
  have hcross : ‖cross3 a b‖ ^ 2 = 0 := by
    rw [norm_cross3_sq, ← norm_sq_eq_dot3 a, ← norm_sq_eq_dot3 b, hdot_eq]
    ring
  exact h (norm_eq_zero.mp (sq_eq_zero_iff.mp hcross))

private lemma nondegenerate_linear_indep_perp (u₁ u₂ u₃ w : Space3)
    (hdet : dot3 u₁ (cross3 u₂ u₃) ≠ 0)
    (h1 : dot3 w u₁ = 0) (h2 : dot3 w u₂ = 0) (h3 : dot3 w u₃ = 0) : w = 0 := by
  ext i
  fin_cases i
  · have h : dot3 u₁ (cross3 u₂ u₃) * w 0 =
        dot3 w u₁ * (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) +
        dot3 w u₂ * (u₃ 1 * u₁ 2 - u₃ 2 * u₁ 1) +
        dot3 w u₃ * (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) := by
      simp [dot3, cross3]; ring
    rw [h1, h2, h3] at h
    simp only [zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hdet
  · have h : dot3 u₁ (cross3 u₂ u₃) * w 1 =
        dot3 w u₁ * (u₂ 2 * u₃ 0 - u₂ 0 * u₃ 2) +
        dot3 w u₂ * (u₃ 2 * u₁ 0 - u₃ 0 * u₁ 2) +
        dot3 w u₃ * (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) := by
      simp [dot3, cross3]; ring
    rw [h1, h2, h3] at h
    simp only [zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hdet
  · have h : dot3 u₁ (cross3 u₂ u₃) * w 2 =
        dot3 w u₁ * (u₂ 0 * u₃ 1 - u₂ 1 * u₃ 0) +
        dot3 w u₂ * (u₃ 0 * u₁ 1 - u₃ 1 * u₁ 0) +
        dot3 w u₃ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) := by
      simp [dot3, cross3]; ring
    rw [h1, h2, h3] at h
    simp only [zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hdet

private lemma nondegenerate_swap0 {S A B C : Space3}
    (h : nondegenerate S A B C) : nondegenerate A S B C := by
  unfold nondegenerate at *
  have heq : dot3 (S - A) (cross3 (B - A) (C - A)) =
      - dot3 (A - S) (cross3 (B - S) (C - S)) := by
    simp [dot3, cross3]; ring
  rw [heq]; exact neg_ne_zero.mpr h

private lemma nondegenerate_swap1 {S A B C : Space3}
    (h : nondegenerate S A B C) : nondegenerate S B A C := by
  unfold nondegenerate at *
  have heq : dot3 (B - S) (cross3 (A - S) (C - S)) =
      - dot3 (A - S) (cross3 (B - S) (C - S)) := by
    simp [dot3, cross3]; ring
  rw [heq]; exact neg_ne_zero.mpr h

private lemma nondegenerate_swap2 {S A B C : Space3}
    (h : nondegenerate S A B C) : nondegenerate S A C B := by
  unfold nondegenerate at *
  have heq : dot3 (A - S) (cross3 (C - S) (B - S)) =
      - dot3 (A - S) (cross3 (B - S) (C - S)) := by
    simp [dot3, cross3]; ring
  rw [heq]; exact neg_ne_zero.mpr h

private lemma dist_pos_of_nondegenerate {X Y Z W : Space3}
    (h : nondegenerate X Y Z W) : 0 < dist X Y := by
  rw [dist_pos]
  intro hxy
  apply h
  simp [hxy, dot3]

private lemma strict_triangle_of_nondegenerate {X Y Z W : Space3}
    (h : nondegenerate X Y Z W) : dist X Z < dist X Y + dist Y Z := by
  have hcross : cross3 (Y - X) (Z - Y) ≠ 0 := by
    intro hc
    apply h
    have heq : dot3 (Y - X) (cross3 (Z - X) (W - X)) =
        dot3 (W - X) (cross3 (Y - X) (Z - Y)) := by
      simp [dot3, cross3]; ring
    rw [heq, hc]
    simp [dot3]
  have hst := strict_triangle_ineq (Y - X) (Z - Y) hcross
  have hadd : (Y - X) + (Z - Y) = Z - X := by abel
  rw [hadd] at hst
  simpa only [dist_eq_norm, norm_sub_rev] using hst

private lemma distToLine3_symm (P X Y : Space3) :
    distToLine3 P X Y = distToLine3 P Y X := by
  unfold distToLine3
  have h1 : cross3 (X - Y) (P - Y) = - cross3 (Y - X) (P - X) := by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have h2 : X - Y = -(Y - X) := by abel
  rw [h1, h2, norm_neg, norm_neg]

private lemma tangent_rad_sq_lt {X Y₁ Y₂ Y₃ O : Space3} {r : ℝ}
    (hr : 0 < r)
    (hnd : nondegenerate X Y₁ Y₂ Y₃)
    (h1 : distToLine3 O X Y₁ = r)
    (h2 : distToLine3 O X Y₂ = r)
    (h3 : distToLine3 O X Y₃ = r) :
    r ^ 2 < ‖O - X‖ ^ 2 := by
  have hsq : ∀ Y : Space3, X ≠ Y → distToLine3 O X Y = r →
      ‖Y - X‖ ^ 2 * (‖O - X‖ ^ 2 - r ^ 2) = dot3 (Y - X) (O - X) ^ 2 := by
    intro Y hxy hd
    have hnorm_pos : 0 < ‖Y - X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    have hmul : ‖cross3 (Y - X) (O - X)‖ = r * ‖Y - X‖ := by
      unfold distToLine3 at hd
      exact (div_eq_iff (ne_of_gt hnorm_pos)).mp hd
    have hmul_sq : ‖cross3 (Y - X) (O - X)‖ ^ 2 = (r * ‖Y - X‖) ^ 2 := by rw [hmul]
    rw [norm_cross3_sq, ← norm_sq_eq_dot3 (Y - X), ← norm_sq_eq_dot3 (O - X)] at hmul_sq
    linarith
  have hne1 : X ≠ Y₁ := dist_pos.mp (dist_pos_of_nondegenerate hnd)
  have hne2 : X ≠ Y₂ := dist_pos.mp (dist_pos_of_nondegenerate (nondegenerate_swap1 hnd))
  have hne3 : X ≠ Y₃ := dist_pos.mp (dist_pos_of_nondegenerate (nondegenerate_swap1 (nondegenerate_swap2 hnd)))
  have heq1 := hsq Y₁ hne1 h1
  have heq2 := hsq Y₂ hne2 h2
  have heq3 := hsq Y₃ hne3 h3
  have hnorm1_pos : 0 < ‖Y₁ - X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne1)))
  have hge : 0 ≤ ‖O - X‖ ^ 2 - r ^ 2 := by
    nlinarith [sq_nonneg (dot3 (Y₁ - X) (O - X))]
  refine lt_of_le_of_ne (by linarith) ?_
  intro heq
  have h0 : ‖O - X‖ ^ 2 - r ^ 2 = 0 := by linarith
  rw [h0, mul_zero] at heq1 heq2 heq3
  have hd1 : dot3 (O - X) (Y₁ - X) = 0 := by
    rw [dot3_comm]; exact sq_eq_zero_iff.mp heq1.symm
  have hd2 : dot3 (O - X) (Y₂ - X) = 0 := by
    rw [dot3_comm]; exact sq_eq_zero_iff.mp heq2.symm
  have hd3 : dot3 (O - X) (Y₃ - X) = 0 := by
    rw [dot3_comm]; exact sq_eq_zero_iff.mp heq3.symm
  have hOX : O - X = 0 := nondegenerate_linear_indep_perp (Y₁ - X) (Y₂ - X) (Y₃ - X) (O - X) hnd hd1 hd2 hd3
  rw [hOX, norm_zero] at h0
  linarith [sq_pos_of_pos hr]

private noncomputable def xLen (O V : Space3) (r : ℝ) : ℝ :=
  Real.sqrt (‖O - V‖ ^ 2 - r ^ 2)

private lemma xLen_pos {O V : Space3} {r : ℝ} (h : r ^ 2 < ‖O - V‖ ^ 2) :
    0 < xLen O V r :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

private lemma xLen_sq {O V : Space3} {r : ℝ} (h : r ^ 2 < ‖O - V‖ ^ 2) :
    xLen O V r ^ 2 = ‖O - V‖ ^ 2 - r ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr (le_of_lt h))

private lemma edge_sum_or_diff {U V O : Space3} {r : ℝ}
    (hc : 0 < dist U V)
    (hd : distToLine3 O U V = r)
    (hU : r ^ 2 < ‖O - U‖ ^ 2) (hV : r ^ 2 < ‖O - V‖ ^ 2) :
    dist U V = xLen O U r + xLen O V r ∨
      (dist U V = xLen O U r - xLen O V r ∧ xLen O V r < xLen O U r) ∨
      (dist U V = xLen O V r - xLen O U r ∧ xLen O U r < xLen O V r) := by
  set c := dist U V
  set xU := xLen O U r
  set xV := xLen O V r
  have hxU_pos : 0 < xU := xLen_pos hU
  have hxV_pos : 0 < xV := xLen_pos hV
  have hxU_sq : xU ^ 2 = ‖O - U‖ ^ 2 - r ^ 2 := xLen_sq hU
  have hxV_sq : xV ^ 2 = ‖O - V‖ ^ 2 - r ^ 2 := xLen_sq hV
  have hnorm_eq : ‖V - U‖ = c := by rw [← norm_sub_rev, ← dist_eq_norm]
  have hnorm_eq' : ‖U - V‖ = c := by rw [← dist_eq_norm]
  have ha_sq : dot3 (V - U) (O - U) ^ 2 = (c * xU) ^ 2 := by
    have hmul : ‖cross3 (V - U) (O - U)‖ = r * c := by
      unfold distToLine3 at hd
      rw [hnorm_eq] at hd
      exact (div_eq_iff (ne_of_gt hc)).mp hd
    have hmul_sq : ‖cross3 (V - U) (O - U)‖ ^ 2 = (r * c) ^ 2 := by rw [hmul]
    rw [norm_cross3_sq, ← norm_sq_eq_dot3 (V - U), ← norm_sq_eq_dot3 (O - U), hnorm_eq] at hmul_sq
    nlinarith
  have hb_sq : dot3 (U - V) (O - V) ^ 2 = (c * xV) ^ 2 := by
    have hd' : distToLine3 O V U = r := by rw [distToLine3_symm]; exact hd
    have hmul : ‖cross3 (U - V) (O - V)‖ = r * c := by
      unfold distToLine3 at hd'
      rw [hnorm_eq'] at hd'
      exact (div_eq_iff (ne_of_gt hc)).mp hd'
    have hmul_sq : ‖cross3 (U - V) (O - V)‖ ^ 2 = (r * c) ^ 2 := by rw [hmul]
    rw [norm_cross3_sq, ← norm_sq_eq_dot3 (U - V), ← norm_sq_eq_dot3 (O - V), hnorm_eq'] at hmul_sq
    nlinarith
  have hab : dot3 (V - U) (O - U) + dot3 (U - V) (O - V) = c ^ 2 := by
    have h1 : dot3 (V - U) (O - U) + dot3 (U - V) (O - V) = dot3 (V - U) (V - U) := by
      simp [dot3]; ring
    rw [h1, ← norm_sq_eq_dot3, hnorm_eq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with ha | ha <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb_sq with hb | hb
  · left
    have hmul : c * c = c * (xU + xV) := by linarith
    exact mul_left_cancel₀ (ne_of_gt hc) hmul
  · right; left
    have hmul : c * c = c * (xU - xV) := by linarith
    have hdiff : c = xU - xV := mul_left_cancel₀ (ne_of_gt hc) hmul
    exact ⟨hdiff, by linarith⟩
  · right; right
    have hmul : c * c = c * (xV - xU) := by linarith
    have hdiff : c = xV - xU := mul_left_cancel₀ (ne_of_gt hc) hmul
    exact ⟨hdiff, by linarith⟩
  · exfalso
    have h1 : c ^ 2 = - (c * (xU + xV)) := by linarith
    nlinarith

private lemma face_cases {cUV cVW cWU xU xV xW : ℝ}
    (hxU : 0 < xU) (hxV : 0 < xV) (hxW : 0 < xW)
    (ht1 : cWU < cUV + cVW) (ht2 : cUV < cVW + cWU) (ht3 : cVW < cWU + cUV)
    (hUV : cUV = xU + xV ∨ (cUV = xU - xV ∧ xV < xU) ∨ (cUV = xV - xU ∧ xU < xV))
    (hVW : cVW = xV + xW ∨ (cVW = xV - xW ∧ xW < xV) ∨ (cVW = xW - xV ∧ xV < xW))
    (hWU : cWU = xW + xU ∨ (cWU = xW - xU ∧ xU < xW) ∨ (cWU = xU - xW ∧ xW < xU)) :
    (cUV = xU + xV ∧ cVW = xV + xW ∧ cWU = xW + xU) ∨
    (cUV = xU - xV ∧ cWU = xU - xW ∧ cVW = xV + xW ∧ xV < xU ∧ xW < xU) ∨
    (cUV = xV - xU ∧ cVW = xV - xW ∧ cWU = xW + xU ∧ xU < xV ∧ xW < xV) ∨
    (cWU = xW - xU ∧ cVW = xW - xV ∧ cUV = xU + xV ∧ xU < xW ∧ xV < xW) := by
  rcases hUV with h1 | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases hVW with h2 | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    rcases hWU with h3 | ⟨h3, h3'⟩ | ⟨h3, h3'⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inr (Or.inr ⟨h3, h2, h1, h3', h2'⟩))
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inl ⟨h1, h3, h2, h1', h3'⟩)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h1', h2'⟩))
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith

private lemma face_cases_pts {U V W Z : Space3} {xU xV xW : ℝ}
    (hnd : nondegenerate U V W Z)
    (hxU : 0 < xU) (hxV : 0 < xV) (hxW : 0 < xW)
    (hUV : dist U V = xU + xV ∨ (dist U V = xU - xV ∧ xV < xU) ∨ (dist U V = xV - xU ∧ xU < xV))
    (hVW : dist V W = xV + xW ∨ (dist V W = xV - xW ∧ xW < xV) ∨ (dist V W = xW - xV ∧ xV < xW))
    (hWU : dist W U = xW + xU ∨ (dist W U = xW - xU ∧ xU < xW) ∨ (dist W U = xU - xW ∧ xW < xU)) :
    (dist U V = xU + xV ∧ dist V W = xV + xW ∧ dist W U = xW + xU) ∨
    (dist U V = xU - xV ∧ dist W U = xU - xW ∧ dist V W = xV + xW ∧ xV < xU ∧ xW < xU) ∨
    (dist U V = xV - xU ∧ dist V W = xV - xW ∧ dist W U = xW + xU ∧ xU < xV ∧ xW < xV) ∨
    (dist W U = xW - xU ∧ dist V W = xW - xV ∧ dist U V = xU + xV ∧ xU < xW ∧ xV < xW) :=
  face_cases hxU hxV hxW
    (by rw [dist_comm W U]; exact strict_triangle_of_nondegenerate hnd)
    (by rw [dist_comm U V]; exact strict_triangle_of_nondegenerate (nondegenerate_swap1 (nondegenerate_swap0 hnd)))
    (by rw [dist_comm V W]; exact strict_triangle_of_nondegenerate (nondegenerate_swap0 (nondegenerate_swap1 hnd)))
    hUV hVW hWU

private noncomputable def matchesPattern (S A B C O : Space3) (r : ℝ) (p : Fin 5) : Prop :=
  let xS := xLen O S r
  let xA := xLen O A r
  let xB := xLen O B r
  let xC := xLen O C r
  match p with
  | 0 => dist S A = xS + xA ∧ dist S B = xS + xB ∧ dist S C = xS + xC ∧
         dist A B = xA + xB ∧ dist B C = xB + xC ∧ dist C A = xC + xA
  | 1 => dist S A = xS - xA ∧ dist S B = xS - xB ∧ dist S C = xS - xC ∧
         dist A B = xA + xB ∧ dist B C = xB + xC ∧ dist C A = xC + xA ∧
         xA < xS ∧ xB < xS ∧ xC < xS
  | 2 => dist S A = xA - xS ∧ dist A B = xA - xB ∧ dist C A = xA - xC ∧
         dist S B = xS + xB ∧ dist S C = xS + xC ∧ dist B C = xB + xC ∧
         xS < xA ∧ xB < xA ∧ xC < xA
  | 3 => dist S B = xB - xS ∧ dist A B = xB - xA ∧ dist B C = xB - xC ∧
         dist S A = xS + xA ∧ dist S C = xS + xC ∧ dist C A = xC + xA ∧
         xS < xB ∧ xA < xB ∧ xC < xB
  | 4 => dist S C = xC - xS ∧ dist B C = xC - xB ∧ dist C A = xC - xA ∧
         dist S A = xS + xA ∧ dist S B = xS + xB ∧ dist A B = xA + xB ∧
         xS < xC ∧ xA < xC ∧ xB < xC

private lemma tangent_rad_lt_all {S A B C O : Space3} {r : ℝ}
    (hnd : nondegenerate S A B C) (ht : tangentToEdges S A B C O r) :
    r ^ 2 < ‖O - S‖ ^ 2 ∧ r ^ 2 < ‖O - A‖ ^ 2 ∧
      r ^ 2 < ‖O - B‖ ^ 2 ∧ r ^ 2 < ‖O - C‖ ^ 2 := by
  rcases ht with ⟨hr, hSA, hSB, hSC, hAB, hBC, hCA⟩
  have hS : r ^ 2 < ‖O - S‖ ^ 2 := tangent_rad_sq_lt hr hnd hSA hSB hSC
  have hA : r ^ 2 < ‖O - A‖ ^ 2 := by
    refine tangent_rad_sq_lt hr (nondegenerate_swap0 hnd) ?_ hAB ?_
    · rw [distToLine3_symm]; exact hSA
    · rw [distToLine3_symm]; exact hCA
  have hB : r ^ 2 < ‖O - B‖ ^ 2 := by
    have hndB : nondegenerate B S A C := nondegenerate_swap0 (nondegenerate_swap1 hnd)
    refine tangent_rad_sq_lt hr hndB ?_ ?_ hBC
    · rw [distToLine3_symm]; exact hSB
    · rw [distToLine3_symm]; exact hAB
  have hC : r ^ 2 < ‖O - C‖ ^ 2 := by
    have hndC : nondegenerate C S B A :=
      nondegenerate_swap0 (nondegenerate_swap2 (nondegenerate_swap1 (nondegenerate_swap2 hnd)))
    refine tangent_rad_sq_lt hr hndC ?_ ?_ hCA
    · rw [distToLine3_symm]; exact hSC
    · rw [distToLine3_symm]; exact hBC
  exact ⟨hS, hA, hB, hC⟩

private lemma sphere_pattern {S A B C O : Space3} {r : ℝ}
    (hnd : nondegenerate S A B C) (ht : tangentToEdges S A B C O r) :
    ∃ p : Fin 5, matchesPattern S A B C O r p := by
  have ⟨hS, hA, hB, hC⟩ := tangent_rad_lt_all hnd ht
  rcases ht with ⟨_, hSA, hSB, hSC, hAB, hBC, hCA⟩
  have hxS : 0 < xLen O S r := xLen_pos hS
  have hxA : 0 < xLen O A r := xLen_pos hA
  have hxB : 0 < xLen O B r := xLen_pos hB
  have hxC : 0 < xLen O C r := xLen_pos hC
  have hdSA : 0 < dist S A := dist_pos_of_nondegenerate hnd
  have hdSB : 0 < dist S B := dist_pos_of_nondegenerate (nondegenerate_swap1 hnd)
  have hdSC : 0 < dist S C := dist_pos_of_nondegenerate (nondegenerate_swap1 (nondegenerate_swap2 hnd))
  have hdAB : 0 < dist A B := dist_pos_of_nondegenerate (nondegenerate_swap1 (nondegenerate_swap0 hnd))
  have hdBC : 0 < dist B C := dist_pos_of_nondegenerate
    (nondegenerate_swap1 (nondegenerate_swap2 (nondegenerate_swap0 (nondegenerate_swap1 hnd))))
  have hdCA : 0 < dist C A := dist_pos_of_nondegenerate
    (nondegenerate_swap0 (nondegenerate_swap1 (nondegenerate_swap2 (nondegenerate_swap0 hnd))))
  have heSA := edge_sum_or_diff hdSA hSA hS hA
  have heSB := edge_sum_or_diff hdSB hSB hS hB
  have heSC := edge_sum_or_diff hdSC hSC hS hC
  have heAB := edge_sum_or_diff hdAB hAB hA hB
  have heBC := edge_sum_or_diff hdBC hBC hB hC
  have heCA := edge_sum_or_diff hdCA hCA hC hA
  have hd_BS : dist B S = dist S B := dist_comm B S
  have hd_CS : dist C S = dist S C := dist_comm C S
  have hd_AS : dist A S = dist S A := dist_comm A S
  have heBS := edge_sum_or_diff (by rw [hd_BS]; exact hdSB) (by rw [distToLine3_symm]; exact hSB) hB hS
  have heCS := edge_sum_or_diff (by rw [hd_CS]; exact hdSC) (by rw [distToLine3_symm]; exact hSC) hC hS
  have heAS := edge_sum_or_diff (by rw [hd_AS]; exact hdSA) (by rw [distToLine3_symm]; exact hSA) hA hS
  have hSAB := face_cases_pts hnd hxS hxA hxB heSA heAB heBS
  have hSBC := face_cases_pts (nondegenerate_swap2 (nondegenerate_swap1 hnd)) hxS hxB hxC heSB heBC heCS
  have hSCA := face_cases_pts (nondegenerate_swap1 (nondegenerate_swap2 hnd)) hxS hxC hxA heSC heCA heAS
  rcases hSAB with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
  · rcases hSBC with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
      · exact ⟨0, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · exfalso; linarith
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        (exfalso; linarith)
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨4, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩
      · exfalso; linarith
  · rcases hSBC with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
    · exfalso; linarith
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
      · exfalso; linarith
      · exact ⟨1, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩
      · exfalso; linarith
      · exfalso; linarith
    · exfalso; linarith
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        (exfalso; linarith)
  · rcases hSBC with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨2, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩
    · exfalso; linarith
    · exfalso; linarith
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;>
        (exfalso; linarith)
  · rcases hSBC with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
    · exfalso; linarith
    · exfalso; linarith
    · rcases hSCA with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩
      · exact ⟨3, by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith⟩
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    · exfalso; linarith

private lemma pattern_unique {S A B C O₁ O₂ : Space3} {r₁ r₂ : ℝ} {p : Fin 5}
    (hnd : nondegenerate S A B C)
    (ht1 : tangentToEdges S A B C O₁ r₁) (ht2 : tangentToEdges S A B C O₂ r₂)
    (hp1 : matchesPattern S A B C O₁ r₁ p) (hp2 : matchesPattern S A B C O₂ r₂ p) :
    (O₁, r₁) = (O₂, r₂) := by
  have ⟨hS1, hA1, hB1, hC1⟩ := tangent_rad_lt_all hnd ht1
  have ⟨hS2, hA2, hB2, hC2⟩ := tangent_rad_lt_all hnd ht2
  have hxS : xLen O₁ S r₁ = xLen O₂ S r₂ := by
    fin_cases p <;> simp [matchesPattern] at hp1 hp2 <;> linarith
  have hxA : xLen O₁ A r₁ = xLen O₂ A r₂ := by
    fin_cases p <;> simp [matchesPattern] at hp1 hp2 <;> linarith
  have hxB : xLen O₁ B r₁ = xLen O₂ B r₂ := by
    fin_cases p <;> simp [matchesPattern] at hp1 hp2 <;> linarith
  have hxC : xLen O₁ C r₁ = xLen O₂ C r₂ := by
    fin_cases p <;> simp [matchesPattern] at hp1 hp2 <;> linarith
  have hsqS : ‖O₁ - S‖ ^ 2 - r₁ ^ 2 = ‖O₂ - S‖ ^ 2 - r₂ ^ 2 := by
    rw [← xLen_sq hS1, ← xLen_sq hS2, hxS]
  have hsqA : ‖O₁ - A‖ ^ 2 - r₁ ^ 2 = ‖O₂ - A‖ ^ 2 - r₂ ^ 2 := by
    rw [← xLen_sq hA1, ← xLen_sq hA2, hxA]
  have hsqB : ‖O₁ - B‖ ^ 2 - r₁ ^ 2 = ‖O₂ - B‖ ^ 2 - r₂ ^ 2 := by
    rw [← xLen_sq hB1, ← xLen_sq hB2, hxB]
  have hsqC : ‖O₁ - C‖ ^ 2 - r₁ ^ 2 = ‖O₂ - C‖ ^ 2 - r₂ ^ 2 := by
    rw [← xLen_sq hC1, ← xLen_sq hC2, hxC]
  have hperp : ∀ V : Space3, ‖O₁ - V‖ ^ 2 - r₁ ^ 2 = ‖O₂ - V‖ ^ 2 - r₂ ^ 2 →
      dot3 (O₁ - O₂) (V - S) = 0 := by
    intro V hsqV
    have hdiff : (‖O₁ - V‖ ^ 2 - ‖O₁ - S‖ ^ 2) - (‖O₂ - V‖ ^ 2 - ‖O₂ - S‖ ^ 2) = 0 := by
      linarith
    have hdot : (‖O₁ - V‖ ^ 2 - ‖O₁ - S‖ ^ 2) - (‖O₂ - V‖ ^ 2 - ‖O₂ - S‖ ^ 2) =
        -2 * dot3 (O₁ - O₂) (V - S) := by
      rw [norm_sq_eq_dot3, norm_sq_eq_dot3, norm_sq_eq_dot3, norm_sq_eq_dot3]
      simp [dot3]; ring
    linarith
  have hO_sub : O₁ - O₂ = 0 := nondegenerate_linear_indep_perp (A - S) (B - S) (C - S) (O₁ - O₂)
    hnd (hperp A hsqA) (hperp B hsqB) (hperp C hsqC)
  have hO : O₁ = O₂ := sub_eq_zero.mp hO_sub
  subst hO
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by linarith
  have hr : r₁ = r₂ := by nlinarith [ht1.1, ht2.1]
  rw [hr]

private lemma part_a (S A B C : Space3)
    (hnd : nondegenerate S A B C) (h5 : hasFiveSpheres S A B C) :
    regular S A B C := by
  rcases h5 with ⟨O, r, hinj, ht⟩
  choose p hp using fun i => sphere_pattern hnd (ht i)
  have hpinj : Function.Injective p := by
    intro i j hij
    apply hinj
    exact pattern_unique hnd (ht i) (ht j) (hp i) (hij ▸ hp j)
  have hpsurj : Function.Surjective p := Finite.injective_iff_surjective.mp hpinj
  obtain ⟨i0, hi0⟩ := hpsurj 0
  obtain ⟨i1, hi1⟩ := hpsurj 1
  obtain ⟨i2, hi2⟩ := hpsurj 2
  have hp0 := hi0 ▸ hp i0
  have hp1 := hi1 ▸ hp i1
  have hp2 := hi2 ▸ hp i2
  simp only [matchesPattern] at hp0 hp1 hp2
  refine ⟨hnd, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma dot3_lincomb (u v w : Space3) (d : ℝ)
    (huu : dot3 u u = d ^ 2) (hvv : dot3 v v = d ^ 2) (hww : dot3 w w = d ^ 2)
    (huv : dot3 u v = d ^ 2 / 2) (hvw : dot3 v w = d ^ 2 / 2) (hwu : dot3 w u = d ^ 2 / 2)
    (a1 a2 a3 b1 b2 b3 : ℝ) :
    dot3 (a1 • u + a2 • v + a3 • w) (b1 • u + b2 • v + b3 • w) =
      d ^ 2 * (a1 * b1 + a2 * b2 + a3 * b3 +
        (a1 * b2 + a2 * b1 + a2 * b3 + a3 * b2 + a3 * b1 + a1 * b3) / 2) := by
  have h1 : dot3 (a1 • u + a2 • v + a3 • w) (b1 • u + b2 • v + b3 • w) =
      a1 * b1 * dot3 u u + a2 * b2 * dot3 v v + a3 * b3 * dot3 w w +
      (a1 * b2 + a2 * b1) * dot3 u v + (a2 * b3 + a3 * b2) * dot3 v w +
      (a3 * b1 + a1 * b3) * dot3 w u := by
    simp [dot3]; ring
  rw [h1, huu, hvv, hww, huv, hvw, hwu]
  ring

private lemma distToLine3_eq_of_lincomb {P X Y u v w : Space3} {d r c : ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (hXY_norm : ‖Y - X‖ = d)
    (huu : dot3 u u = d ^ 2) (hvv : dot3 v v = d ^ 2) (hww : dot3 w w = d ^ 2)
    (huv : dot3 u v = d ^ 2 / 2) (hvw : dot3 v w = d ^ 2 / 2) (hwu : dot3 w u = d ^ 2 / 2)
    (a1 a2 a3 b1 b2 b3 : ℝ)
    (hXY : Y - X = a1 • u + a2 • v + a3 • w)
    (hPX : P - X = b1 • u + b2 • v + b3 • w)
    (hc : (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a1 * a2 + a2 * a3 + a3 * a1) *
        (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b1 * b2 + b2 * b3 + b3 * b1) -
        (a1 * b1 + a2 * b2 + a3 * b3 +
          (a1 * b2 + a2 * b1 + a2 * b3 + a3 * b2 + a3 * b1 + a1 * b3) / 2) ^ 2 = c)
    (hr_sq : (r * d) ^ 2 = d ^ 4 * c) :
    distToLine3 P X Y = r := by
  unfold distToLine3
  rw [hXY_norm, div_eq_iff (ne_of_gt hd)]
  have hcross_sq : ‖cross3 (Y - X) (P - X)‖ ^ 2 = (r * d) ^ 2 := by
    rw [hXY, hPX, norm_cross3_sq,
      dot3_lincomb u v w d huu hvv hww huv hvw hwu a1 a2 a3 a1 a2 a3,
      dot3_lincomb u v w d huu hvv hww huv hvw hwu b1 b2 b3 b1 b2 b3,
      dot3_lincomb u v w d huu hvv hww huv hvw hwu a1 a2 a3 b1 b2 b3,
      hr_sq, ← hc]
    ring
  have hnonneg : 0 ≤ r * d := mul_nonneg (le_of_lt hr) (le_of_lt hd)
  nlinarith [norm_nonneg (cross3 (Y - X) (P - X))]

private lemma part_b (S A B C : Space3)
    (hnd : nondegenerate S A B C) (hreg : regular S A B C) :
    hasFiveSpheres S A B C := by
  rcases hreg with ⟨_, hSB, hSC, hAB, hBC, hCA⟩
  set d := dist S A
  have hd : 0 < d := dist_pos_of_nondegenerate hnd
  set u := A - S
  set v := B - S
  set w := C - S
  have huu : dot3 u u = d ^ 2 := by rw [← dist_sq_eq_dot3]
  have hvv : dot3 v v = d ^ 2 := by rw [← dist_sq_eq_dot3, ← hSB]
  have hww : dot3 w w = d ^ 2 := by rw [← dist_sq_eq_dot3, ← hSC]
  have huv : dot3 u v = d ^ 2 / 2 := by
    have h1 : dist A B ^ 2 = dot3 (v - u) (v - u) := by
      rw [dist_sq_eq_dot3]; congr 1 <;> simp [u, v]
    have h2 : dot3 (v - u) (v - u) = dot3 v v - 2 * dot3 u v + dot3 u u := by
      simp [dot3]; ring
    rw [← hAB, h2, huu, hvv] at h1
    linarith
  have hvw : dot3 v w = d ^ 2 / 2 := by
    have h1 : dist B C ^ 2 = dot3 (w - v) (w - v) := by
      rw [dist_sq_eq_dot3]; congr 1 <;> simp [v, w]
    have h2 : dot3 (w - v) (w - v) = dot3 w w - 2 * dot3 v w + dot3 v v := by
      simp [dot3]; ring
    rw [← hBC, h2, hvv, hww] at h1
    linarith
  have hwu : dot3 w u = d ^ 2 / 2 := by
    have h1 : dist C A ^ 2 = dot3 (u - w) (u - w) := by
      rw [dist_sq_eq_dot3]; congr 1 <;> simp [u, w]
    have h2 : dot3 (u - w) (u - w) = dot3 u u - 2 * dot3 w u + dot3 w w := by
      simp [dot3]; ring
    rw [← hCA, h2, hww, huu] at h1
    linarith
  have hnSA : ‖A - S‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm]
  have hnSB : ‖B - S‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm, ← hSB]
  have hnSC : ‖C - S‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm, ← hSC]
  have hnAB : ‖B - A‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm, ← hAB]
  have hnBC : ‖C - B‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm, ← hBC]
  have hnCA : ‖A - C‖ = d := by rw [← norm_sub_rev, ← dist_eq_norm, ← hCA]
  set O0 : Space3 := (1 / 4 : ℝ) • (S + A + B + C)
  let O : Fin 5 → Space3 := fun i => match i with
    | 0 => O0
    | 1 => (3 : ℝ) • O0 - (2 : ℝ) • S
    | 2 => (3 : ℝ) • O0 - (2 : ℝ) • A
    | 3 => (3 : ℝ) • O0 - (2 : ℝ) • B
    | 4 => (3 : ℝ) • O0 - (2 : ℝ) • C
  set r0 : ℝ := d / Real.sqrt 8
  have hr0 : 0 < r0 := div_pos hd (Real.sqrt_pos.mpr (by norm_num))
  have hr0_sq : (r0 * d) ^ 2 = d ^ 4 * (1 / 8) := by
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    dsimp [r0]
    rw [mul_pow, div_pow, h8]
    ring
  have hr3_sq : (3 * r0 * d) ^ 2 = d ^ 4 * (9 / 8) := by
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    dsimp [r0]
    rw [mul_pow, mul_pow, div_pow, h8]
    ring
  let r : Fin 5 → ℝ := fun i => match i with
    | 0 => r0
    | 1 => 3 * r0
    | 2 => 3 * r0
    | 3 => 3 * r0
    | 4 => 3 * r0
  refine ⟨O, r, ?_, ?_⟩
  · intro i j hij
    have hdiff : ∀ X Y : Space3, (3 : ℝ) • O0 - (2 : ℝ) • X = (3 : ℝ) • O0 - (2 : ℝ) • Y →
        X = Y := by
      intro X Y hXY
      ext k
      have hk := congrArg (fun z : Space3 => z k) hXY
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk
      linarith
    fin_cases i <;> fin_cases j <;> simp only [O, r, Prod.mk.injEq] at hij
    all_goals first
      | rfl
      | linarith
      | (exfalso
         have hXY := hdiff _ _ hij.1
         apply hnd
         first | (simp [hXY, dot3, cross3]; done) | (simp [hXY, dot3, cross3]; ring))
  · intro i
    have hAS : A - S = (1 : ℝ) • u + (0 : ℝ) • v + (0 : ℝ) • w := by simp [u]
    have hBS : B - S = (0 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • w := by simp [v]
    have hCS : C - S = (0 : ℝ) • u + (0 : ℝ) • v + (1 : ℝ) • w := by simp [w]
    have hBA : B - A = (-1 : ℝ) • u + (1 : ℝ) • v + (0 : ℝ) • w := by
      ext k; simp [u, v]
    have hCB : C - B = (0 : ℝ) • u + (-1 : ℝ) • v + (1 : ℝ) • w := by
      ext k; simp [v, w]
    have hAC : A - C = (1 : ℝ) • u + (0 : ℝ) • v + (-1 : ℝ) • w := by
      ext k; simp [u, w]
    fin_cases i
    · refine ⟨hr0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine distToLine3_eq_of_lincomb hd hr0 hnSA huu hvv hww huv hvw hwu 1 0 0 (1/4) (1/4) (1/4) hAS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
      · refine distToLine3_eq_of_lincomb hd hr0 hnSB huu hvv hww huv hvw hwu 0 1 0 (1/4) (1/4) (1/4) hBS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
      · refine distToLine3_eq_of_lincomb hd hr0 hnSC huu hvv hww huv hvw hwu 0 0 1 (1/4) (1/4) (1/4) hCS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
      · refine distToLine3_eq_of_lincomb hd hr0 hnAB huu hvv hww huv hvw hwu (-1) 1 0 (-3/4) (1/4) (1/4) hBA
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
      · refine distToLine3_eq_of_lincomb hd hr0 hnBC huu hvv hww huv hvw hwu 0 (-1) 1 (1/4) (-3/4) (1/4) hCB
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
      · refine distToLine3_eq_of_lincomb hd hr0 hnCA huu hvv hww huv hvw hwu 1 0 (-1) (1/4) (1/4) (-3/4) hAC
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr0_sq
    · refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSA huu hvv hww huv hvw hwu 1 0 0 (3/4) (3/4) (3/4) hAS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSB huu hvv hww huv hvw hwu 0 1 0 (3/4) (3/4) (3/4) hBS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSC huu hvv hww huv hvw hwu 0 0 1 (3/4) (3/4) (3/4) hCS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnAB huu hvv hww huv hvw hwu (-1) 1 0 (-1/4) (3/4) (3/4) hBA
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnBC huu hvv hww huv hvw hwu 0 (-1) 1 (3/4) (-1/4) (3/4) hCB
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnCA huu hvv hww huv hvw hwu 1 0 (-1) (3/4) (3/4) (-1/4) hAC
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
    · refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSA huu hvv hww huv hvw hwu 1 0 0 (-5/4) (3/4) (3/4) hAS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSB huu hvv hww huv hvw hwu 0 1 0 (-5/4) (3/4) (3/4) hBS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSC huu hvv hww huv hvw hwu 0 0 1 (-5/4) (3/4) (3/4) hCS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnAB huu hvv hww huv hvw hwu (-1) 1 0 (-9/4) (3/4) (3/4) hBA
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnBC huu hvv hww huv hvw hwu 0 (-1) 1 (-5/4) (-1/4) (3/4) hCB
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnCA huu hvv hww huv hvw hwu 1 0 (-1) (-5/4) (3/4) (-1/4) hAC
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
    · refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSA huu hvv hww huv hvw hwu 1 0 0 (3/4) (-5/4) (3/4) hAS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSB huu hvv hww huv hvw hwu 0 1 0 (3/4) (-5/4) (3/4) hBS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSC huu hvv hww huv hvw hwu 0 0 1 (3/4) (-5/4) (3/4) hCS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnAB huu hvv hww huv hvw hwu (-1) 1 0 (-1/4) (-5/4) (3/4) hBA
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnBC huu hvv hww huv hvw hwu 0 (-1) 1 (3/4) (-9/4) (3/4) hCB
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnCA huu hvv hww huv hvw hwu 1 0 (-1) (3/4) (-5/4) (-1/4) hAC
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
    · refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSA huu hvv hww huv hvw hwu 1 0 0 (3/4) (3/4) (-5/4) hAS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSB huu hvv hww huv hvw hwu 0 1 0 (3/4) (3/4) (-5/4) hBS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnSC huu hvv hww huv hvw hwu 0 0 1 (3/4) (3/4) (-5/4) hCS
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnAB huu hvv hww huv hvw hwu (-1) 1 0 (-1/4) (3/4) (-5/4) hBA
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnBC huu hvv hww huv hvw hwu 0 (-1) 1 (3/4) (-1/4) (-5/4) hCB
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq
      · refine distToLine3_eq_of_lincomb hd (by linarith) hnCA huu hvv hww huv hvw hwu 1 0 (-1) (3/4) (3/4) (-9/4) hAC
          (by ext k; simp [O, O0, u, v, w]; ring) (by norm_num) hr3_sq

public theorem imo_1962_p7 : statement :=
  ⟨part_a, part_b⟩

end Imo1962P7
