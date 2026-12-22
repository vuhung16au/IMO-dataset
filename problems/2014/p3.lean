/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2014/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2014P3` -> `Imo2014P3`; `public theorem main`
-> `public theorem imo_2014_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Imo2014P3

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar dot product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- `X, Y, Z` are in counterclockwise order (strictly). -/
@[expose] public def orient (X Y Z : Plane) : Prop :=
  0 < cross (Y - X) (Z - X)

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `X` lies on the closed segment with endpoints `A` and `B`. -/
@[expose] public def onSegment (A B X : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = (1 - t) • A + t • B

/-- Strict interior membership in the triangle with vertices `A`, `B`, `C`,
expressed by positive barycentric coordinates summing to `1`. -/
@[expose] public def strictlyInsideTriangle (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `A, B, C, D` are the vertices of a strictly convex quadrilateral in
counterclockwise order. Each edge has the other two vertices strictly on its
left. -/
@[expose] public def ccwConvexQuadrilateral (A B C D : Plane) : Prop :=
  orient A B C ∧ orient A B D ∧
    orient B C D ∧ orient B C A ∧
      orient C D A ∧ orient C D B ∧
        orient D A B ∧ orient D A C

/-- `ABCD` is a strictly convex quadrilateral, in one of the two cyclic
orientations. -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  ccwConvexQuadrilateral A B C D ∨ ccwConvexQuadrilateral A D C B

/-- The unoriented angle `∠PQR` at the vertex `Q`, in radians. -/
@[expose] public noncomputable def angleAt (P Q R : Plane) : ℝ :=
  InnerProductGeometry.angle (P - Q) (R - Q)

/-- Complete statement of IMO 2014 Problem 3, in the coordinate model of the
Euclidean plane.

`convexQuadrilateral A B C D` encodes convexity and the cyclic order of the
vertices. The right angles `∠ABC = ∠CDA = 90°` are encoded by vanishing dot
products `(A-B)·(C-B) = 0` and `(C-D)·(A-D) = 0`. The point `H` is the foot of
the perpendicular from `A` to `BD`: it lies on line `BD` and `(A-H)·(B-D)=0`.
`S` and `T` lie on the closed sides `AB` and `AD`, and `H` lies strictly
inside triangle `SCT`. The two angle conditions are encoded by differences of
the corresponding unoriented angles being `π/2`. The conclusion says that
there is a centre `O` of the circumcircle of triangle `TSH` (the three points
are non-collinear) and that the radius `OH` is perpendicular to the direction
`B-D` of `BD`; since `H ∈ BD`, this is exactly the tangency of `BD` to the
circumcircle at `H`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D H S T : Plane,
    convexQuadrilateral A B C D →
    dot (A - B) (C - B) = 0 →
    dot (C - D) (A - D) = 0 →
    onLine B D H →
    dot (A - H) (B - D) = 0 →
    onSegment A B S →
    onSegment A D T →
    strictlyInsideTriangle H S C T →
    angleAt C H S - angleAt C S B = Real.pi / 2 →
    angleAt T H C - angleAt D T C = Real.pi / 2 →
    ∃ O : Plane,
      cross (S - T) (H - T) ≠ 0 ∧
        dist O T = dist O S ∧
          dist O S = dist O H ∧
            dot (B - D) (O - H) = 0

private lemma inner_eq_dot (u v : Plane) : inner ℝ u v = dot u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

private lemma dist_sq_eq_dot (O P : Plane) : dist O P ^ 2 = dot (O - P) (O - P) := by
  rw [dist_eq_norm, norm_sq_eq_dot]

private lemma dot_sq_add_cross_sq (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_dot, norm_sq_eq_dot]
  simp [dot, cross]
  ring

private lemma norm_mul_cos_angle (u v : Plane) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) = dot u v := by
  rw [InnerProductGeometry.cos_angle, inner_eq_dot]
  have h1 : ‖u‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)
  field_simp

private lemma norm_mul_sin_angle_sq (u v : Plane) (hu : u ≠ 0) (hv : v ≠ 0) :
    (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2 = cross u v ^ 2 := by
  have h1 : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      1 - Real.cos (InnerProductGeometry.angle u v) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)]
  calc (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) ^ 2
      = (‖u‖ * ‖v‖) ^ 2 * (1 - Real.cos (InnerProductGeometry.angle u v) ^ 2) := by rw [mul_pow, h1]
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v)) ^ 2 := by ring
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - dot u v ^ 2 := by rw [norm_mul_cos_angle u v hu hv]
    _ = cross u v ^ 2 := by linarith [dot_sq_add_cross_sq u v]

private lemma norm_mul_sin_angle_of_cross_neg (u v : Plane) (huv : cross u v < 0) :
    ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) = - cross u v := by
  have hu : u ≠ 0 := by rintro rfl; simp [cross] at huv
  have hv : v ≠ 0 := by rintro rfl; simp [cross] at huv
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)
  have hprod_nn : 0 ≤ ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by positivity
  have hsq := norm_mul_sin_angle_sq u v hu hv
  nlinarith

private lemma norm_mul_sin_angle_of_cross_pos (u v : Plane) (huv : 0 < cross u v) :
    ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) = cross u v := by
  have hu : u ≠ 0 := by rintro rfl; simp [cross] at huv
  have hv : v ≠ 0 := by rintro rfl; simp [cross] at huv
  have hsin_nn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)
  have hprod_nn : 0 ≤ ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by positivity
  have hsq := norm_mul_sin_angle_sq u v hu hv
  nlinarith

private lemma angle_sub_eq_pi_div_two_imp (u v x w : Plane)
    (hsgn : (cross u v < 0 ∧ cross x w < 0) ∨ (0 < cross u v ∧ 0 < cross x w))
    (hang : InnerProductGeometry.angle u v - InnerProductGeometry.angle x w = Real.pi / 2) :
    0 < dot x w ∧ dot u v * dot x w + cross u v * cross x w = 0 := by
  have huv_ne : cross u v ≠ 0 := by rcases hsgn with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hxw_ne : cross x w ≠ 0 := by rcases hsgn with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  have hu : u ≠ 0 := by rintro rfl; simp [cross] at huv_ne
  have hv : v ≠ 0 := by rintro rfl; simp [cross] at huv_ne
  have hx : x ≠ 0 := by rintro rfl; simp [cross] at hxw_ne
  have hw : w ≠ 0 := by rintro rfl; simp [cross] at hxw_ne
  have hcos_uv : ‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v) = dot u v :=
    norm_mul_cos_angle u v hu hv
  have hcos_xw : ‖x‖ * ‖w‖ * Real.cos (InnerProductGeometry.angle x w) = dot x w :=
    norm_mul_cos_angle x w hx hw
  have hsin_prod : (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) *
      (‖x‖ * ‖w‖ * Real.sin (InnerProductGeometry.angle x w)) = cross u v * cross x w := by
    rcases hsgn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [norm_mul_sin_angle_of_cross_neg u v h1, norm_mul_sin_angle_of_cross_neg x w h2]; ring
    · rw [norm_mul_sin_angle_of_cross_pos u v h1, norm_mul_sin_angle_of_cross_pos x w h2]
  have hcos_sub : Real.cos (InnerProductGeometry.angle u v) * Real.cos (InnerProductGeometry.angle x w) +
      Real.sin (InnerProductGeometry.angle u v) * Real.sin (InnerProductGeometry.angle x w) = 0 := by
    rw [← Real.cos_sub, hang, Real.cos_pi_div_two]
  have heq : dot u v * dot x w + cross u v * cross x w = 0 := by
    rw [← hcos_uv, ← hcos_xw, ← hsin_prod]
    calc (‖u‖ * ‖v‖ * Real.cos (InnerProductGeometry.angle u v)) *
            (‖x‖ * ‖w‖ * Real.cos (InnerProductGeometry.angle x w)) +
          (‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v)) *
            (‖x‖ * ‖w‖ * Real.sin (InnerProductGeometry.angle x w))
        = (‖u‖ * ‖v‖) * (‖x‖ * ‖w‖) *
            (Real.cos (InnerProductGeometry.angle u v) * Real.cos (InnerProductGeometry.angle x w) +
             Real.sin (InnerProductGeometry.angle u v) * Real.sin (InnerProductGeometry.angle x w)) := by ring
      _ = 0 := by rw [hcos_sub, mul_zero]
  refine ⟨?_, heq⟩
  have hθ2_nn : 0 ≤ InnerProductGeometry.angle x w := InnerProductGeometry.angle_nonneg x w
  have hθ1_le : InnerProductGeometry.angle u v ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hθ2_lt : InnerProductGeometry.angle x w < Real.pi / 2 := by
    by_contra h
    push Not at h
    have hθ1_eq : InnerProductGeometry.angle u v = Real.pi := le_antisymm hθ1_le (by linarith)
    rw [hθ1_eq, Real.sin_pi, mul_zero, zero_mul] at hsin_prod
    exact mul_ne_zero huv_ne hxw_ne hsin_prod.symm
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle x w) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ2_lt⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [← hcos_xw]
  positivity

private lemma perp_circ_sq (u v w : Plane) (h1 : dot u w = 0) (h2 : dot v w = dot v v) :
    cross u v ^ 2 * dot w w = dot u u * dot v v ^ 2 := by
  have hx : cross u v * w 0 = - (dot v v) * u 1 := by
    have : cross u v * w 0 = dot u w * v 1 - dot v w * u 1 := by simp [cross, dot]; ring
    rw [this, h1, h2]; ring
  have hy : cross u v * w 1 = dot v v * u 0 := by
    have : cross u v * w 1 = dot v w * u 0 - dot u w * v 0 := by simp [cross, dot]; ring
    rw [this, h1, h2]; ring
  calc cross u v ^ 2 * dot w w
      = (cross u v * w 0) ^ 2 + (cross u v * w 1) ^ 2 := by simp [dot]; ring
    _ = (- (dot v v) * u 1) ^ 2 + (dot v v * u 0) ^ 2 := by rw [hx, hy]
    _ = dot u u * dot v v ^ 2 := by simp [dot]; ring

private lemma thales_circ_sq (u v w : Plane) (h1 : dot u w = dot u u) (h2 : dot v w = dot v v) :
    cross u v ^ 2 * dot w w = dot u u * dot v v * dot (u - v) (u - v) := by
  have hx : cross u v * w 0 = dot u u * v 1 - dot v v * u 1 := by
    have : cross u v * w 0 = dot u w * v 1 - dot v w * u 1 := by simp [cross, dot]; ring
    rw [this, h1, h2]
  have hy : cross u v * w 1 = dot v v * u 0 - dot u u * v 0 := by
    have : cross u v * w 1 = dot v w * u 0 - dot u w * v 0 := by simp [cross, dot]; ring
    rw [this, h1, h2]
  calc cross u v ^ 2 * dot w w
      = (cross u v * w 0) ^ 2 + (cross u v * w 1) ^ 2 := by simp [dot]; ring
    _ = (dot u u * v 1 - dot v v * u 1) ^ 2 + (dot v v * u 0 - dot u u * v 0) ^ 2 := by rw [hx, hy]
    _ = dot u u * dot v v * dot (u - v) (u - v) := by simp [dot]; ring

private lemma circ_diameter_sq (A B C K M : Plane) (kA : ℝ)
    (hK : K - A = kA • (B - A))
    (hB : dot (A - B) (C - B) = 0)
    (hM : dot (K - M) (C - M) = 0) :
    cross (B - A) (M - K) ^ 2 * dot (K - C) (K - C) =
      dot (B - A) (B - A) * dot (M - K) (M - K) * dot (B - M) (B - M) := by
  by_cases hk : kA = 1
  · have hKB : K = B := by
      have : K - A = B - A := by rw [hK, hk, one_smul]
      exact sub_left_inj.mp this
    rw [hKB] at hM ⊢
    have h1 : dot (B - A) (C - B) = 0 := by simp [dot] at hB ⊢; linarith
    have h2 : dot (M - B) (C - B) = dot (M - B) (M - B) := by simp [dot] at hM ⊢; linarith
    have h3 := perp_circ_sq (B - A) (M - B) (C - B) h1 h2
    have hdot_eq : dot (B - C) (B - C) = dot (C - B) (C - B) := by simp [dot]; ring
    have hdot_eq2 : dot (B - M) (B - M) = dot (M - B) (M - B) := by simp [dot]; ring
    rw [hdot_eq, hdot_eq2, h3]; ring
  · have h1k : 1 - kA ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
    have hBK : B - K = (1 - kA) • (B - A) := by
      have : B - K = (B - A) - (K - A) := by abel
      rw [this, hK]; module
    have hu : dot (B - K) (C - K) = dot (B - K) (B - K) := by
      have hB' : dot (B - K) (C - B) = 0 := by
        rw [hBK]; simp [dot] at hB ⊢; linear_combination (1 - kA) * (-hB)
      simp [dot] at hB' ⊢; linarith
    have hv : dot (M - K) (C - K) = dot (M - K) (M - K) := by
      simp [dot] at hM ⊢; linarith
    have h3 := thales_circ_sq (B - K) (M - K) (C - K) hu hv
    have hcross : cross (B - K) (M - K) = (1 - kA) * cross (B - A) (M - K) := by
      rw [hBK]; simp [cross]; ring
    have hdotBK : dot (B - K) (B - K) = (1 - kA) ^ 2 * dot (B - A) (B - A) := by
      rw [hBK]; simp [dot]; ring
    have hdotKC : dot (K - C) (K - C) = dot (C - K) (C - K) := by simp [dot]; ring
    have hdotBM : dot (B - K - (M - K)) (B - K - (M - K)) = dot (B - M) (B - M) := by
      simp [dot]
    rw [hcross, hdotBK, hdotBM] at h3
    rw [hdotKC]
    have hsq : (1 - kA) ^ 2 ≠ 0 := pow_ne_zero 2 h1k
    apply mul_left_cancel₀ hsq
    linear_combination h3

private lemma exists_K_on_AB (A B C H S : Plane) (tS : ℝ)
    (htS0 : 0 ≤ tS) (htS1 : tS < 1) (hS : S = (1 - tS) • A + tS • B)
    (hsgn : (cross (C - H) (S - H) < 0 ∧ cross (C - S) (B - S) < 0) ∨
           (0 < cross (C - H) (S - H) ∧ 0 < cross (C - S) (B - S)))
    (hang : angleAt C H S - angleAt C S B = Real.pi / 2) :
    ∃ K : Plane, ∃ kA : ℝ,
      0 < kA ∧ 0 < kA - tS ∧ K - A = kA • (B - A) ∧
        dot (K - S) (K - S) = dot (K - C) (K - C) ∧
          dot (K - S) (K - S) = dot (K - H) (K - H) := by
  have ⟨hdot_pos, hrel⟩ := angle_sub_eq_pi_div_two_imp (C - H) (S - H) (C - S) (B - S) hsgn hang
  have hK_eq : dot (C - S) (C - S) * dot (S - H) (B - S) +
      dot (S - H) (S - H) * dot (C - S) (B - S) = 0 := by
    have hpoly : dot (C - S) (C - S) * dot (S - H) (B - S) +
        dot (S - H) (S - H) * dot (C - S) (B - S) =
        dot (C - H) (S - H) * dot (C - S) (B - S) +
        cross (C - H) (S - H) * cross (C - S) (B - S) := by
      have hCS : C - S = (C - H) - (S - H) := by abel
      rw [hCS]; simp [dot, cross]; ring
    rw [hpoly, hrel]
  have hCS_ne : C - S ≠ 0 := by
    intro h
    rcases hsgn with ⟨_, h2⟩ | ⟨_, h2⟩ <;> { rw [h] at h2; simp [cross] at h2 }
  have hCS_sq_pos : 0 < dot (C - S) (C - S) := by
    rw [← norm_sq_eq_dot]; exact sq_pos_of_pos (norm_pos_iff.mpr hCS_ne)
  let k : ℝ := dot (C - S) (C - S) / (2 * dot (C - S) (B - S))
  have hk_pos : 0 < k := div_pos hCS_sq_pos (by linarith)
  let K : Plane := S + k • (B - S)
  let kA : ℝ := tS + k * (1 - tS)
  refine ⟨K, kA, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · simp only [K, hS, kA]; ext i; simp; ring
  · have hKS : K - S = k • (B - S) := by simp [K]
    have hKC : K - C = k • (B - S) - (C - S) := by simp [K]; abel
    rw [hKS, hKC]
    have h2k : 2 * k * dot (C - S) (B - S) = dot (C - S) (C - S) := by
      simp only [k]; field_simp
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2k ⊢; linarith
  · have hKS : K - S = k • (B - S) := by simp [K]
    have hKH : K - H = k • (B - S) + (S - H) := by simp [K]; abel
    rw [hKS, hKH]
    have h2k : 2 * k * dot (S - H) (B - S) + dot (S - H) (S - H) = 0 := by
      have hne : 2 * dot (C - S) (B - S) ≠ 0 := by linarith
      apply mul_left_cancel₀ hne
      have hk_mul : k * (2 * dot (C - S) (B - S)) = dot (C - S) (C - S) := by
        simp only [k]; field_simp
      calc (2 * dot (C - S) (B - S)) * (2 * k * dot (S - H) (B - S) + dot (S - H) (S - H))
          = 2 * (k * (2 * dot (C - S) (B - S))) * dot (S - H) (B - S) +
              2 * dot (S - H) (S - H) * dot (C - S) (B - S) := by ring
        _ = 2 * (dot (C - S) (C - S) * dot (S - H) (B - S) +
              dot (S - H) (S - H) * dot (C - S) (B - S)) := by rw [hk_mul]; ring
        _ = (2 * dot (C - S) (B - S)) * 0 := by rw [hK_eq, mul_zero, mul_zero]
    simp only [dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h2k ⊢; linarith

private lemma ccw_orient_facts (A B C D H S T : Plane)
    (hconv : ccwConvexQuadrilateral A B C D)
    (hABC : dot (A - B) (C - B) = 0)
    (tS : ℝ) (htS1 : tS ≤ 1) (hS : S = (1 - tS) • A + tS • B)
    (tT : ℝ) (htT1 : tT ≤ 1) (hT : T = (1 - tT) • A + tT • D)
    (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1)
    (hH : H = α • S + β • C + γ • T)
    (hang1 : angleAt C H S - angleAt C S B = Real.pi / 2)
    (hang2 : angleAt T H C - angleAt D T C = Real.pi / 2)
    (htS0 : 0 ≤ tS) (htT0 : 0 ≤ tT) :
    (0 < cross (B - A) (C - A) ∧
     0 < cross (B - A) (D - A) ∧
     cross (D - A) (C - A) < 0 ∧
     B - A ≠ 0 ∧ D - A ≠ 0 ∧ B - D ≠ 0 ∧
     tS < 1 ∧ tT < 1 ∧
     cross (S - C) (T - C) < 0 ∧
     cross (C - H) (S - H) < 0 ∧
     0 < cross (C - H) (T - H) ∧
     cross (C - S) (B - S) < 0 ∧
     0 < cross (C - T) (D - T)) := by
  rcases hconv with ⟨hABC_o, hABD_o, hBCD_o, _hBCA_o, hCDA_o, _hCDB_o, hDAB_o, hDAC_o⟩
  have hcross_ABC : 0 < cross (B - A) (C - A) := hABC_o
  have hcross_BAD : 0 < cross (B - A) (D - A) := by
    have h : 0 < cross (A - D) (B - D) := hDAB_o
    have heq : cross (B - A) (D - A) = cross (A - D) (B - D) := by simp [cross]; ring
    linarith
  have hcross_DAC : cross (D - A) (C - A) < 0 := by
    have h : 0 < cross (A - D) (C - D) := hDAC_o
    have heq : cross (D - A) (C - A) = - cross (A - D) (C - D) := by simp [cross]; ring
    linarith
  have hBA_ne : B - A ≠ 0 := by intro h; rw [h] at hcross_ABC; simp [cross] at hcross_ABC
  have hDA_ne : D - A ≠ 0 := by intro h; rw [h] at hcross_BAD; simp [cross] at hcross_BAD
  have hBD_ne : B - D ≠ 0 := by
    intro h
    have hBD : B = D := sub_eq_zero.mp h
    rw [hBD] at hcross_BAD
    simp [cross] at hcross_BAD
    linarith
  have hcross_AC_DC : cross (A - C) (D - C) < 0 := by
    have h : 0 < cross (D - C) (A - C) := hCDA_o
    have heq : cross (A - C) (D - C) = - cross (D - C) (A - C) := by simp [cross]; ring
    linarith
  have hcross_BC_AC : cross (B - C) (A - C) < 0 := by
    have heq : cross (B - C) (A - C) = - cross (B - A) (C - A) := by simp [cross]; ring
    linarith
  have hcross_BC_DC : cross (B - C) (D - C) < 0 := by
    have h : 0 < cross (C - B) (D - B) := hBCD_o
    have heq : cross (B - C) (D - C) = - cross (C - B) (D - B) := by simp [cross]; ring
    linarith
  have hSC_TC_formula : cross (S - C) (T - C) =
      (1 - tS) * tT * cross (A - C) (D - C) +
      tS * (1 - tT) * cross (B - C) (A - C) +
      tS * tT * cross (B - C) (D - C) := by
    have hS_C : S - C = (1 - tS) • (A - C) + tS • (B - C) := by rw [hS]; ext i; simp; ring
    have hT_C : T - C = (1 - tT) • (A - C) + tT • (D - C) := by rw [hT]; ext i; simp; ring
    rw [hS_C, hT_C]; simp [cross]; ring
  have hCHS_formula : cross (C - H) (S - H) = γ * cross (S - C) (T - C) := by
    have hCH_eq : C - H = α • (C - S) + γ • (C - T) := by
      calc C - H = (α + β + γ) • C - H := by rw [hsum, one_smul]
        _ = α • (C - S) + γ • (C - T) := by rw [hH]; module
    have hSH_eq : S - H = β • (S - C) + γ • (S - T) := by
      calc S - H = (α + β + γ) • S - H := by rw [hsum, one_smul]
        _ = β • (S - C) + γ • (S - T) := by rw [hH]; module
    rw [hCH_eq, hSH_eq]; simp [cross]
    calc (α * (C 0 - S 0) + γ * (C 0 - T 0)) * (β * (S 1 - C 1) + γ * (S 1 - T 1)) -
        (α * (C 1 - S 1) + γ * (C 1 - T 1)) * (β * (S 0 - C 0) + γ * (S 0 - T 0))
        = γ * (α + β + γ) * ((S 0 - C 0) * (T 1 - C 1) - (S 1 - C 1) * (T 0 - C 0)) := by ring
      _ = γ * ((S 0 - C 0) * (T 1 - C 1) - (S 1 - C 1) * (T 0 - C 0)) := by rw [hsum, mul_one]
  have hTHC_formula : cross (T - H) (C - H) = α * cross (S - C) (T - C) := by
    have hTH_eq : T - H = α • (T - S) + β • (T - C) := by
      calc T - H = (α + β + γ) • T - H := by rw [hsum, one_smul]
        _ = α • (T - S) + β • (T - C) := by rw [hH]; module
    have hCH_eq : C - H = α • (C - S) + γ • (C - T) := by
      calc C - H = (α + β + γ) • C - H := by rw [hsum, one_smul]
        _ = α • (C - S) + γ • (C - T) := by rw [hH]; module
    rw [hTH_eq, hCH_eq]; simp [cross]
    calc (α * (T 0 - S 0) + β * (T 0 - C 0)) * (α * (C 1 - S 1) + γ * (C 1 - T 1)) -
        (α * (T 1 - S 1) + β * (T 1 - C 1)) * (α * (C 0 - S 0) + γ * (C 0 - T 0))
        = α * (α + β + γ) * ((S 0 - C 0) * (T 1 - C 1) - (S 1 - C 1) * (T 0 - C 0)) := by ring
      _ = α * ((S 0 - C 0) * (T 1 - C 1) - (S 1 - C 1) * (T 0 - C 0)) := by rw [hsum, mul_one]
  have hnot_both_zero : ¬ (tS = 0 ∧ tT = 0) := by
    rintro ⟨rfl, rfl⟩
    have hS_eq : S = A := by rw [hS]; simp
    have hT_eq : T = A := by rw [hT]; simp
    have hCH : C - H = (1 - β) • (C - A) := by
      calc C - H = (α + β + γ) • C - (α • A + β • C + γ • A) := by rw [hsum, one_smul, hH, hS_eq, hT_eq]
        _ = (1 - β) • (C - A) := by rw [show 1 - β = α + γ by linarith]; module
    have hSH : S - H = (-β) • (C - A) := by
      calc S - H = (α + β + γ) • A - (α • A + β • C + γ • A) := by rw [hsum, one_smul, hS_eq, hH, hS_eq, hT_eq]
        _ = (-β) • (C - A) := by module
    have hCA_ne : C - A ≠ 0 := by intro h; rw [h] at hcross_ABC; simp [cross] at hcross_ABC
    have h1β : 0 < 1 - β := by linarith
    have hang_pi : angleAt C H S = Real.pi := by
      rw [angleAt]
      have hcos : Real.cos (InnerProductGeometry.angle (C - H) (S - H)) = -1 := by
        rw [InnerProductGeometry.cos_angle, inner_eq_dot, hCH, hSH]
        have hnorm1 : ‖(1 - β) • (C - A)‖ = (1 - β) * ‖C - A‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1β.le]
        have hnorm2 : ‖(-β) • (C - A)‖ = β * ‖C - A‖ := by
          rw [norm_smul, norm_neg, Real.norm_of_nonneg hβ.le]
        rw [hnorm1, hnorm2]
        have hdot_CA : dot ((1 - β) • (C - A)) ((-β) • (C - A)) = -((1 - β) * β) * ‖C - A‖ ^ 2 := by
          rw [norm_sq_eq_dot]; simp [dot]; ring
        rw [hdot_CA]
        have hCA_norm : ‖C - A‖ ≠ 0 := norm_ne_zero_iff.mpr hCA_ne
        field_simp
      have hle := InnerProductGeometry.angle_le_pi (C - H) (S - H)
      have hnn := InnerProductGeometry.angle_nonneg (C - H) (S - H)
      exact Real.strictAntiOn_cos.injOn ⟨hnn, hle⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩
        (by rw [hcos, Real.cos_pi])
    have hang2' : angleAt C S B = Real.pi / 2 := by linarith
    have hdot_CAB : dot (C - A) (B - A) = 0 := by
      rw [← norm_mul_cos_angle (C - A) (B - A) hCA_ne hBA_ne]
      have : InnerProductGeometry.angle (C - A) (B - A) = Real.pi / 2 := by
        simpa [angleAt, hS_eq] using hang2'
      rw [this, Real.cos_pi_div_two, mul_zero]
    have hBA_zero : dot (B - A) (B - A) = 0 := by simp [dot] at hABC hdot_CAB ⊢; linarith
    have hBA_norm : ‖B - A‖ ^ 2 = 0 := by rw [norm_sq_eq_dot, hBA_zero]
    exact hBA_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hBA_norm))
  have htS_lt : tS < 1 := by
    by_contra h
    push Not at h
    have htS1' : tS = 1 := le_antisymm htS1 h
    have hS_eq : S = B := by rw [hS, htS1']; simp
    have hang_sb : angleAt C S B = Real.pi / 2 := by
      simp [angleAt, hS_eq, InnerProductGeometry.angle_zero_right]
    have hang_chs : angleAt C H S = Real.pi := by linarith
    have hcross_zero : cross (C - H) (S - H) = 0 := by
      have h1 := dot_sq_add_cross_sq (C - H) (S - H)
      by_cases hCH : C - H = 0
      · rw [hCH]; simp [cross]
      · by_cases hSH : S - H = 0
        · rw [hSH]; simp [cross]
        · have hcos : dot (C - H) (S - H) = - (‖C - H‖ * ‖S - H‖) := by
            rw [← norm_mul_cos_angle (C - H) (S - H) hCH hSH,
              show InnerProductGeometry.angle (C - H) (S - H) = Real.pi from hang_chs, Real.cos_pi]; ring
          rw [hcos] at h1
          exact sq_eq_zero_iff.mp (by linarith)
    rw [hSC_TC_formula, htS1'] at hCHS_formula
    have h1 : (1 - tT) * cross (B - C) (A - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hcross_BC_AC.le
    have h2 : tT * cross (B - C) (D - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htT0 hcross_BC_DC.le
    have hneg : 1 * (1 - tT) * cross (B - C) (A - C) + 1 * tT * cross (B - C) (D - C) < 0 := by
      rcases eq_or_lt_of_le htT0 with rfl | htT_pos
      · linarith
      · have : tT * cross (B - C) (D - C) < 0 := mul_neg_of_pos_of_neg htT_pos hcross_BC_DC
        linarith
    have hlt : γ * ((1 - 1) * tT * cross (A - C) (D - C) + 1 * (1 - tT) * cross (B - C) (A - C) +
        1 * tT * cross (B - C) (D - C)) < 0 := by
      rw [sub_self, zero_mul, zero_mul, zero_add]
      exact mul_neg_of_pos_of_neg hγ hneg
    linarith
  have htT_lt : tT < 1 := by
    by_contra h
    push Not at h
    have htT1' : tT = 1 := le_antisymm htT1 h
    have hT_eq : T = D := by rw [hT, htT1']; simp
    have hang_dt : angleAt D T C = Real.pi / 2 := by
      simp [angleAt, hT_eq, InnerProductGeometry.angle_zero_left]
    have hang_thc : angleAt T H C = Real.pi := by linarith
    have hcross_zero : cross (T - H) (C - H) = 0 := by
      have h1 := dot_sq_add_cross_sq (T - H) (C - H)
      by_cases hTH : T - H = 0
      · rw [hTH]; simp [cross]
      · by_cases hCH : C - H = 0
        · rw [hCH]; simp [cross]
        · have hcos : dot (T - H) (C - H) = - (‖T - H‖ * ‖C - H‖) := by
            rw [← norm_mul_cos_angle (T - H) (C - H) hTH hCH,
              show InnerProductGeometry.angle (T - H) (C - H) = Real.pi from hang_thc, Real.cos_pi]; ring
          rw [hcos] at h1
          exact sq_eq_zero_iff.mp (by linarith)
    rw [hSC_TC_formula, htT1'] at hTHC_formula
    have h1 : (1 - tS) * cross (A - C) (D - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hcross_AC_DC.le
    have h2 : tS * cross (B - C) (D - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htS0 hcross_BC_DC.le
    have hneg : (1 - tS) * 1 * cross (A - C) (D - C) + tS * 1 * cross (B - C) (D - C) < 0 := by
      rcases eq_or_lt_of_le htS0 with rfl | htS_pos
      · linarith
      · have : tS * cross (B - C) (D - C) < 0 := mul_neg_of_pos_of_neg htS_pos hcross_BC_DC
        linarith
    have hlt : α * ((1 - tS) * 1 * cross (A - C) (D - C) + tS * (1 - 1) * cross (B - C) (A - C) +
        tS * 1 * cross (B - C) (D - C)) < 0 := by
      rw [sub_self, mul_zero, zero_mul, add_zero]
      exact mul_neg_of_pos_of_neg hα hneg
    linarith
  have hcross_SC_TC : cross (S - C) (T - C) < 0 := by
    rw [hSC_TC_formula]
    have h1 : (1 - tS) * tT * cross (A - C) (D - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) htT0) hcross_AC_DC.le
    have h2 : tS * (1 - tT) * cross (B - C) (A - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htS0 (by linarith)) hcross_BC_AC.le
    have h3 : tS * tT * cross (B - C) (D - C) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg htS0 htT0) hcross_BC_DC.le
    rcases eq_or_lt_of_le htS0 with rfl | htS_pos
    · have htT_pos : 0 < tT := lt_of_le_of_ne htT0 (fun h => hnot_both_zero ⟨rfl, h.symm⟩)
      have h1' : (1 - 0) * tT * cross (A - C) (D - C) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hcross_AC_DC
      linarith
    · have h2' : tS * (1 - tT) * cross (B - C) (A - C) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos htS_pos (by linarith)) hcross_BC_AC
      linarith
  have hcross_CHS : cross (C - H) (S - H) < 0 := by
    rw [hCHS_formula]; exact mul_neg_of_pos_of_neg hγ hcross_SC_TC
  have hcross_THC : cross (T - H) (C - H) < 0 := by
    rw [hTHC_formula]; exact mul_neg_of_pos_of_neg hα hcross_SC_TC
  have hcross_CHT : 0 < cross (C - H) (T - H) := by
    have : cross (C - H) (T - H) = - cross (T - H) (C - H) := by simp [cross]; ring
    linarith
  have hcross_CSB : cross (C - S) (B - S) < 0 := by
    have hBS : B - S = (1 - tS) • (B - A) := by rw [hS]; ext i; simp; ring
    have hCS : C - S = (C - A) - tS • (B - A) := by rw [hS]; ext i; simp; ring
    have : cross (C - S) (B - S) = - (1 - tS) * cross (B - A) (C - A) := by
      rw [hBS, hCS]; simp [cross]; ring
    rw [this]; nlinarith
  have hcross_CTD : 0 < cross (C - T) (D - T) := by
    have hDT : D - T = (1 - tT) • (D - A) := by rw [hT]; ext i; simp; ring
    have hCT : C - T = (C - A) - tT • (D - A) := by rw [hT]; ext i; simp; ring
    have : cross (C - T) (D - T) = - (1 - tT) * cross (D - A) (C - A) := by
      rw [hDT, hCT]; simp [cross]; ring
    rw [this]; nlinarith
  exact ⟨hcross_ABC, hcross_BAD, hcross_DAC, hBA_ne, hDA_ne, hBD_ne, htS_lt, htT_lt,
    hcross_SC_TC, hcross_CHS, hcross_CHT, hcross_CSB, hcross_CTD⟩

private lemma on_AH_perp_bisector (A B H K S O : Plane) (kA tS t : ℝ)
    (h2kA_pos : 0 < 2 * kA - tS)
    (ht : t = kA / (2 * kA - tS))
    (hO : O = A + t • (H - A))
    (hKA : K - A = kA • (B - A))
    (hSA : S - A = tS • (B - A))
    (hK_SH : dot (K - S) (K - S) = dot (K - H) (K - H)) :
    dist O S = dist O H := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
  have hdiff : dot (O - S) (O - S) - dot (O - H) (O - H) = 2 * dot (O - K) (H - S) := by
    have : dot (O - S) (O - S) - dot (O - H) (O - H) - 2 * dot (O - K) (H - S) =
        dot (K - S) (K - S) - dot (K - H) (K - H) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  suffices h : dot (O - K) (H - S) = 0 by linarith
  apply mul_left_cancel₀ h2kA_pos.ne'
  have hOK : (2 * kA - tS) • (O - K) = kA • (H - A) - (kA * (2 * kA - tS)) • (B - A) := by
    ext i
    have hKa_i : K i = A i + kA * (B i - A i) := by
      have := congrArg (fun p : Plane => p i) hKA
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this; linarith
    have hOi : O i = A i + t * (H i - A i) := by
      rw [hO]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hOi, hKa_i, ht]
    field_simp [h2kA_pos.ne']
    ring
  have hHS : H - S = (H - A) - tS • (B - A) := by
    rw [show H - S = (H - A) - (S - A) by abel, hSA]
  have hK_SH' : 2 * kA * dot (B - A) (H - A) - dot (H - A) (H - A) +
      (tS ^ 2 - 2 * kA * tS) * dot (B - A) (B - A) = 0 := by
    have hKS_eq : K - S = (kA - tS) • (B - A) := by
      rw [show K - S = (K - A) - (S - A) by abel, hKA, hSA]; module
    have hKH_eq : K - H = kA • (B - A) - (H - A) := by
      rw [show K - H = (K - A) - (H - A) by abel, hKA]
    rw [hKS_eq, hKH_eq] at hK_SH
    have hring : (2 * kA * dot (B - A) (H - A) - dot (H - A) (H - A) +
        (tS ^ 2 - 2 * kA * tS) * dot (B - A) (B - A)) =
        dot ((kA - tS) • (B - A)) ((kA - tS) • (B - A)) -
        dot (kA • (B - A) - (H - A)) (kA • (B - A) - (H - A)) := by
      simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  calc (2 * kA - tS) * dot (O - K) (H - S)
      = dot ((2 * kA - tS) • (O - K)) (H - S) := by simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring
    _ = dot (kA • (H - A) - (kA * (2 * kA - tS)) • (B - A)) ((H - A) - tS • (B - A)) := by
        rw [hOK, hHS]
    _ = - kA * (2 * kA * dot (B - A) (H - A) - dot (H - A) (H - A) +
          (tS ^ 2 - 2 * kA * tS) * dot (B - A) (B - A)) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    _ = (2 * kA - tS) * 0 := by rw [hK_SH', mul_zero, mul_zero]

private lemma main_ccw (A B C D H S T : Plane)
    (hconv : ccwConvexQuadrilateral A B C D)
    (hABC : dot (A - B) (C - B) = 0)
    (hCDA : dot (C - D) (A - D) = 0)
    (_hH_line : onLine B D H)
    (hH_perp : dot (A - H) (B - D) = 0)
    (hS_seg : onSegment A B S)
    (hT_seg : onSegment A D T)
    (hH_tri : strictlyInsideTriangle H S C T)
    (hang1 : angleAt C H S - angleAt C S B = Real.pi / 2)
    (hang2 : angleAt T H C - angleAt D T C = Real.pi / 2) :
    ∃ O : Plane,
      cross (S - T) (H - T) ≠ 0 ∧
        dist O T = dist O S ∧
          dist O S = dist O H ∧
            dot (B - D) (O - H) = 0 := by
  rcases hS_seg with ⟨tS, htS0, htS1, hS⟩
  rcases hT_seg with ⟨tT, htT0, htT1, hT⟩
  rcases hH_tri with ⟨α, β, γ, hα, hβ, hγ, hsum, hH⟩
  obtain ⟨hcross_ABC, hcross_BAD, hcross_DAC, hBA_ne, hDA_ne, hBD_ne, htS_lt, htT_lt,
      hcross_SC_TC, hcross_CHS, hcross_CHT, hcross_CSB, hcross_CTD⟩ :=
    ccw_orient_facts A B C D H S T hconv hABC tS htS1 hS tT htT1 hT α β γ hα hβ hγ hsum hH
      hang1 hang2 htS0 htT0
  obtain ⟨K, kA, hkA_pos, hkAtS_pos, hKA, hK_SC, hK_SH⟩ :=
    exists_K_on_AB A B C H S tS htS0 htS_lt hS (Or.inl ⟨hcross_CHS, hcross_CSB⟩) hang1
  have hang2' : angleAt C H T - angleAt C T D = Real.pi / 2 := by
    simpa only [angleAt, InnerProductGeometry.angle_comm] using hang2
  obtain ⟨L, lA, hlA_pos, hlAtT_pos, hLA, hL_TC, hL_TH⟩ :=
    exists_K_on_AB A D C H T tT htT0 htT_lt hT (Or.inr ⟨hcross_CHT, hcross_CTD⟩) hang2'
  -- Midpoint M of HC
  let M : Plane := (1 / 2 : ℝ) • (H + C)
  have hKM_perp : dot (K - M) (C - M) = 0 := by
    have h1 : dot (K - C) (K - C) = dot (K - H) (K - H) := hK_SC.symm.trans hK_SH
    have h2 : dot (K - M) (C - M) = (1 / 4 : ℝ) * (dot (K - H) (K - H) - dot (K - C) (K - C)) := by
      simp only [M, dot, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    linarith
  have hLM_perp : dot (L - M) (C - M) = 0 := by
    have h1 : dot (L - C) (L - C) = dot (L - H) (L - H) := hL_TC.symm.trans hL_TH
    have h2 : dot (L - M) (C - M) = (1 / 4 : ℝ) * (dot (L - H) (L - H) - dot (L - C) (L - C)) := by
      simp only [M, dot, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
    linarith
  have hBM_DM : dot (B - M) (B - M) = dot (D - M) (D - M) := by
    simp only [M, dot, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hABC hCDA hH_perp ⊢
    linear_combination hABC - hCDA + hH_perp
  -- Non-degeneracy of K, L, M
  have hcross_KL : 0 < cross (K - A) (L - A) := by
    have : cross (K - A) (L - A) = kA * lA * cross (B - A) (D - A) := by
      rw [hKA, hLA]; simp [cross]; ring
    rw [this]
    exact mul_pos (mul_pos hkA_pos hlA_pos) hcross_BAD
  have hKL_ne : L - K ≠ 0 := by
    intro h
    have hLK : L - A = K - A := by
      have : L = K := sub_eq_zero.mp h
      rw [this]
    rw [hLK] at hcross_KL
    simp [cross] at hcross_KL; linarith
  have hS_A : S - A = tS • (B - A) := by rw [hS]; ext i; simp; ring
  have hT_A : T - A = tT • (D - A) := by rw [hT]; ext i; simp; ring
  have hH_A : H - A = α • (S - A) + β • (C - A) + γ • (T - A) := by
    calc H - A = H - (α + β + γ) • A := by rw [hsum, one_smul]
      _ = α • (S - A) + β • (C - A) + γ • (T - A) := by rw [hH]; module
  have hcross_BA_H : 0 < cross (B - A) (H - A) := by
    have : cross (B - A) (H - A) =
        β * cross (B - A) (C - A) + γ * tT * cross (B - A) (D - A) := by
      rw [hH_A, hS_A, hT_A]; simp [cross]; ring
    rw [this]
    have h1 : 0 < β * cross (B - A) (C - A) := mul_pos hβ hcross_ABC
    have h2 : 0 ≤ γ * tT * cross (B - A) (D - A) := mul_nonneg (mul_nonneg hγ.le htT0) hcross_BAD.le
    linarith
  have hcross_BA_M : 0 < cross (B - A) (M - A) := by
    have hM_A : M - A = (1 / 2 : ℝ) • ((H - A) + (C - A)) := by
      simp only [M]; ext i; simp; ring
    have : cross (B - A) (M - A) = (1 / 2 : ℝ) * (cross (B - A) (H - A) + cross (B - A) (C - A)) := by
      rw [hM_A]; simp [cross]; ring
    linarith
  have hMK_ne : M - K ≠ 0 := by
    intro h
    have hMA : M - A = K - A := by
      have : M = K := sub_eq_zero.mp h
      rw [this]
    rw [hMA, hKA] at hcross_BA_M
    simp [cross] at hcross_BA_M; linarith
  have hcross_DA_H : cross (D - A) (H - A) < 0 := by
    have : cross (D - A) (H - A) =
        - α * tS * cross (B - A) (D - A) + β * cross (D - A) (C - A) := by
      rw [hH_A, hS_A, hT_A]; simp [cross]; ring
    rw [this]
    have h1 : 0 ≤ α * tS * cross (B - A) (D - A) := mul_nonneg (mul_nonneg hα.le htS0) hcross_BAD.le
    have h2 : β * cross (D - A) (C - A) < 0 := mul_neg_of_pos_of_neg hβ hcross_DAC
    linarith
  have hcross_DA_M : cross (D - A) (M - A) < 0 := by
    have hM_A : M - A = (1 / 2 : ℝ) • ((H - A) + (C - A)) := by
      simp only [M]; ext i; simp; ring
    have : cross (D - A) (M - A) = (1 / 2 : ℝ) * (cross (D - A) (H - A) + cross (D - A) (C - A)) := by
      rw [hM_A]; simp [cross]; ring
    linarith
  have hML_ne : M - L ≠ 0 := by
    intro h
    have hMA : M - A = L - A := by
      have : M = L := sub_eq_zero.mp h
      rw [this]
    rw [hMA, hLA] at hcross_DA_M
    simp [cross] at hcross_DA_M; linarith
  -- M lies on line KL: M - K = μ • (L - K)
  have hCM_ne : C - M ≠ 0 := by
    intro h
    have hCH_eq : C = H := by
      have : C - M = (1 / 2 : ℝ) • (C - H) := by simp only [M]; ext i; simp; ring
      rw [h] at this
      have h0 : C - H = 0 := by
        ext i
        have hi := congrArg (fun p : Plane => p i) this
        simp only [PiLp.zero_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hi ⊢
        linarith
      exact sub_eq_zero.mp h0
    rw [hCH_eq] at hcross_CHS
    simp [cross] at hcross_CHS
  have hcross_MK_LK : cross (M - K) (L - K) = 0 := by
    have hLK_perp : dot (L - K) (C - M) = 0 := by
      have : dot (L - K) (C - M) = dot (L - M) (C - M) - dot (K - M) (C - M) := by simp [dot]; ring
      rw [this, hLM_perp, hKM_perp, sub_self]
    have hMK_perp : dot (M - K) (C - M) = 0 := by
      have : dot (M - K) (C - M) = - dot (K - M) (C - M) := by simp [dot]; ring
      rw [this, hKM_perp, neg_zero]
    have hx : cross (M - K) (L - K) * (C - M) 0 = 0 := by
      have : cross (M - K) (L - K) * (C - M) 0 =
          dot (M - K) (C - M) * (L - K) 1 - dot (L - K) (C - M) * (M - K) 1 := by
        simp [cross, dot]; ring
      rw [this, hMK_perp, hLK_perp]; ring
    have hy : cross (M - K) (L - K) * (C - M) 1 = 0 := by
      have : cross (M - K) (L - K) * (C - M) 1 =
          dot (L - K) (C - M) * (M - K) 0 - dot (M - K) (C - M) * (L - K) 0 := by
        simp [cross, dot]; ring
      rw [this, hMK_perp, hLK_perp]; ring
    by_contra h
    have hc0 : (C - M) 0 = 0 := (mul_eq_zero.mp hx).resolve_left h
    have hc1 : (C - M) 1 = 0 := (mul_eq_zero.mp hy).resolve_left h
    apply hCM_ne
    ext i; fin_cases i <;> assumption
  have hLK_dot_pos : 0 < dot (L - K) (L - K) := by
    rw [← norm_sq_eq_dot]; exact sq_pos_of_pos (norm_pos_iff.mpr hKL_ne)
  let μ : ℝ := dot (M - K) (L - K) / dot (L - K) (L - K)
  have hMK_eq : M - K = μ • (L - K) := by
    ext i
    have hmul : (M - K) i * dot (L - K) (L - K) = dot (M - K) (L - K) * (L - K) i := by
      fin_cases i
      · simp [dot, cross] at hcross_MK_LK ⊢; linear_combination (L 1 - K 1) * hcross_MK_LK
      · simp [dot, cross] at hcross_MK_LK ⊢; linear_combination -(L 0 - K 0) * hcross_MK_LK
    simp only [μ, PiLp.smul_apply, smul_eq_mul]
    have hne : dot (L - K) (L - K) ≠ 0 := hLK_dot_pos.ne'
    field_simp
    linarith
  have hμ0 : μ ≠ 0 := by
    intro h; rw [h, zero_smul] at hMK_eq; exact hMK_ne hMK_eq
  have hμ1 : μ ≠ 1 := by
    intro h
    have : M - L = 0 := by
      have : M - L = (M - K) - (L - K) := by abel
      rw [this, hMK_eq, h, one_smul, sub_self]
    exact hML_ne this
  -- Circle diameter identities
  have hcirc1 := circ_diameter_sq A B C K M kA hKA hABC hKM_perp
  have hCDA' : dot (A - D) (C - D) = 0 := by simp [dot] at hCDA ⊢; linarith
  have hcirc2 := circ_diameter_sq A D C L M lA hLA hCDA' hLM_perp
  have hML_eq : M - L = (μ - 1) • (L - K) := by
    have : M - L = (M - K) - (L - K) := by abel
    rw [this, hMK_eq]; module
  have hcirc1' : cross (B - A) (L - K) ^ 2 * dot (K - C) (K - C) =
      dot (B - A) (B - A) * dot (L - K) (L - K) * dot (B - M) (B - M) := by
    have h1 : cross (B - A) (M - K) = μ * cross (B - A) (L - K) := by
      rw [hMK_eq]; simp [cross]; ring
    have h2 : dot (M - K) (M - K) = μ ^ 2 * dot (L - K) (L - K) := by
      rw [hMK_eq]; simp [dot]; ring
    rw [h1, h2] at hcirc1
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ0)
    linear_combination hcirc1
  have hcirc2' : cross (D - A) (L - K) ^ 2 * dot (L - C) (L - C) =
      dot (D - A) (D - A) * dot (L - K) (L - K) * dot (D - M) (D - M) := by
    have h1 : cross (D - A) (M - L) = (μ - 1) * cross (D - A) (L - K) := by
      rw [hML_eq]; simp [cross]; ring
    have h2 : dot (M - L) (M - L) = (μ - 1) ^ 2 * dot (L - K) (L - K) := by
      rw [hML_eq]; simp [dot]; ring
    rw [h1, h2] at hcirc2
    apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hμ1))
    linear_combination hcirc2
  have hcirc1'' : cross (K - A) (L - A) ^ 2 * dot (K - C) (K - C) =
      dot (K - A) (K - A) * dot (L - K) (L - K) * dot (B - M) (B - M) := by
    have h1 : cross (K - A) (L - A) = kA * cross (B - A) (L - K) := by
      have : cross (K - A) (L - A) = cross (K - A) (L - K) := by
        rw [show L - A = (L - K) + (K - A) by abel]; simp [cross]; ring
      rw [this, hKA]; simp [cross]; ring
    have h2 : dot (K - A) (K - A) = kA ^ 2 * dot (B - A) (B - A) := by
      rw [hKA]; simp [dot]; ring
    rw [h1, h2]
    linear_combination kA ^ 2 * hcirc1'
  have hcirc2'' : cross (K - A) (L - A) ^ 2 * dot (L - C) (L - C) =
      dot (L - A) (L - A) * dot (L - K) (L - K) * dot (D - M) (D - M) := by
    have h1 : cross (K - A) (L - A) = lA * cross (D - A) (L - K) := by
      have : cross (K - A) (L - A) = cross (L - A) (L - K) := by
        rw [show K - A = (L - A) - (L - K) by abel]; simp [cross]; ring
      rw [this, hLA]; simp [cross]; ring
    have h2 : dot (L - A) (L - A) = lA ^ 2 * dot (D - A) (D - A) := by
      rw [hLA]; simp [dot]; ring
    rw [h1, h2]
    linear_combination lA ^ 2 * hcirc2'
  have hBM_pos : 0 < dot (B - M) (B - M) := by
    by_contra h
    have h0 : dot (B - M) (B - M) = 0 := le_antisymm (not_lt.mp h) (by rw [← norm_sq_eq_dot]; positivity)
    have h1 : dot (D - M) (D - M) = 0 := hBM_DM.symm.trans h0
    have hBM0 : B - M = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sq_eq_dot, h0]))
    have hDM0 : D - M = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sq_eq_dot, h1]))
    apply hBD_ne
    have : B - D = (B - M) - (D - M) := by abel
    rw [this, hBM0, hDM0, sub_zero]
  have hratio_sq : dot (K - C) (K - C) * dot (L - A) (L - A) =
      dot (K - A) (K - A) * dot (L - C) (L - C) := by
    have hbig : (cross (K - A) (L - A) ^ 2 * dot (L - K) (L - K) * dot (B - M) (B - M)) *
        (dot (K - C) (K - C) * dot (L - A) (L - A)) =
        (cross (K - A) (L - A) ^ 2 * dot (L - K) (L - K) * dot (B - M) (B - M)) *
        (dot (K - A) (K - A) * dot (L - C) (L - C)) := by
      calc (cross (K - A) (L - A) ^ 2 * dot (L - K) (L - K) * dot (B - M) (B - M)) *
            (dot (K - C) (K - C) * dot (L - A) (L - A))
          = (cross (K - A) (L - A) ^ 2 * dot (K - C) (K - C)) *
              (dot (L - A) (L - A) * dot (L - K) (L - K) * dot (B - M) (B - M)) := by ring
        _ = (dot (K - A) (K - A) * dot (L - K) (L - K) * dot (B - M) (B - M)) *
              (cross (K - A) (L - A) ^ 2 * dot (L - C) (L - C)) := by
              rw [hcirc1'', hBM_DM, ← hcirc2'']
        _ = (cross (K - A) (L - A) ^ 2 * dot (L - K) (L - K) * dot (B - M) (B - M)) *
              (dot (K - A) (K - A) * dot (L - C) (L - C)) := by ring
    have hfac_ne : cross (K - A) (L - A) ^ 2 * dot (L - K) (L - K) * dot (B - M) (B - M) ≠ 0 := by
      positivity
    exact mul_left_cancel₀ hfac_ne hbig
  -- Convert to norms: (kA - tS) * lA = kA * (lA - tT)
  have hKH_norm : ‖K - H‖ = (kA - tS) * ‖B - A‖ := by
    have hKS_eq : K - S = (kA - tS) • (B - A) := by
      rw [show K - S = (K - A) - (S - A) by abel, hKA, hS_A]; module
    have hnorm_sq : ‖K - H‖ ^ 2 = ((kA - tS) * ‖B - A‖) ^ 2 := by
      rw [norm_sq_eq_dot, ← hK_SH, hKS_eq]
      rw [← norm_sq_eq_dot, norm_smul, Real.norm_of_nonneg hkAtS_pos.le, mul_pow]
    have hkAtS : 0 ≤ (kA - tS) * ‖B - A‖ := mul_nonneg hkAtS_pos.le (norm_nonneg _)
    exact (sq_eq_sq₀ (norm_nonneg _) hkAtS).mp hnorm_sq
  have hLH_norm : ‖L - H‖ = (lA - tT) * ‖D - A‖ := by
    have hLT_eq : L - T = (lA - tT) • (D - A) := by
      rw [show L - T = (L - A) - (T - A) by abel, hLA, hT_A]; module
    have hnorm_sq : ‖L - H‖ ^ 2 = ((lA - tT) * ‖D - A‖) ^ 2 := by
      rw [norm_sq_eq_dot, ← hL_TH, hLT_eq]
      rw [← norm_sq_eq_dot, norm_smul, Real.norm_of_nonneg hlAtT_pos.le, mul_pow]
    have hlAtT : 0 ≤ (lA - tT) * ‖D - A‖ := mul_nonneg hlAtT_pos.le (norm_nonneg _)
    exact (sq_eq_sq₀ (norm_nonneg _) hlAtT).mp hnorm_sq
  have hKA_norm : ‖K - A‖ = kA * ‖B - A‖ := by
    rw [hKA, norm_smul, Real.norm_of_nonneg hkA_pos.le]
  have hLA_norm : ‖L - A‖ = lA * ‖D - A‖ := by
    rw [hLA, norm_smul, Real.norm_of_nonneg hlA_pos.le]
  have hratio_kl : (kA - tS) * lA = kA * (lA - tT) := by
    have h1 : ‖K - H‖ ^ 2 * ‖L - A‖ ^ 2 = ‖K - A‖ ^ 2 * ‖L - H‖ ^ 2 := by
      rw [norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot, norm_sq_eq_dot]
      rw [← hK_SH, hK_SC, ← hL_TH, hL_TC]
      exact hratio_sq
    rw [hKH_norm, hLA_norm, hKA_norm, hLH_norm] at h1
    have hBA_pos : 0 < ‖B - A‖ := norm_pos_iff.mpr hBA_ne
    have hDA_pos : 0 < ‖D - A‖ := norm_pos_iff.mpr hDA_ne
    have h2 : ((kA - tS) * lA * (‖B - A‖ * ‖D - A‖)) ^ 2 =
        (kA * (lA - tT) * (‖B - A‖ * ‖D - A‖)) ^ 2 := by
      linear_combination h1
    have h3 : (kA - tS) * lA * (‖B - A‖ * ‖D - A‖) = kA * (lA - tT) * (‖B - A‖ * ‖D - A‖) := by
      have ha : 0 ≤ (kA - tS) * lA * (‖B - A‖ * ‖D - A‖) := by positivity
      have hb : 0 ≤ kA * (lA - tT) * (‖B - A‖ * ‖D - A‖) := by positivity
      exact (sq_eq_sq₀ ha hb).mp h2
    exact mul_right_cancel₀ (mul_ne_zero hBA_pos.ne' hDA_pos.ne') h3
  -- Define O on AH
  have h2kA_pos : 0 < 2 * kA - tS := by linarith
  have h2lA_pos : 0 < 2 * lA - tT := by linarith
  let t : ℝ := kA / (2 * kA - tS)
  have ht_alt : t = lA / (2 * lA - tT) := by
    simp only [t]
    rw [div_eq_div_iff h2kA_pos.ne' h2lA_pos.ne']
    linarith
  let O : Plane := A + t • (H - A)
  have hOS_OH : dist O S = dist O H :=
    on_AH_perp_bisector A B H K S O kA tS t h2kA_pos rfl rfl hKA hS_A hK_SH
  have hOT_OH : dist O T = dist O H :=
    on_AH_perp_bisector A D H L T O lA tT t h2lA_pos ht_alt rfl hLA hT_A hL_TH
  refine ⟨O, ?_, hOT_OH.trans hOS_OH.symm, hOS_OH, ?_⟩
  · have hHT : H - T = α • (S - T) + β • (C - T) := by
      calc H - T = H - (α + β + γ) • T := by rw [hsum, one_smul]
        _ = α • (S - T) + β • (C - T) := by rw [hH]; module
    have hcross_ST_HT : cross (S - T) (H - T) = - β * cross (S - C) (T - C) := by
      rw [hHT]; simp [cross]; ring
    rw [hcross_ST_HT]
    exact ne_of_gt (mul_pos_of_neg_of_neg (by linarith) hcross_SC_TC)
  · have hOH : O - H = (1 - t) • (A - H) := by
      simp only [O]; ext i; simp; ring
    rw [hOH]
    have : dot (B - D) ((1 - t) • (A - H)) = (1 - t) * dot (A - H) (B - D) := by
      simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hH_perp, mul_zero]

public theorem imo_2014_p3 : statement := by
  intro A B C D H S T hconv hABC hCDA hH_line hH_perp hS hT hH_tri hang1 hang2
  rcases hconv with hccw | hcw
  · exact main_ccw A B C D H S T hccw hABC hCDA hH_line hH_perp hS hT hH_tri hang1 hang2
  · have hCB : dot (A - D) (C - D) = 0 := by simp [dot] at hCDA ⊢; linarith
    have hAB : dot (C - B) (A - B) = 0 := by simp [dot] at hABC ⊢; linarith
    have hH_line' : onLine D B H := by
      rcases hH_line with ⟨t, ht⟩
      refine ⟨1 - t, ?_⟩
      rw [ht]; ext i; simp; ring
    have hH_perp' : dot (A - H) (D - B) = 0 := by simp [dot] at hH_perp ⊢; linarith
    have hH_tri' : strictlyInsideTriangle H T C S := by
      rcases hH_tri with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
      exact ⟨γ, β, α, hγ, hβ, hα, by linarith, by ext i; simp; ring⟩
    have hang1' : angleAt C H T - angleAt C T D = Real.pi / 2 := by
      simpa only [angleAt, InnerProductGeometry.angle_comm] using hang2
    have hang2' : angleAt S H C - angleAt B S C = Real.pi / 2 := by
      rw [angleAt, angleAt, InnerProductGeometry.angle_comm (S - H) (C - H),
        InnerProductGeometry.angle_comm (B - S) (C - S)]
      exact hang1
    obtain ⟨O, hcross, hOT, hOS, hperp⟩ :=
      main_ccw A D C B H T S hcw hCB hAB hH_line' hH_perp' hT hS hH_tri' hang1' hang2'
    refine ⟨O, ?_, hOT.symm, hOT.trans hOS, ?_⟩
    · intro h
      apply hcross
      simp [cross] at h ⊢; linarith
    · simp [dot] at hperp ⊢; linarith

end Imo2014P3
