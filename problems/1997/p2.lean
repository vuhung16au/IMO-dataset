/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1997/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1997P2` -> `Imo1997P2`; `public theorem main`
-> `public theorem imo_1997_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

namespace Imo1997P2

/-- The Euclidean plane with Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- The non-oriented angle at `V` between the rays `VX` and `VY`, in radians.
Thus `angleAt V X Y` is the angle `∠XVY`. The official angles at `A`, `B`, `C`
are therefore `angleAt A B C`, `angleAt B A C`, and `angleAt C A B`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`: it is
equidistant from `A`, `B`, and `C`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- `U` is an interior point of the arc `BC` of the circumcircle that does not
contain `A`. The first clause puts `U` on the circle through `A,B,C` with
centre `O`. The strict sign condition says that `U` and `A` lie on opposite
sides of the chord `BC`; this is exactly the open arc `BC` opposite `A`, and
it excludes the endpoints `B` and `C`. -/
@[expose] public noncomputable def onArcBCNotA
    (O A B C U : Plane) : Prop :=
  dist U O = dist O A ∧
    cross (C - B) (U - B) * cross (C - B) (A - B) < 0

/-- Complete statement of IMO 1997 Problem 2, in the coordinate model of the
Euclidean plane.

`ABC` is a non-degenerate triangle whose angle at `A` is smallest; this is
encoded as `∠BAC ≤ ∠ABC` and `∠BAC ≤ ∠ACB` (the word "smallest" is read as
"a minimum", so ties are allowed). `O` is the circumcentre and `U` is an
interior point of the arc `BC` not containing `A`. The point `V` is the
intersection of the perpendicular bisector of `AB` with the line `AU`
(characterized by `VA = VB` and `V ∈ AU`), and `W` is the analogous
intersection for `AC`. The point `T` is the intersection of the lines `BV`
and `CW`. The conclusion is `AU = TB + TC`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C : Plane,
    noncollinear A B C →
    angleAt A B C ≤ angleAt B A C →
    angleAt A B C ≤ angleAt C A B →
    ∀ O : Plane, isCircumcenter O A B C →
    ∀ U : Plane, onArcBCNotA O A B C U →
    ∀ V W T : Plane,
      onLine A U V →
      dist V A = dist V B →
      onLine A U W →
      dist W A = dist W C →
      onLine B V T →
      onLine C W T →
      dist A U = dist T B + dist T C

section Proof

private noncomputable def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp]
private lemma mkP_zero (x y : ℝ) : mkP x y 0 = x := rfl

@[simp]
private lemma mkP_one (x y : ℝ) : mkP x y 1 = y := rfl

private lemma plane_ext {P Q : Plane} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_plane (P : Plane) : ‖P‖ ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (P Q : Plane) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp

private lemma inner_plane (P Q : Plane) :
    inner ℝ P Q = P 0 * Q 0 + P 1 * Q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_mkP_unit (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ‖mkP x y‖ = 1 := by
  have hsq : ‖mkP x y‖ ^ 2 = 1 := by
    rw [norm_sq_plane, mkP_zero, mkP_one, h]
  nlinarith [norm_nonneg (mkP x y)]

private lemma exists_angle_on_unit_circle {P : Plane} (hP : ‖P‖ = 1)
    (hne : P ≠ mkP 1 0) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧ P = mkP (Real.cos θ) (Real.sin θ) := by
  have hsq : P 0 ^ 2 + P 1 ^ 2 = 1 := by
    rw [← norm_sq_plane, hP, one_pow]
  have hx_le : P 0 ≤ 1 := by nlinarith [sq_nonneg (P 1)]
  have hx_ge : -1 ≤ P 0 := by nlinarith [sq_nonneg (P 1)]
  have hx_lt : P 0 < 1 := by
    rcases lt_or_eq_of_le hx_le with h | h
    · exact h
    · exfalso
      apply hne
      have hy : P 1 = 0 := by nlinarith
      exact plane_ext h hy
  let α := Real.arccos (P 0)
  have hα_pos : 0 < α := Real.arccos_pos.mpr hx_lt
  have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos α = P 0 := Real.cos_arccos hx_ge hx_le
  have hsin_sq : Real.sin α ^ 2 = P 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq α
    rw [hcos] at this
    linarith
  have hsin_nn : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le hα_le
  by_cases hy : 0 ≤ P 1
  · refine ⟨α, hα_pos, by linarith [Real.pi_pos], ?_⟩
    have hsin : Real.sin α = P 1 := by nlinarith
    exact plane_ext hcos.symm hsin.symm
  · have hy_lt : P 1 < 0 := not_le.mp hy
    refine ⟨2 * Real.pi - α, by linarith [Real.pi_pos], by linarith, ?_⟩
    have hsin : Real.sin α = -P 1 := by nlinarith
    apply plane_ext
    · rw [mkP_zero, Real.cos_two_pi_sub, hcos]
    · rw [mkP_one, Real.sin_two_pi_sub, hsin, neg_neg]

private lemma norm_diff_unit_circle {x y : ℝ} (h0 : 0 ≤ y - x) (hpi : y - x ≤ Real.pi) :
    ‖mkP (Real.cos (2 * y)) (Real.sin (2 * y)) -
      mkP (Real.cos (2 * x)) (Real.sin (2 * x))‖ = 2 * Real.sin (y - x) := by
  have hsin_nn : 0 ≤ Real.sin (y - x) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have hsq : ‖mkP (Real.cos (2 * y)) (Real.sin (2 * y)) -
      mkP (Real.cos (2 * x)) (Real.sin (2 * x))‖ ^ 2 = (2 * Real.sin (y - x)) ^ 2 := by
    rw [norm_sq_plane]
    simp only [PiLp.sub_apply, mkP_zero, mkP_one]
    have h1 := Real.sin_sq_add_cos_sq (2 * y)
    have h2 := Real.sin_sq_add_cos_sq (2 * x)
    have h3 : Real.cos (2 * y - 2 * x) =
        Real.cos (2 * y) * Real.cos (2 * x) + Real.sin (2 * y) * Real.sin (2 * x) :=
      Real.cos_sub (2 * y) (2 * x)
    have h4 : Real.cos (2 * (y - x)) = 1 - 2 * Real.sin (y - x) ^ 2 := by
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (y - x)]; ring
    have h5 : 2 * y - 2 * x = 2 * (y - x) := by ring
    rw [h5] at h3
    nlinarith
  nlinarith [norm_nonneg (mkP (Real.cos (2 * y)) (Real.sin (2 * y)) -
    mkP (Real.cos (2 * x)) (Real.sin (2 * x)))]

private noncomputable def sim (O A : Plane) (R : ℝ) (P : Plane) : Plane :=
  let ax := R⁻¹ * (A 0 - O 0)
  let ay := R⁻¹ * (A 1 - O 1)
  let px := R⁻¹ * (P 0 - O 0)
  let py := R⁻¹ * (P 1 - O 1)
  mkP (ax * px + ay * py) (-ay * px + ax * py)

private lemma sim_A {O A : Plane} {R : ℝ} (hR : 0 < R) (hOA : dist O A = R) :
    sim O A R A = mkP 1 0 := by
  have hsq : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_plane O A
    rw [hOA] at this
    linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  apply plane_ext
  · simp only [sim, mkP_zero]
    field_simp
    linarith
  · simp only [sim, mkP_one]
    ring

private lemma norm_sim {O A : Plane} {R : ℝ} (hR : 0 < R) (hOA : dist O A = R) (P : Plane) :
    ‖sim O A R P‖ = R⁻¹ * dist P O := by
  have hsq : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_plane O A
    rw [hOA] at this
    linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hnsq : ‖sim O A R P‖ ^ 2 = (R⁻¹ * dist P O) ^ 2 := by
    rw [norm_sq_plane, mul_pow, dist_sq_plane]
    simp only [sim, mkP_zero, mkP_one]
    have key : (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (P 1 - O 1))) ^ 2 +
        (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 1 - O 1))) ^ 2 =
        (R⁻¹) ^ 2 * ((R⁻¹) ^ 2 * ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2)) *
          ((P 0 - O 0) ^ 2 + (P 1 - O 1) ^ 2) := by ring
    rw [key, hsq]
    field_simp
  have hnn : 0 ≤ R⁻¹ * dist P O := mul_nonneg (inv_nonneg.mpr hR.le) dist_nonneg
  nlinarith [norm_nonneg (sim O A R P)]

private lemma dist_sim {O A : Plane} {R : ℝ} (hR : 0 < R) (hOA : dist O A = R) (P Q : Plane) :
    dist (sim O A R P) (sim O A R Q) = R⁻¹ * dist P Q := by
  have hsq : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_plane O A
    rw [hOA] at this
    linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hdsq : dist (sim O A R P) (sim O A R Q) ^ 2 = (R⁻¹ * dist P Q) ^ 2 := by
    rw [dist_sq_plane, mul_pow, dist_sq_plane]
    simp only [sim, mkP_zero, mkP_one]
    have key : ((R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (P 1 - O 1))) -
        (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (Q 1 - O 1)))) ^ 2 +
        ((-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 1 - O 1))) -
        (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (Q 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 1 - O 1)))) ^ 2 =
        (R⁻¹) ^ 2 * ((R⁻¹) ^ 2 * ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2)) *
          ((P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2) := by ring
    rw [key, hsq]
    field_simp
  have hnn : 0 ≤ R⁻¹ * dist P Q := mul_nonneg (inv_nonneg.mpr hR.le) dist_nonneg
  nlinarith [dist_nonneg (x := sim O A R P) (y := sim O A R Q)]

private lemma cross_sim {O A : Plane} {R : ℝ} (hR : 0 < R) (hOA : dist O A = R)
    (P Q S : Plane) :
    cross (sim O A R P - sim O A R Q) (sim O A R S - sim O A R Q) =
      R⁻¹ ^ 2 * cross (P - Q) (S - Q) := by
  have hsq : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_plane O A
    rw [hOA] at this
    linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  simp only [cross, sim, PiLp.sub_apply, mkP_zero, mkP_one]
  have key : ((R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 0 - O 0)) +
        R⁻¹ * (A 1 - O 1) * (R⁻¹ * (P 1 - O 1))) -
      (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 0 - O 0)) +
        R⁻¹ * (A 1 - O 1) * (R⁻¹ * (Q 1 - O 1)))) *
      ((-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (S 0 - O 0)) +
        R⁻¹ * (A 0 - O 0) * (R⁻¹ * (S 1 - O 1))) -
      (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (Q 0 - O 0)) +
        R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 1 - O 1)))) -
      ((-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (P 0 - O 0)) +
        R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 1 - O 1))) -
      (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (Q 0 - O 0)) +
        R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 1 - O 1)))) *
      ((R⁻¹ * (A 0 - O 0) * (R⁻¹ * (S 0 - O 0)) +
        R⁻¹ * (A 1 - O 1) * (R⁻¹ * (S 1 - O 1))) -
      (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 0 - O 0)) +
        R⁻¹ * (A 1 - O 1) * (R⁻¹ * (Q 1 - O 1)))) =
      (R⁻¹) ^ 2 * ((R⁻¹) ^ 2 * ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2)) *
        ((P 0 - Q 0) * (S 1 - Q 1) - (P 1 - Q 1) * (S 0 - Q 0)) := by ring
  rw [key, hsq]
  field_simp

private lemma onLine_sim {O A : Plane} {R : ℝ} (P Q X : Plane)
    (h : onLine P Q X) : onLine (sim O A R P) (sim O A R Q) (sim O A R X) := by
  rcases h with ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  apply plane_ext <;>
  · simp only [sim, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      mkP_zero, mkP_one]
    ring

private lemma angleAt_sim {O A : Plane} {R : ℝ} (hR : 0 < R) (hOA : dist O A = R)
    (P Q S : Plane) :
    angleAt (sim O A R P) (sim O A R Q) (sim O A R S) = angleAt P Q S := by
  have hsq : (A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2 = R ^ 2 := by
    have := dist_sq_plane O A
    rw [hOA] at this
    linarith
  have hR0 : R ≠ 0 := ne_of_gt hR
  simp only [angleAt, InnerProductGeometry.angle]
  have hn1 : ‖sim O A R Q - sim O A R P‖ = R⁻¹ * ‖Q - P‖ := by
    simpa only [← dist_eq_norm] using dist_sim hR hOA Q P
  have hn2 : ‖sim O A R S - sim O A R P‖ = R⁻¹ * ‖S - P‖ := by
    simpa only [← dist_eq_norm] using dist_sim hR hOA S P
  have hi : inner ℝ (sim O A R Q - sim O A R P) (sim O A R S - sim O A R P) =
      R⁻¹ ^ 2 * inner ℝ (Q - P) (S - P) := by
    rw [inner_plane, inner_plane]
    simp only [sim, PiLp.sub_apply, mkP_zero, mkP_one]
    have key : ((R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (Q 1 - O 1))) -
        (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (P 1 - O 1)))) *
        ((R⁻¹ * (A 0 - O 0) * (R⁻¹ * (S 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (S 1 - O 1))) -
        (R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 1 - O 1) * (R⁻¹ * (P 1 - O 1)))) +
        ((-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (Q 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (Q 1 - O 1))) -
        (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 1 - O 1)))) *
        ((-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (S 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (S 1 - O 1))) -
        (-(R⁻¹ * (A 1 - O 1)) * (R⁻¹ * (P 0 - O 0)) +
          R⁻¹ * (A 0 - O 0) * (R⁻¹ * (P 1 - O 1)))) =
        (R⁻¹) ^ 2 * ((R⁻¹) ^ 2 * ((A 0 - O 0) ^ 2 + (A 1 - O 1) ^ 2)) *
          ((Q 0 - P 0) * (S 0 - P 0) + (Q 1 - P 1) * (S 1 - P 1)) := by ring
    rw [key, hsq]
    field_simp
  rw [hi, hn1, hn2]
  congr 1
  field_simp

private lemma cross_unit_1 (γ φ : ℝ) :
    cross (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) - mkP 1 0)
      (mkP (Real.cos (2 * φ)) (Real.sin (2 * φ)) - mkP 1 0) =
      4 * Real.sin γ * Real.sin φ * Real.sin (φ - γ) := by
  simp only [cross, PiLp.sub_apply, mkP_zero, mkP_one]
  rw [show Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 by
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq γ]; ring,
    show Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 by
      rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]; ring,
    Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub]
  ring

private lemma cross_unit_3 (γ φ φC : ℝ) :
    cross (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
      (mkP (Real.cos (2 * φ)) (Real.sin (2 * φ)) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) =
      -4 * Real.sin (φC - γ) * Real.sin (φ - γ) * Real.sin (φC - φ) := by
  have hcross : cross (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
      (mkP (Real.cos (2 * φ)) (Real.sin (2 * φ)) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) =
      Real.sin (2 * φ - 2 * φC) + Real.sin (2 * φC - 2 * γ) + Real.sin (2 * γ - 2 * φ) := by
    simp only [cross, PiLp.sub_apply, mkP_zero, mkP_one]
    rw [Real.sin_sub (2 * φ) (2 * φC), Real.sin_sub (2 * φC) (2 * γ), Real.sin_sub (2 * γ) (2 * φ)]
    ring
  rw [hcross]
  set a := φC - γ
  set b := φ - γ
  have h1 : 2 * φ - 2 * φC = -(2 * (a - b)) := by dsimp [a, b]; ring
  have h2 : 2 * φC - 2 * γ = 2 * a := by dsimp [a]; ring
  have h3 : 2 * γ - 2 * φ = -(2 * b) := by dsimp [b]; ring
  have h4 : φC - φ = a - b := by dsimp [a, b]; ring
  rw [h1, h2, h3, h4, Real.sin_neg, Real.sin_neg,
    Real.sin_two_mul (a - b), Real.sin_two_mul a, Real.sin_two_mul b,
    Real.sin_sub a b, Real.cos_sub a b]
  have ha : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
  have hb : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
  linear_combination (2 * Real.cos b * Real.sin b) * ha - (2 * Real.sin a * Real.cos a) * hb

private lemma angle_unit_A {γ φC : ℝ} (hγ0 : 0 < γ) (hγC : γ < φC) (hCpi : φC < Real.pi) :
    angleAt (mkP 1 0) (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
      (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) = φC - γ := by
  have hcos : Real.cos (angleAt (mkP 1 0) (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
      (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)))) = Real.cos (φC - γ) := by
    rw [angleAt, InnerProductGeometry.cos_angle]
    have hnB : ‖mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) - mkP 1 0‖ = 2 * Real.sin γ := by
      simpa using norm_diff_unit_circle (x := 0) (y := γ) (by linarith) (by linarith)
    have hnC : ‖mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) - mkP 1 0‖ = 2 * Real.sin φC := by
      simpa using norm_diff_unit_circle (x := 0) (y := φC) (by linarith) (by linarith)
    have hi : inner ℝ (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) - mkP 1 0)
        (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) - mkP 1 0) =
        4 * Real.sin γ * Real.sin φC * Real.cos (φC - γ) := by
      rw [inner_plane]
      simp only [PiLp.sub_apply, mkP_zero, mkP_one]
      rw [show Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq γ]; ring,
        show Real.cos (2 * φC) = 1 - 2 * Real.sin φC ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φC]; ring,
        Real.sin_two_mul, Real.sin_two_mul, Real.cos_sub]
      ring
    rw [hnB, hnC, hi]
    have hsinγ : Real.sin γ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith))
    have hsinC : Real.sin φC ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) hCpi)
    field_simp
    ring
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by linarith, by linarith⟩ hcos

private lemma angle_unit_B {γ φC : ℝ} (hγ0 : 0 < γ) (hγC : γ < φC) (hCpi : φC < Real.pi) :
    angleAt (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) (mkP 1 0)
      (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) = Real.pi - φC := by
  have hcos : Real.cos (angleAt (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) (mkP 1 0)
      (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)))) = Real.cos (Real.pi - φC) := by
    rw [angleAt, InnerProductGeometry.cos_angle, Real.cos_pi_sub]
    have hnA : ‖mkP 1 0 - mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))‖ = 2 * Real.sin γ := by
      rw [norm_sub_rev]
      simpa using norm_diff_unit_circle (x := 0) (y := γ) (by linarith) (by linarith)
    have hnC : ‖mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))‖ = 2 * Real.sin (φC - γ) :=
      norm_diff_unit_circle (x := γ) (y := φC) (by linarith) (by linarith)
    have hi : inner ℝ (mkP 1 0 - mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
        (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) -
          mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) =
        -4 * Real.sin γ * Real.sin (φC - γ) * Real.cos φC := by
      rw [inner_plane]
      simp only [PiLp.sub_apply, mkP_zero, mkP_one]
      rw [show Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq γ]; ring,
        show Real.cos (2 * φC) = 1 - 2 * Real.sin φC ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φC]; ring,
        Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub]
      have hγ : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
      have hC : Real.sin φC ^ 2 + Real.cos φC ^ 2 = 1 := Real.sin_sq_add_cos_sq φC
      linear_combination (4 * Real.sin γ ^ 2) * hγ - (4 * Real.sin γ ^ 2) * hC
    rw [hnA, hnC, hi]
    have hsinγ : Real.sin γ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hγ0 (by linarith))
    have hsinA : Real.sin (φC - γ) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    field_simp
    ring
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by linarith, by linarith⟩ hcos

private lemma angle_unit_C {γ φC : ℝ} (hγ0 : 0 < γ) (hγC : γ < φC) (hCpi : φC < Real.pi) :
    angleAt (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) (mkP 1 0)
      (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))) = γ := by
  have hcos : Real.cos (angleAt (mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) (mkP 1 0)
      (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))) = Real.cos γ := by
    rw [angleAt, InnerProductGeometry.cos_angle]
    have hnA : ‖mkP 1 0 - mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))‖ = 2 * Real.sin φC := by
      rw [norm_sub_rev]
      simpa using norm_diff_unit_circle (x := 0) (y := φC) (by linarith) (by linarith)
    have hnB : ‖mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) -
        mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))‖ = 2 * Real.sin (φC - γ) := by
      rw [norm_sub_rev]
      exact norm_diff_unit_circle (x := γ) (y := φC) (by linarith) (by linarith)
    have hi : inner ℝ (mkP 1 0 - mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)))
        (mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) -
          mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) =
        4 * Real.sin φC * Real.sin (φC - γ) * Real.cos γ := by
      rw [inner_plane]
      simp only [PiLp.sub_apply, mkP_zero, mkP_one]
      rw [show Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq γ]; ring,
        show Real.cos (2 * φC) = 1 - 2 * Real.sin φC ^ 2 by
          rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φC]; ring,
        Real.sin_two_mul, Real.sin_two_mul, Real.sin_sub]
      have hγ : Real.sin γ ^ 2 + Real.cos γ ^ 2 = 1 := Real.sin_sq_add_cos_sq γ
      have hC : Real.sin φC ^ 2 + Real.cos φC ^ 2 = 1 := Real.sin_sq_add_cos_sq φC
      linear_combination (4 * Real.sin φC ^ 2) * hC - (4 * Real.sin φC ^ 2) * hγ
    rw [hnA, hnB, hi]
    have hsinC : Real.sin φC ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) hCpi)
    have hsinA : Real.sin (φC - γ) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    field_simp
    ring
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨by linarith, by linarith⟩ hcos

private lemma bisector_inter_on_reflected_line {θ φ : ℝ}
    (hsinθ : Real.sin θ ≠ 0) (hsinφ : Real.sin φ ≠ 0) (hcos : Real.cos (φ - θ) ≠ 0)
    {X : Plane}
    (hX1 : onLine (mkP 1 0) (mkP (Real.cos (2 * φ)) (Real.sin (2 * φ))) X)
    (hX2 : dist X (mkP 1 0) = dist X (mkP (Real.cos (2 * θ)) (Real.sin (2 * θ)))) :
    ∃ t : ℝ, t ≠ 0 ∧
      X = mkP (Real.cos (2 * θ)) (Real.sin (2 * θ)) +
        t • (mkP (Real.cos (2 * (θ - φ))) (Real.sin (2 * (θ - φ))) -
          mkP (Real.cos (2 * θ)) (Real.sin (2 * θ))) := by
  set A := mkP 1 0
  set P := mkP (Real.cos (2 * θ)) (Real.sin (2 * θ))
  set U := mkP (Real.cos (2 * φ)) (Real.sin (2 * φ))
  set U' := mkP (Real.cos (2 * (θ - φ))) (Real.sin (2 * (θ - φ)))
  rcases hX1 with ⟨t, rfl⟩
  have hsq : dist (A + t • (U - A)) A ^ 2 = dist (A + t • (U - A)) P ^ 2 := by rw [hX2]
  have hd1 : dist (A + t • (U - A)) A ^ 2 = t ^ 2 * ‖U - A‖ ^ 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hd2 : dist (A + t • (U - A)) P ^ 2 =
      ‖P - A‖ ^ 2 - 2 * t * inner ℝ (P - A) (U - A) + t ^ 2 * ‖U - A‖ ^ 2 := by
    rw [dist_eq_norm]
    have hvec : A + t • (U - A) - P = t • (U - A) - (P - A) := by abel
    rw [hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, real_inner_comm (P - A) (U - A)]
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hlin : 2 * t * inner ℝ (P - A) (U - A) = ‖P - A‖ ^ 2 := by linarith
  have hPnorm : ‖P - A‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
    rw [norm_sq_plane]
    simp only [P, A, PiLp.sub_apply, mkP_zero, mkP_one]
    rw [show Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]; ring,
      Real.sin_two_mul]
    have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    linear_combination (4 * Real.sin θ ^ 2) * hθ
  have hinner : inner ℝ (P - A) (U - A) = 4 * Real.sin θ * Real.sin φ * Real.cos (φ - θ) := by
    rw [inner_plane]
    simp only [P, A, U, PiLp.sub_apply, mkP_zero, mkP_one]
    rw [show Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]; ring,
      show Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]; ring,
      Real.sin_two_mul, Real.sin_two_mul, Real.cos_sub]
    ring
  have ht : t = Real.sin θ / (2 * Real.sin φ * Real.cos (φ - θ)) := by
    rw [hPnorm, hinner] at hlin
    field_simp at hlin ⊢
    nlinarith
  have ht0 : t ≠ 0 := by
    rw [ht]
    exact div_ne_zero hsinθ (mul_ne_zero (mul_ne_zero (by norm_num) hsinφ) hcos)
  refine ⟨t, ht0, ?_⟩
  rw [ht]
  apply plane_ext
  · simp only [A, P, U, U', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, mkP_zero]
    field_simp
    rw [show Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq θ]; ring,
      show Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]; ring,
      show Real.cos (2 * (θ - φ)) = 1 - 2 * Real.sin (θ - φ) ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (θ - φ)]; ring,
      Real.cos_sub, Real.sin_sub]
    have hθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    ring_nf
    rw [hθ, hφ]
    ring
  · simp only [A, P, U, U', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, mkP_one]
    field_simp
    rw [Real.sin_two_mul θ, Real.sin_two_mul φ, Real.sin_two_mul (θ - φ),
      Real.cos_sub φ θ, Real.sin_sub θ φ, Real.cos_sub θ φ]
    have hθ : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    have hφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    ring_nf
    rw [hθ, hφ]
    ring

private lemma T0_eq_CU2 (γ φ φC : ℝ) (hcos : Real.cos (φC - γ) ≠ 0) (hsin : Real.sin φ ≠ 0) :
    let α := φC - γ
    let s := Real.sin (φ - α) / (2 * Real.cos α * Real.sin φ)
    let B := mkP (Real.cos (2 * γ)) (Real.sin (2 * γ))
    let C := mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))
    let U1 := mkP (Real.cos (2 * (γ - φ))) (Real.sin (2 * (γ - φ)))
    let U2 := mkP (Real.cos (2 * (φC - φ))) (Real.sin (2 * (φC - φ)))
    B + s • (U1 - B) = C + (1 - s) • (U2 - C) := by
  intro α s B C U1 U2
  have hcosα : Real.cos α ≠ 0 := hcos
  have hs1 : 1 - s = Real.sin (φ + α) / (2 * Real.cos α * Real.sin φ) := by
    dsimp [s]
    rw [Real.sin_add, Real.sin_sub]
    field_simp
    ring
  have h1 : (1 - s) + s * Real.cos (2 * φ) -
      (s * Real.cos (2 * α) + (1 - s) * Real.cos (2 * (α - φ))) = 0 := by
    rw [hs1]
    dsimp [s]
    rw [show Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]; ring,
      show Real.cos (2 * α) = 1 - 2 * Real.sin α ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq α]; ring,
      show Real.cos (2 * (α - φ)) = 1 - 2 * Real.sin (α - φ) ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (α - φ)]; ring,
      Real.sin_add, Real.sin_sub φ α, Real.sin_sub α φ]
    field_simp
    have hα : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    ring_nf
    rw [show Real.cos α ^ 3 = Real.cos α * Real.cos α ^ 2 by ring,
      show Real.cos φ ^ 3 = Real.cos φ * Real.cos φ ^ 2 by ring, hα, hφ]
    ring
  have h2 : s * (Real.sin (2 * α) + Real.sin (2 * φ)) +
      (1 - s) * Real.sin (2 * (α - φ)) = 0 := by
    rw [hs1]
    dsimp [s]
    rw [Real.sin_two_mul α, Real.sin_two_mul φ, Real.sin_two_mul (α - φ),
      Real.sin_add, Real.sin_sub φ α, Real.sin_sub α φ, Real.cos_sub α φ]
    field_simp
    have hα : Real.cos α ^ 2 = 1 - Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hφ : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.sin_sq_add_cos_sq φ]
    ring_nf
    rw [show Real.cos α ^ 3 = Real.cos α * Real.cos α ^ 2 by ring,
      show Real.cos φ ^ 3 = Real.cos φ * Real.cos φ ^ 2 by ring, hα, hφ]
    ring
  apply plane_ext
  · simp only [B, C, U1, U2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, mkP_zero]
    rw [show 2 * (γ - φ) = 2 * γ - 2 * φ by ring,
      show 2 * φC = 2 * γ + 2 * α by dsimp [α]; ring,
      show 2 * (φC - φ) = 2 * γ + 2 * (α - φ) by dsimp [α]; ring,
      Real.cos_sub (2 * γ) (2 * φ), Real.cos_add (2 * γ) (2 * α),
      Real.cos_add (2 * γ) (2 * (α - φ))]
    linear_combination Real.cos (2 * γ) * h1 + Real.sin (2 * γ) * h2
  · simp only [B, C, U1, U2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, mkP_one]
    rw [show 2 * (γ - φ) = 2 * γ - 2 * φ by ring,
      show 2 * φC = 2 * γ + 2 * α by dsimp [α]; ring,
      show 2 * (φC - φ) = 2 * γ + 2 * (α - φ) by dsimp [α]; ring,
      Real.sin_sub (2 * γ) (2 * φ), Real.sin_add (2 * γ) (2 * α),
      Real.sin_add (2 * γ) (2 * (α - φ))]
    linear_combination Real.sin (2 * γ) * h1 - Real.cos (2 * γ) * h2

private lemma cross_rot (θ : ℝ) (u v : Plane) :
    cross (mkP (Real.cos θ * u 0 - Real.sin θ * u 1) (Real.sin θ * u 0 + Real.cos θ * u 1))
      (mkP (Real.cos θ * v 0 - Real.sin θ * v 1) (Real.sin θ * v 0 + Real.cos θ * v 1)) =
      cross u v := by
  simp only [cross, mkP_zero, mkP_one]
  have h : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  linear_combination (u 0 * v 1 - u 1 * v 0) * h

private lemma cross_BU1_CU2_ne_zero {γ φ φC : ℝ}
    (hsinφ : Real.sin φ ≠ 0) (hsin2α : Real.sin (2 * (φC - γ)) ≠ 0) :
    cross (mkP (Real.cos (2 * (γ - φ))) (Real.sin (2 * (γ - φ))) -
        mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)))
      (mkP (Real.cos (2 * (φC - φ))) (Real.sin (2 * (φC - φ))) -
        mkP (Real.cos (2 * φC)) (Real.sin (2 * φC))) ≠ 0 := by
  set α := φC - γ
  set u := mkP (Real.cos (-(2 * φ))) (Real.sin (-(2 * φ))) - mkP 1 0
  set v := mkP (Real.cos (2 * (α - φ))) (Real.sin (2 * (α - φ))) -
    mkP (Real.cos (2 * α)) (Real.sin (2 * α))
  have hu : mkP (Real.cos (2 * (γ - φ))) (Real.sin (2 * (γ - φ))) -
      mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) =
      mkP (Real.cos (2 * γ) * u 0 - Real.sin (2 * γ) * u 1)
        (Real.sin (2 * γ) * u 0 + Real.cos (2 * γ) * u 1) := by
    apply plane_ext
    · simp only [u, PiLp.sub_apply, mkP_zero, mkP_one, Real.cos_neg, Real.sin_neg]
      rw [show 2 * (γ - φ) = 2 * γ - 2 * φ by ring, Real.cos_sub (2 * γ) (2 * φ)]
      ring
    · simp only [u, PiLp.sub_apply, mkP_zero, mkP_one, Real.cos_neg, Real.sin_neg]
      rw [show 2 * (γ - φ) = 2 * γ - 2 * φ by ring, Real.sin_sub (2 * γ) (2 * φ)]
      ring
  have hv : mkP (Real.cos (2 * (φC - φ))) (Real.sin (2 * (φC - φ))) -
      mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) =
      mkP (Real.cos (2 * γ) * v 0 - Real.sin (2 * γ) * v 1)
        (Real.sin (2 * γ) * v 0 + Real.cos (2 * γ) * v 1) := by
    apply plane_ext
    · simp only [v, PiLp.sub_apply, mkP_zero, mkP_one]
      rw [show 2 * φC = 2 * γ + 2 * α by dsimp [α]; ring,
        show 2 * (φC - φ) = 2 * γ + 2 * (α - φ) by dsimp [α]; ring,
        Real.cos_add (2 * γ) (2 * α), Real.cos_add (2 * γ) (2 * (α - φ))]
      ring
    · simp only [v, PiLp.sub_apply, mkP_zero, mkP_one]
      rw [show 2 * φC = 2 * γ + 2 * α by dsimp [α]; ring,
        show 2 * (φC - φ) = 2 * γ + 2 * (α - φ) by dsimp [α]; ring,
        Real.sin_add (2 * γ) (2 * α), Real.sin_add (2 * γ) (2 * (α - φ))]
      ring
  have hcross : cross u v = 4 * Real.sin φ ^ 2 * Real.sin (2 * α) := by
    simp only [cross, u, v, PiLp.sub_apply, mkP_zero, mkP_one, Real.cos_neg, Real.sin_neg]
    rw [show 2 * (α - φ) = 2 * α - 2 * φ by ring,
      Real.cos_sub (2 * α) (2 * φ), Real.sin_sub (2 * α) (2 * φ),
      show Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 by
        rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq φ]; ring,
      Real.sin_two_mul φ]
    have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    linear_combination (4 * Real.sin φ ^ 2 * Real.sin (2 * α)) * hφ
  rw [hu, hv, cross_rot, hcross]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsinφ)) hsin2α

private lemma main_normalized (A B C U V W T : Plane)
    (hA : A = mkP 1 0) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hU : ‖U‖ = 1)
    (hABC : 0 < cross (B - A) (C - A))
    (h_AB : angleAt A B C ≤ angleAt B A C)
    (h_AC : angleAt A B C ≤ angleAt C A B)
    (hArc : cross (C - B) (U - B) * cross (C - B) (A - B) < 0)
    (hV1 : onLine A U V) (hV2 : dist V A = dist V B)
    (hW1 : onLine A U W) (hW2 : dist W A = dist W C)
    (hT1 : onLine B V T) (hT2 : onLine C W T) :
    dist A U = dist T B + dist T C := by
  subst hA
  have hBne : B ≠ mkP 1 0 := by
    intro h; rw [h, sub_self] at hABC
    simp only [cross, PiLp.zero_apply, zero_mul, sub_zero, lt_self_iff_false] at hABC
  have hCne : C ≠ mkP 1 0 := by
    intro h; rw [h, sub_self] at hABC
    simp only [cross, PiLp.zero_apply, mul_zero, sub_self, lt_self_iff_false] at hABC
  have hUne : U ≠ mkP 1 0 := by
    intro h; rw [h] at hArc
    nlinarith [sq_nonneg (cross (C - B) (mkP 1 0 - B))]
  obtain ⟨θB, hθB0, hθB2pi, hBeq⟩ := exists_angle_on_unit_circle hB hBne
  obtain ⟨θC, hθC0, hθC2pi, hCeq⟩ := exists_angle_on_unit_circle hC hCne
  obtain ⟨θU, hθU0, hθU2pi, hUeq⟩ := exists_angle_on_unit_circle hU hUne
  let γ := θB / 2
  let φC := θC / 2
  let φ := θU / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγpi : γ < Real.pi := by dsimp [γ]; linarith
  have hφC0 : 0 < φC := by dsimp [φC]; linarith
  have hφCpi : φC < Real.pi := by dsimp [φC]; linarith
  have hφ0 : 0 < φ := by dsimp [φ]; linarith
  have hφpi : φ < Real.pi := by dsimp [φ]; linarith
  have hBeq' : B = mkP (Real.cos (2 * γ)) (Real.sin (2 * γ)) := by
    rw [hBeq, show 2 * γ = θB by dsimp [γ]; ring]
  have hCeq' : C = mkP (Real.cos (2 * φC)) (Real.sin (2 * φC)) := by
    rw [hCeq, show 2 * φC = θC by dsimp [φC]; ring]
  have hUeq' : U = mkP (Real.cos (2 * φ)) (Real.sin (2 * φ)) := by
    rw [hUeq, show 2 * φ = θU by dsimp [φ]; ring]
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hsinφC : 0 < Real.sin φC := Real.sin_pos_of_pos_of_lt_pi hφC0 hφCpi
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 hφpi
  have hγC : γ < φC := by
    rw [hBeq', hCeq', cross_unit_1] at hABC
    have hpos : 0 < 4 * Real.sin γ * Real.sin φC := by positivity
    have hsin_diff : 0 < Real.sin (φC - γ) := by nlinarith
    by_contra hle
    push Not at hle
    have hle' : 0 ≤ γ - φC := by linarith
    have hpi' : γ - φC < Real.pi := by dsimp [γ, φC]; linarith
    have hns : 0 ≤ Real.sin (γ - φC) := Real.sin_nonneg_of_nonneg_of_le_pi hle' hpi'.le
    rw [show γ - φC = -(φC - γ) by ring, Real.sin_neg] at hns
    linarith
  have hCBA : cross (C - B) (mkP 1 0 - B) = cross (B - mkP 1 0) (C - mkP 1 0) := by
    simp only [cross, PiLp.sub_apply]
    ring
  have hCUB : cross (C - B) (U - B) < 0 := by
    rw [hCBA] at hArc
    nlinarith
  have hγφ_and_φC : γ < φ ∧ φ < φC := by
    rw [hBeq', hCeq', hUeq', cross_unit_3] at hCUB
    have hsinα : 0 < Real.sin (φC - γ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hprod : 0 < Real.sin (φ - γ) * Real.sin (φC - φ) := by nlinarith
    have h1 : γ < φ := by
      by_contra hle
      push Not at hle
      have hpos : 0 < φC - φ := by linarith
      have hlt : φC - φ < Real.pi := by linarith
      have hsin1 : 0 < Real.sin (φC - φ) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
      have hsin2 : 0 < Real.sin (φ - γ) := by nlinarith
      have hns : 0 ≤ Real.sin (γ - φ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [show γ - φ = -(φ - γ) by ring, Real.sin_neg] at hns
      linarith
    have h2 : φ < φC := by
      by_contra hle
      push Not at hle
      have hsin1 : 0 < Real.sin (φ - γ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin2 : 0 < Real.sin (φC - φ) := by nlinarith
      have hns : 0 ≤ Real.sin (φ - φC) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [show φ - φC = -(φC - φ) by ring, Real.sin_neg] at hns
      linarith
    exact ⟨h1, h2⟩
  have hγφ : γ < φ := hγφ_and_φC.1
  have hφφC : φ < φC := hγφ_and_φC.2
  have hangA : angleAt (mkP 1 0) B C = φC - γ := by
    rw [hBeq', hCeq']; exact angle_unit_A hγ0 hγC hφCpi
  have hangB : angleAt B (mkP 1 0) C = Real.pi - φC := by
    rw [hBeq', hCeq']; exact angle_unit_B hγ0 hγC hφCpi
  have hangC : angleAt C (mkP 1 0) B = γ := by
    rw [hBeq', hCeq']; exact angle_unit_C hγ0 hγC hφCpi
  rw [hangA, hangB] at h_AB
  rw [hangA, hangC] at h_AC
  set α := φC - γ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hαpi3 : α ≤ Real.pi / 3 := by dsimp [α] at *; linarith
  set U1 := mkP (Real.cos (2 * (γ - φ))) (Real.sin (2 * (γ - φ)))
  set U2 := mkP (Real.cos (2 * (φC - φ))) (Real.sin (2 * (φC - φ)))
  have hcos_V : Real.cos (φ - γ) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hcos_W : Real.cos (φ - φC) ≠ 0 := by
    refine ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  have hV_BU1 : ∃ tV : ℝ, tV ≠ 0 ∧ V = B + tV • (U1 - B) := by
    rw [hBeq']
    apply bisector_inter_on_reflected_line hsinγ.ne' hsinφ.ne' hcos_V
    · rwa [← hUeq']
    · rwa [← hBeq']
  have hW_CU2 : ∃ tW : ℝ, tW ≠ 0 ∧ W = C + tW • (U2 - C) := by
    rw [hCeq']
    apply bisector_inter_on_reflected_line hsinφC.ne' hsinφ.ne' hcos_W
    · rwa [← hUeq']
    · rwa [← hCeq']
  have hT_BU1 : onLine B U1 T := by
    rcases hT1 with ⟨k, rfl⟩
    rcases hV_BU1 with ⟨tV, _, hV⟩
    refine ⟨k * tV, ?_⟩
    rw [hV, add_sub_cancel_left, smul_smul]
  have hT_CU2 : onLine C U2 T := by
    rcases hT2 with ⟨k, rfl⟩
    rcases hW_CU2 with ⟨tW, _, hW⟩
    refine ⟨k * tW, ?_⟩
    rw [hW, add_sub_cancel_left, smul_smul]
  have hcosα : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  set s := Real.sin (φ - α) / (2 * Real.cos α * Real.sin φ)
  set T0 := B + s • (U1 - B)
  have hT0_CU2 : T0 = C + (1 - s) • (U2 - C) := by
    dsimp [T0, s, α]
    rw [hBeq', hCeq']
    exact T0_eq_CU2 γ φ φC hcosα.ne' hsinφ.ne'
  have hcross_ne : cross (U1 - B) (U2 - C) ≠ 0 := by
    rw [hBeq', hCeq']
    have hsin2α : Real.sin (2 * α) ≠ 0 :=
      ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    exact cross_BU1_CU2_ne_zero hsinφ.ne' hsin2α
  have hTeq : T = T0 := by
    rcases hT_BU1 with ⟨k1, hTk1⟩
    rcases hT_CU2 with ⟨k2, hTk2⟩
    have hdiff : (k1 - s) • (U1 - B) = (k2 - (1 - s)) • (U2 - C) := by
      have h1 : T - T0 = (k1 - s) • (U1 - B) := by
        rw [hTk1]; dsimp [T0]; module
      have h2 : T - T0 = (k2 - (1 - s)) • (U2 - C) := by
        rw [hTk2, hT0_CU2]; module
      rw [← h1, h2]
    have hcross_eq : cross ((k1 - s) • (U1 - B)) (U2 - C) = 0 := by
      rw [hdiff]
      simp only [cross, PiLp.smul_apply, smul_eq_mul]
      ring
    have hcross_mul : (k1 - s) * cross (U1 - B) (U2 - C) = 0 := by
      rw [← hcross_eq]
      simp only [cross, PiLp.smul_apply, smul_eq_mul]
      ring
    have hk1s : k1 - s = 0 := (mul_eq_zero.mp hcross_mul).resolve_right hcross_ne
    have hk1 : k1 = s := sub_eq_zero.mp hk1s
    rw [hTk1, hk1]
  have hs0 : 0 ≤ s := by
    dsimp [s]
    have h1 : 0 < Real.sin (φ - α) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
    positivity
  have hs1 : 0 ≤ 1 - s := by
    have h1s : 1 - s = Real.sin (φ + α) / (2 * Real.cos α * Real.sin φ) := by
      dsimp [s]
      rw [Real.sin_add, Real.sin_sub]
      field_simp
      ring
    rw [h1s]
    have h1 : 0 < Real.sin (φ + α) :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith)
    positivity
  have hnBU1 : ‖U1 - B‖ = 2 * Real.sin φ := by
    rw [hBeq', norm_sub_rev]
    simpa [show 2 * (γ - φ) = 2 * (γ - φ) from rfl] using
      norm_diff_unit_circle (x := γ - φ) (y := γ) (by linarith) (by linarith)
  have hnCU2 : ‖U2 - C‖ = 2 * Real.sin φ := by
    rw [hCeq', norm_sub_rev]
    simpa [show φC - (φC - φ) = φ by ring] using
      norm_diff_unit_circle (x := φC - φ) (y := φC) (by linarith) (by linarith)
  have hdAU : dist (mkP 1 0) U = 2 * Real.sin φ := by
    rw [dist_eq_norm, norm_sub_rev, hUeq']
    simpa using norm_diff_unit_circle (x := 0) (y := φ) (by linarith) (by linarith)
  have hdTB : dist T B = s * (2 * Real.sin φ) := by
    rw [hTeq]
    dsimp [T0]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, hnBU1]
  have hdTC : dist T C = (1 - s) * (2 * Real.sin φ) := by
    rw [hTeq, hT0_CU2, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs1, hnCU2]
  rw [hdAU, hdTB, hdTC]
  ring

end Proof

public theorem imo_1997_p2 : statement := by
  intro A B C h_noncoll h_AB h_AC O hO U hU V W T hV1 hV2 hW1 hW2 hT1 hT2
  rcases hO with ⟨_, hOA_B, hOB_C⟩
  let R := dist O A
  have hR : 0 < R := by
    by_contra hle
    push Not at hle
    have hR0 : R = 0 := le_antisymm hle dist_nonneg
    have hOA : O = A := dist_eq_zero.mp hR0
    have hOB : O = B := dist_eq_zero.mp (by rw [← hOA_B]; exact hR0)
    have hAB : B = A := hOB.symm.trans hOA
    apply h_noncoll
    rw [hAB, sub_self]
    simp [cross]
  have hOA : dist O A = R := rfl
  let A' := sim O A R A
  let B' := sim O A R B
  let C' := sim O A R C
  let U' := sim O A R U
  let V' := sim O A R V
  let W' := sim O A R W
  let T' := sim O A R T
  have hA' : A' = mkP 1 0 := sim_A hR hOA
  have hB' : ‖B'‖ = 1 := by
    rw [norm_sim hR hOA, dist_comm, ← hOA_B]
    exact inv_mul_cancel₀ hR.ne'
  have hC' : ‖C'‖ = 1 := by
    rw [norm_sim hR hOA, dist_comm, ← hOB_C, ← hOA_B]
    exact inv_mul_cancel₀ hR.ne'
  have hU' : ‖U'‖ = 1 := by
    rw [norm_sim hR hOA, hU.1]
    exact inv_mul_cancel₀ hR.ne'
  have h_AB' : angleAt A' B' C' ≤ angleAt B' A' C' := by
    simpa [A', B', C', angleAt_sim hR hOA] using h_AB
  have h_AC' : angleAt A' B' C' ≤ angleAt C' A' B' := by
    simpa [A', B', C', angleAt_sim hR hOA] using h_AC
  have hArc' : cross (C' - B') (U' - B') * cross (C' - B') (A' - B') < 0 := by
    rw [cross_sim hR hOA C B U, cross_sim hR hOA C B A]
    have hpos : 0 < (R⁻¹ ^ 2) * (R⁻¹ ^ 2) := by positivity
    nlinarith [hU.2]
  have hV1' : onLine A' U' V' := onLine_sim A U V hV1
  have hV2' : dist V' A' = dist V' B' := by
    rw [dist_sim hR hOA, dist_sim hR hOA, hV2]
  have hW1' : onLine A' U' W' := onLine_sim A U W hW1
  have hW2' : dist W' A' = dist W' C' := by
    rw [dist_sim hR hOA, dist_sim hR hOA, hW2]
  have hT1' : onLine B' V' T' := onLine_sim B V T hT1
  have hT2' : onLine C' W' T' := onLine_sim C W T hT2
  have h_noncoll' : cross (B' - A') (C' - A') ≠ 0 := by
    rw [cross_sim hR hOA B A C]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hR.ne')) h_noncoll
  have hgoal' : dist A' U' = dist T' B' + dist T' C' := by
    rcases lt_trichotomy (cross (B' - A') (C' - A')) 0 with hlt | heq | hgt
    · have hACB : 0 < cross (C' - A') (B' - A') := by
        have : cross (C' - A') (B' - A') = -cross (B' - A') (C' - A') := by
          simp only [cross]; ring
        linarith
      have hArc_swap : cross (B' - C') (U' - C') * cross (B' - C') (A' - C') < 0 := by
        have h1 : cross (B' - C') (U' - C') = -cross (C' - B') (U' - B') := by
          simp only [cross, PiLp.sub_apply]; ring
        have h2 : cross (B' - C') (A' - C') = -cross (C' - B') (A' - B') := by
          simp only [cross, PiLp.sub_apply]; ring
        rw [h1, h2]
        linarith
      have h_AC'' : angleAt A' C' B' ≤ angleAt C' A' B' := by
        simpa [angleAt, InnerProductGeometry.angle_comm] using h_AC'
      have h_AB'' : angleAt A' C' B' ≤ angleAt B' A' C' := by
        simpa [angleAt, InnerProductGeometry.angle_comm] using h_AB'
      have hres := main_normalized A' C' B' U' W' V' T' hA' hC' hB' hU'
        hACB h_AC'' h_AB'' hArc_swap hW1' hW2' hV1' hV2' hT2' hT1'
      linarith
    · exact absurd heq h_noncoll'
    · exact main_normalized A' B' C' U' V' W' T' hA' hB' hC' hU'
        hgt h_AB' h_AC' hArc' hV1' hV2' hW1' hW2' hT1' hT2'
  rw [dist_sim hR hOA A U, dist_sim hR hOA T B, dist_sim hR hOA T C] at hgoal'
  have hmul : R⁻¹ * dist A U = R⁻¹ * (dist T B + dist T C) := by linarith
  exact mul_left_cancel₀ (inv_ne_zero hR.ne') hmul

end Imo1997P2
