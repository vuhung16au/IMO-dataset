/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1967/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1967P4` -> `Imo1967P4`; `public theorem main`
-> `public theorem imo_1967_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace Imo1967P4

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt A B C` is `∠BAC`, `angleAt B C A` is `∠CBA`,
and `angleAt C A B` is `∠ACB`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The triangle `ABC` is acute-angled: the dot products at all three vertices
are positive, so each angle is strictly between `0` and `π/2`. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
      0 < dot (A - B) (C - B) ∧
        0 < dot (A - C) (B - C)

/-- Rotation of a planar vector by the angle `θ` (radians). -/
@[expose] public noncomputable def rot (θ : ℝ) (v : Plane) : Plane :=
  !₂[v 0 * Real.cos θ - v 1 * Real.sin θ,
    v 0 * Real.sin θ + v 1 * Real.cos θ]

/-- The vector `V` determining the maximising orientation. For a
counterclockwise inner triangle `A₀B₀C₀` it is
`sin α · A₀ + sin β · R_{γ-π}(B₀) + sin γ · R_{π-β}(C₀)`; for a clockwise
inner triangle the rotations are reversed:
`sin α · A₀ + sin β · R_{π-γ}(B₀) + sin γ · R_{β-π}(C₀)`. This is the vector
that arises from the admissible triangles, which necessarily have the same
orientation as `A₀B₀C₀`. It is translation-invariant because
`sin α · I + sin β · R_{γ-π} + sin γ · R_{π-β} = 0` (and the reversed
identity likewise holds). -/
@[expose] public noncomputable def vecV
    (A0 B0 C0 : Plane) (α β γ : ℝ) : Plane :=
  if 0 < cross (B0 - A0) (C0 - A0) then
    Real.sin α • A0 + Real.sin β • rot (γ - Real.pi) B0 +
      Real.sin γ • rot (Real.pi - β) C0
  else
    Real.sin α • A0 + Real.sin β • rot (Real.pi - γ) B0 +
      Real.sin γ • rot (β - Real.pi) C0

/-- The area of triangle `ABC`. -/
@[expose] public noncomputable def area (A B C : Plane) : ℝ :=
  |cross (B - A) (C - A)| / 2

/-- The maximum possible area, `|V|² / (2 sin α sin β sin γ)`, for a triangle
with angles `α, β, γ` circumscribed about `A₀B₀C₀`. -/
@[expose] public noncomputable def maxArea
    (A0 B0 C0 : Plane) (α β γ : ℝ) : ℝ :=
  ‖vecV A0 B0 C0 α β γ‖ ^ 2 / (2 * Real.sin α * Real.sin β * Real.sin γ)

/-- The maximum area attached to the outer shape `A₁B₁C₁`:
`maxArea A₀ B₀ C₀ α β γ` where `α = ∠A₁`, `β = ∠B₁`, `γ = ∠C₁`. -/
@[expose] public noncomputable def maxAreaFor
    (A0 B0 C0 A1 B1 C1 : Plane) : ℝ :=
  maxArea A0 B0 C0 (angleAt A1 B1 C1) (angleAt B1 C1 A1) (angleAt C1 A1 B1)

/-- `X` lies on the closed segment `PQ`. -/
@[expose] public def onSegment (P Q X : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = P + t • (Q - P)

/-- The triangle `ABC` is circumscribed about `A₀B₀C₀`: `A₀` lies on `BC`,
`B₀` on `CA`, and `C₀` on `AB`. -/
@[expose] public def circumscribed
    (A0 B0 C0 A B C : Plane) : Prop :=
  onSegment B C A0 ∧ onSegment C A B0 ∧ onSegment A B C0

/-- The labelled triangle `ABC` is similar to `A₁B₁C₁` with `A₁, B₁, C₁`
corresponding to `A, B, C`: the three corresponding angles are equal. -/
@[expose] public noncomputable def similarWith
    (A1 B1 C1 A B C : Plane) : Prop :=
  angleAt A B C = angleAt A1 B1 C1 ∧
    angleAt B C A = angleAt B1 C1 A1 ∧
      angleAt C A B = angleAt C1 A1 B1

/-- The triangle `A₀B₀C₀` is the pedal triangle of some point `P` with respect
to `ABC`: the perpendiculars to `BC` at `A₀`, to `CA` at `B₀`, and to `AB` at
`C₀` are concurrent at `P`. -/
@[expose] public noncomputable def isPedal
    (A0 B0 C0 A B C : Plane) : Prop :=
  ∃ P : Plane,
    dot (P - A0) (C - B) = 0 ∧
      dot (P - B0) (A - C) = 0 ∧
        dot (P - C0) (B - A) = 0

/-- A triangle `ABC` that is a maximiser for the configuration
`(A₀B₀C₀, A₁B₁C₁)`. -/
@[expose] public noncomputable def IsMaximizer
    (A0 B0 C0 A1 B1 C1 A B C : Plane) : Prop :=
  acuteTriangle A B C ∧
    similarWith A1 B1 C1 A B C ∧
      circumscribed A0 B0 C0 A B C ∧
        area A B C = maxAreaFor A0 B0 C0 A1 B1 C1

/-- Complete statement of IMO 1967 Problem 4.

Given two acute-angled triangles `A₀B₀C₀` and `A₁B₁C₁`, consider all triangles
`ABC` similar to `A₁B₁C₁` (with `A₁, B₁, C₁` corresponding to `A, B, C`) and
circumscribed about `A₀B₀C₀` (`A₀` on `BC`, `B₀` on `CA`, `C₀` on `AB`).
The statement asserts that:

1. every such `ABC` has area at most `Δ = |V|² / (2 sin α sin β sin γ)`,
   where `α, β, γ` are the angles of `A₁B₁C₁` and
   `V = sin α · A₀ + sin β · R_{γ-π}(B₀) + sin γ · R_{π-β}(C₀)`;
2. equality holds exactly for the triangles for which `A₀B₀C₀` is the pedal
   triangle of a point `P` (the perpendiculars at `A₀, B₀, C₀` to
   `BC, CA, AB` are concurrent);
3. a maximiser exists; and
4. the maximiser is unique as a labelled triangle.

The construction is the one used in the primary solution: draw through `A₀`
the line `BC` perpendicular to `V`, then through `B₀` and `C₀` the lines
making angles `γ` and `β` with `BC`. The direction of `V` depends on the
orientation of `A₀B₀C₀`, as encoded in `vecV`; admissible triangles inherit
that orientation. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A0 B0 C0 A1 B1 C1 : Plane,
    acuteTriangle A0 B0 C0 →
    acuteTriangle A1 B1 C1 →
    (∀ A B C : Plane,
        acuteTriangle A B C →
        similarWith A1 B1 C1 A B C →
        circumscribed A0 B0 C0 A B C →
        area A B C ≤ maxAreaFor A0 B0 C0 A1 B1 C1 ∧
          (area A B C = maxAreaFor A0 B0 C0 A1 B1 C1 ↔
            isPedal A0 B0 C0 A B C)) ∧
      (∃ A B C : Plane, IsMaximizer A0 B0 C0 A1 B1 C1 A B C) ∧
        (∀ A B C A' B' C' : Plane,
          IsMaximizer A0 B0 C0 A1 B1 C1 A B C →
          IsMaximizer A0 B0 C0 A1 B1 C1 A' B' C' →
          A = A' ∧ B = B' ∧ C = C')

/-! ### Stage 1: Planar algebra, `angleAt`, and `rot` -/

private lemma inner_eq_dot (u v : Plane) : @inner ℝ Plane _ u v = dot u v := by
  simp [PiLp.inner_apply, dot, Fin.sum_univ_two]
  ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

private lemma norm_pos_of_ne_zero {u : Plane} (hu : u ≠ 0) : 0 < ‖u‖ :=
  norm_pos_iff.mpr hu

private lemma sq_dot_add_sq_cross (u v : Plane) :
    (dot u v) ^ 2 + (cross u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_dot u, norm_sq_eq_dot v]
  simp only [dot, cross]
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp only [dot]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp [dot]; ring

private lemma cross_antisymm (u v : Plane) : cross u v = -cross v u := by
  simp only [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]; ring

private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring

private lemma cos_angle_eq {u v : Plane} :
    Real.cos (InnerProductGeometry.angle u v) = dot u v / (‖u‖ * ‖v‖) := by
  rw [InnerProductGeometry.cos_angle, inner_eq_dot]

private lemma sin_angle_eq {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (InnerProductGeometry.angle u v) = |cross u v| / (‖u‖ * ‖v‖) := by
  have hnonneg : 0 ≤ Real.sin (InnerProductGeometry.angle u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg u v) (InnerProductGeometry.angle_le_pi u v)
  have hcos : Real.cos (InnerProductGeometry.angle u v) = dot u v / (‖u‖ * ‖v‖) := cos_angle_eq
  have h1 : Real.sin (InnerProductGeometry.angle u v) ^ 2 =
      (|cross u v| / (‖u‖ * ‖v‖)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle u v)
    rw [hcos] at hsc
    have hn1 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hn2 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hsq := sq_dot_add_sq_cross u v
    rw [div_pow, eq_sub_iff_add_eq.mpr hsc, div_pow, sq_abs]
    field_simp
    linarith
  have h2 : 0 ≤ |cross u v| / (‖u‖ * ‖v‖) := by positivity
  nlinarith [sq_nonneg (Real.sin (InnerProductGeometry.angle u v) - |cross u v| / (‖u‖ * ‖v‖))]

private lemma rot_zero (v : Plane) : rot 0 v = v := by
  ext i; fin_cases i <;> simp [rot]

private lemma rot_pi (v : Plane) : rot Real.pi v = -v := by
  ext i; fin_cases i <;> simp [rot]

private lemma rot_add_angle (θ₁ θ₂ : ℝ) (v : Plane) :
    rot (θ₁ + θ₂) v = rot θ₁ (rot θ₂ v) := by
  ext i; fin_cases i <;>
    simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_add, Real.sin_add] <;> ring

private lemma rot_sub_angle (θ₁ θ₂ : ℝ) (v : Plane) :
    rot (θ₁ - θ₂) v = rot θ₁ (rot (-θ₂) v) := by
  rw [sub_eq_add_neg, rot_add_angle]

private lemma rot_neg_add (θ : ℝ) (v : Plane) : rot (-θ) (rot θ v) = v := by
  rw [← rot_add_angle, neg_add_cancel, rot_zero]

private lemma rot_add_neg (θ : ℝ) (v : Plane) : rot θ (rot (-θ) v) = v := by
  rw [← rot_add_angle, add_neg_cancel, rot_zero]

private lemma rot_add (θ : ℝ) (u v : Plane) : rot θ (u + v) = rot θ u + rot θ v := by
  ext i; fin_cases i <;> simp [rot] <;> ring

private lemma rot_sub (θ : ℝ) (u v : Plane) : rot θ (u - v) = rot θ u - rot θ v := by
  ext i; fin_cases i <;> simp [rot] <;> ring

private lemma rot_smul (θ c : ℝ) (v : Plane) : rot θ (c • v) = c • rot θ v := by
  ext i; fin_cases i <;> simp [rot] <;> ring

private lemma rot_neg (θ : ℝ) (v : Plane) : rot θ (-v) = -rot θ v := by
  ext i; fin_cases i <;> simp [rot] <;> ring

private lemma dot_rot_left (θ : ℝ) (u v : Plane) :
    dot (rot θ u) v = dot u (rot (-θ) v) := by
  simp only [dot, rot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_neg, Real.sin_neg]
  ring

private lemma cross_rot_left (θ : ℝ) (u v : Plane) :
    cross (rot θ u) v = cross u (rot (-θ) v) := by
  simp only [cross, rot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_neg, Real.sin_neg]
  ring

private lemma dot_rot_rot (θ : ℝ) (u v : Plane) :
    dot (rot θ u) (rot θ v) = dot u v := by
  rw [dot_rot_left, rot_neg_add]

private lemma cross_rot_rot (θ : ℝ) (u v : Plane) :
    cross (rot θ u) (rot θ v) = cross u v := by
  rw [cross_rot_left, rot_neg_add]

private lemma norm_rot (θ : ℝ) (v : Plane) : ‖rot θ v‖ = ‖v‖ := by
  have h : ‖rot θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_dot, norm_sq_eq_dot, dot_rot_rot]
  nlinarith [norm_nonneg (rot θ v), norm_nonneg v]

private lemma dot_rot_self (θ : ℝ) (u : Plane) :
    dot u (rot θ u) = Real.cos θ * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_dot]
  simp only [dot, rot, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross_rot_self (θ : ℝ) (u : Plane) :
    cross u (rot θ u) = Real.sin θ * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_dot]
  simp only [dot, cross, rot, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma eq_rot_of_unit {u v : Plane} (hu : ‖u‖ = 1) (θ : ℝ)
    (hdot : dot u v = Real.cos θ) (hcross : cross u v = Real.sin θ) :
    v = rot θ u := by
  have hu2 : u 0 * u 0 + u 1 * u 1 = 1 := by
    have := norm_sq_eq_dot u
    rw [hu, one_pow] at this
    simpa [dot] using this.symm
  ext i; fin_cases i <;> simp [rot]
  · have hd : u 0 * v 0 + u 1 * v 1 = Real.cos θ := hdot
    have hc : u 0 * v 1 - u 1 * v 0 = Real.sin θ := hcross
    linear_combination (u 0) * hd - (u 1) * hc - v 0 * hu2
  · have hd : u 0 * v 0 + u 1 * v 1 = Real.cos θ := hdot
    have hc : u 0 * v 1 - u 1 * v 0 = Real.sin θ := hcross
    linear_combination (u 1) * hd + (u 0) * hc - v 1 * hu2

/-! ### Stage 2: Acute triangle properties and orientation inheritance -/

private lemma cross_cyclic (A B C : Plane) :
    cross (B - A) (C - A) = cross (C - B) (A - B) := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma cross_cyclic2 (A B C : Plane) :
    cross (B - A) (C - A) = cross (A - C) (B - C) := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma acute_ne {A B C : Plane} (h : acuteTriangle A B C) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  rcases h with ⟨hnc, _⟩
  refine ⟨?_, ?_, ?_⟩
  · intro heq; apply hnc; subst heq; simp [cross]
  · intro heq; apply hnc; subst heq; simp [cross]; ring
  · intro heq; apply hnc; subst heq; simp [cross]

private lemma angle_bounds_of_acute {u v : Plane}
    (hcross : cross u v ≠ 0) (hdot : 0 < dot u v) :
    0 < InnerProductGeometry.angle u v ∧
      InnerProductGeometry.angle u v < Real.pi / 2 := by
  have hu : u ≠ 0 := by intro h; apply hcross; subst h; simp [cross]
  have hv : v ≠ 0 := by intro h; apply hcross; subst h; simp [cross]
  have hcos : 0 < Real.cos (InnerProductGeometry.angle u v) := by
    rw [cos_angle_eq]
    have := norm_pos_of_ne_zero hu
    have := norm_pos_of_ne_zero hv
    positivity
  have hsin : 0 < Real.sin (InnerProductGeometry.angle u v) := by
    rw [sin_angle_eq hu hv]
    have := norm_pos_of_ne_zero hu
    have := norm_pos_of_ne_zero hv
    have : 0 < |cross u v| := abs_pos.mpr hcross
    positivity
  have hle : InnerProductGeometry.angle u v ≤ Real.pi :=
    InnerProductGeometry.angle_le_pi u v
  have hge : 0 ≤ InnerProductGeometry.angle u v :=
    InnerProductGeometry.angle_nonneg u v
  constructor
  · by_contra h0
    have h0eq : InnerProductGeometry.angle u v = 0 := le_antisymm (not_lt.mp h0) hge
    rw [h0eq, Real.sin_zero] at hsin
    exact lt_irrefl 0 hsin
  · by_contra hpi2
    have hcos_le : Real.cos (InnerProductGeometry.angle u v) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hpi2) (by linarith [Real.pi_pos])
    linarith

private lemma acute_angles_bounds {A B C : Plane} (h : acuteTriangle A B C) :
    (0 < angleAt A B C ∧ angleAt A B C < Real.pi / 2) ∧
      (0 < angleAt B C A ∧ angleAt B C A < Real.pi / 2) ∧
      (0 < angleAt C A B ∧ angleAt C A B < Real.pi / 2) := by
  rcases h with ⟨hnc, hdA, hdB, hdC⟩
  have hncB : cross (C - B) (A - B) ≠ 0 := by rwa [← cross_cyclic]
  have hncC : cross (A - C) (B - C) ≠ 0 := by rwa [← cross_cyclic2]
  exact ⟨angle_bounds_of_acute hnc hdA,
    angle_bounds_of_acute hncB (by rwa [dot_comm]),
    angle_bounds_of_acute hncC hdC⟩

private lemma acute_angle_sum {A B C : Plane} (h : acuteTriangle A B C) :
    angleAt A B C + angleAt B C A + angleAt C A B = Real.pi := by
  set α := angleAt A B C
  set β := angleAt B C A
  set γ := angleAt C A B
  have hne := acute_ne h
  have hb := acute_angles_bounds h
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr hne.1.symm
  have hAC : C - A ≠ 0 := sub_ne_zero.mpr hne.2.2
  have hBC : C - B ≠ 0 := sub_ne_zero.mpr hne.2.1.symm
  have hBA : A - B ≠ 0 := sub_ne_zero.mpr hne.1
  have hCA : A - C ≠ 0 := sub_ne_zero.mpr hne.2.2.symm
  have hCB : B - C ≠ 0 := sub_ne_zero.mpr hne.2.1
  have hnAB : ‖B - A‖ = ‖A - B‖ := norm_sub_rev B A
  have hnAC : ‖C - A‖ = ‖A - C‖ := norm_sub_rev C A
  have hnBC : ‖C - B‖ = ‖B - C‖ := norm_sub_rev C B
  have hc1 : cross (B - A) (C - A) = cross (C - B) (A - B) := cross_cyclic A B C
  have hcos_sum : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub]
    dsimp [α, β, γ, angleAt]
    rw [cos_angle_eq, sin_angle_eq hAB hAC,
        cos_angle_eq, sin_angle_eq hBC hBA,
        cos_angle_eq]
    have hnormA : 0 < ‖B - A‖ := norm_pos_of_ne_zero hAB
    have hnormC : 0 < ‖C - A‖ := norm_pos_of_ne_zero hAC
    have hnormB : 0 < ‖C - B‖ := norm_pos_of_ne_zero hBC
    rw [← hc1, hnAB, hnAC, hnBC]
    have hcsq : |cross (B - A) (C - A)| ^ 2 = (cross (B - A) (C - A)) ^ 2 := sq_abs _
    have hiden :
        dot (B - A) (C - A) * dot (C - B) (A - B) - (cross (B - A) (C - A)) ^ 2 +
          dot (A - C) (B - C) * ‖A - B‖ ^ 2 = 0 := by
      rw [norm_sq_eq_dot]
      simp only [dot, cross, PiLp.sub_apply]; ring
    have hprod : ‖A - B‖ ≠ 0 := norm_ne_zero_iff.mpr hBA
    have hprod2 : ‖A - C‖ ≠ 0 := norm_ne_zero_iff.mpr hCA
    have hprod3 : ‖B - C‖ ≠ 0 := norm_ne_zero_iff.mpr hCB
    field_simp
    nlinarith [hcsq, hiden, norm_sq_eq_dot (A - B)]
  have h1mem : α + β ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.1.1, hb.2.1.1],
    by linarith [hb.1.2, hb.2.1.2]⟩
  have h2mem : Real.pi - γ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hb.2.2.2],
    by linarith [hb.2.2.1]⟩
  have heq := Real.injOn_cos h1mem h2mem hcos_sum
  linarith

private lemma law_of_sines_ratio {A B C : Plane} (h : acuteTriangle A B C) :
    ‖C - A‖ * Real.sin (angleAt C A B) = ‖B - A‖ * Real.sin (angleAt B C A) := by
  have hne := acute_ne h
  have hCA : A - C ≠ 0 := sub_ne_zero.mpr hne.2.2.symm
  have hCB : B - C ≠ 0 := sub_ne_zero.mpr hne.2.1
  have hBC : C - B ≠ 0 := sub_ne_zero.mpr hne.2.1.symm
  have hBA : A - B ≠ 0 := sub_ne_zero.mpr hne.1
  dsimp [angleAt]
  rw [sin_angle_eq hCA hCB, sin_angle_eq hBC hBA]
  have hc1 : cross (A - C) (B - C) = cross (C - B) (A - B) := by
    rw [← cross_cyclic2, cross_cyclic]
  rw [hc1, norm_sub_rev C A, norm_sub_rev C B, norm_sub_rev B A]
  have h1 : ‖A - C‖ ≠ 0 := norm_ne_zero_iff.mpr hCA
  have h2 : ‖B - C‖ ≠ 0 := norm_ne_zero_iff.mpr hCB
  have h3 : ‖A - B‖ ≠ 0 := norm_ne_zero_iff.mpr hBA
  field_simp

private lemma circumscribed_cross_eq {A0 B0 C0 A B C : Plane}
    (hcirc : circumscribed A0 B0 C0 A B C) :
    ∃ t1 t2 t3 : ℝ, 0 ≤ t1 ∧ t1 ≤ 1 ∧ 0 ≤ t2 ∧ t2 ≤ 1 ∧ 0 ≤ t3 ∧ t3 ≤ 1 ∧
      cross (B0 - A0) (C0 - A0) =
        (t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3)) * cross (B - A) (C - A) := by
  rcases hcirc with ⟨⟨t1, ht10, ht11, hA0⟩, ⟨t2, ht20, ht21, hB0⟩, ⟨t3, ht30, ht31, hC0⟩⟩
  refine ⟨t1, t2, t3, ht10, ht11, ht20, ht21, ht30, ht31, ?_⟩
  rw [hA0, hB0, hC0]
  simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma circumscribed_pos_cross {A0 B0 C0 A B C : Plane}
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0))
    (hcirc : circumscribed A0 B0 C0 A B C) :
    0 < cross (B - A) (C - A) := by
  rcases circumscribed_cross_eq hcirc with ⟨t1, t2, t3, ht10, ht11, ht20, ht21, ht30, ht31, hcross⟩
  have hcoeff : 0 ≤ t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3) := by
    nlinarith [mul_nonneg ht10 ht20, mul_nonneg (sub_nonneg.mpr ht11) (sub_nonneg.mpr ht21)]
  rw [hcross] at hpos0
  by_contra hle
  have hnonpos : cross (B - A) (C - A) ≤ 0 := not_lt.mp hle
  have : (t1 * t2 * t3 + (1 - t1) * (1 - t2) * (1 - t3)) * cross (B - A) (C - A) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoeff hnonpos
  linarith

/-! ### Stage 4: `solveLines` and support-function representation (CCW case) -/

private noncomputable def solveLines (m1 : Plane) (d1 : ℝ) (m2 : Plane) (d2 : ℝ) : Plane :=
  (1 / cross m1 m2) • (d1 • rot (-Real.pi / 2) m2 - d2 • rot (-Real.pi / 2) m1)

private lemma dot_rot_neg_pi_div_two (u v : Plane) :
    dot u (rot (-Real.pi / 2) v) = cross u v := by
  rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring]
  simp [dot, cross, rot]
  ring

private lemma solveLines_spec {m1 m2 : Plane} (h : cross m1 m2 ≠ 0) (d1 d2 : ℝ) :
    dot m1 (solveLines m1 d1 m2 d2) = d1 ∧ dot m2 (solveLines m1 d1 m2 d2) = d2 := by
  dsimp [solveLines]
  rw [dot_smul_right, dot_sub_right, dot_smul_right, dot_smul_right,
      dot_rot_neg_pi_div_two, dot_rot_neg_pi_div_two, cross_self]
  rw [dot_smul_right, dot_sub_right, dot_smul_right, dot_smul_right,
      dot_rot_neg_pi_div_two, dot_rot_neg_pi_div_two, cross_self, cross_antisymm m2 m1]
  constructor <;> field_simp <;> ring

private lemma vec_eq_of_dot_eq {m1 m2 X Y : Plane} (h : cross m1 m2 ≠ 0)
    (h1 : dot m1 X = dot m1 Y) (h2 : dot m2 X = dot m2 Y) : X = Y := by
  have hd1 : m1 0 * (X 0 - Y 0) + m1 1 * (X 1 - Y 1) = 0 := by
    simp only [dot] at h1; linarith
  have hd2 : m2 0 * (X 0 - Y 0) + m2 1 * (X 1 - Y 1) = 0 := by
    simp only [dot] at h2; linarith
  have hdet : m1 0 * m2 1 - m1 1 * m2 0 ≠ 0 := by simpa [cross] using h
  have hx0 : X 0 - Y 0 = 0 := by
    have hmul : (m1 0 * m2 1 - m1 1 * m2 0) * (X 0 - Y 0) = 0 := by
      linear_combination m2 1 * hd1 - m1 1 * hd2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hx1 : X 1 - Y 1 = 0 := by
    have hmul : (m1 0 * m2 1 - m1 1 * m2 0) * (X 1 - Y 1) = 0 := by
      linear_combination -m2 0 * hd1 + m1 0 * hd2
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  ext i; fin_cases i
  · exact sub_eq_zero.mp hx0
  · exact sub_eq_zero.mp hx1

private lemma solveLines_unique {m1 m2 X : Plane} (h : cross m1 m2 ≠ 0) {d1 d2 : ℝ}
    (h1 : dot m1 X = d1) (h2 : dot m2 X = d2) : X = solveLines m1 d1 m2 d2 := by
  have hs := solveLines_spec h d1 d2
  exact vec_eq_of_dot_eq h (h1.trans hs.1.symm) (h2.trans hs.2.symm)

private lemma sin_rot_zero_sum {α β γ : ℝ} (hsum : α + β + γ = Real.pi) (v : Plane) :
    Real.sin α • v + Real.sin β • rot (γ - Real.pi) v +
      Real.sin γ • rot (Real.pi - β) v = 0 := by
  have hα : α = Real.pi - (β + γ) := by linarith
  have hsinα : Real.sin α = Real.sin β * Real.cos γ + Real.cos β * Real.sin γ := by
    rw [hα, Real.sin_pi_sub, Real.sin_add]
  ext i; fin_cases i <;>
    simp [rot, Real.cos_sub, Real.sin_sub] <;>
    rw [hsinα] <;> ring

private lemma dot_rot_right (θ : ℝ) (u v : Plane) :
    dot u (rot θ v) = dot (rot (-θ) u) v := by
  rw [dot_comm, dot_rot_left, dot_comm]

private lemma dot_vecV_ccw {A0 B0 C0 : Plane} (hpos : 0 < cross (B0 - A0) (C0 - A0))
    {α β γ : ℝ} (na : Plane) :
    dot na (vecV A0 B0 C0 α β γ) =
      dot na A0 * Real.sin α +
        dot (rot (Real.pi - γ) na) B0 * Real.sin β +
        dot (rot (Real.pi + β) na) C0 * Real.sin γ := by
  dsimp [vecV]
  split_ifs
  rw [dot_add_right, dot_add_right, dot_smul_right, dot_smul_right, dot_smul_right]
  rw [dot_rot_right (γ - Real.pi), dot_rot_right (Real.pi - β)]
  have h1 : -(γ - Real.pi) = Real.pi - γ := by ring
  have h2 : -(Real.pi - β) = Real.pi + β - 2 * Real.pi := by ring
  rw [h1]
  have hrot2 : rot (-(Real.pi - β)) na = rot (Real.pi + β) na := by
    rw [h2, sub_eq_add_neg, rot_add_angle]
    have htwopi : rot (-(2 * Real.pi)) na = na := by
      ext i; fin_cases i <;> simp [rot]
    rw [htwopi]
  rw [hrot2]
  ring

private noncomputable def mkA (na B0 C0 : Plane) (β γ : ℝ) : Plane :=
  let nb := rot (Real.pi - γ) na
  let nc := rot (Real.pi + β) na
  solveLines nb (dot nb B0) nc (dot nc C0)

private noncomputable def mkB (na A0 C0 : Plane) (β : ℝ) : Plane :=
  let nc := rot (Real.pi + β) na
  solveLines nc (dot nc C0) na (dot na A0)

private noncomputable def mkC (na A0 B0 : Plane) (γ : ℝ) : Plane :=
  let nb := rot (Real.pi - γ) na
  solveLines na (dot na A0) nb (dot nb B0)

private lemma cross_nb_nc {na : Plane} (hna : ‖na‖ = 1) {α β γ : ℝ}
    (hsum : α + β + γ = Real.pi) :
    cross (rot (Real.pi - γ) na) (rot (Real.pi + β) na) = Real.sin α := by
  rw [cross_rot_left, ← rot_add_angle]
  have h : -(Real.pi - γ) + (Real.pi + β) = β + γ := by ring
  rw [h, cross_rot_self, hna, one_pow, mul_one]
  have hα : α = Real.pi - (β + γ) := by linarith
  rw [hα, Real.sin_pi_sub]

private lemma cross_nc_na {na : Plane} (hna : ‖na‖ = 1) (β : ℝ) :
    cross (rot (Real.pi + β) na) na = Real.sin β := by
  rw [cross_antisymm, cross_rot_self, hna, one_pow, mul_one,
      show Real.pi + β = β + Real.pi by ring, Real.sin_add_pi]
  ring

private lemma cross_na_nb {na : Plane} (hna : ‖na‖ = 1) (γ : ℝ) :
    cross na (rot (Real.pi - γ) na) = Real.sin γ := by
  rw [cross_rot_self, hna, one_pow, mul_one, Real.sin_pi_sub]

private lemma normal_zero_sum {α β γ : ℝ} (hsum : α + β + γ = Real.pi) (na : Plane) :
    Real.sin α • na + Real.sin β • rot (Real.pi - γ) na +
      Real.sin γ • rot (Real.pi + β) na = 0 := by
  have hα : α = Real.pi - (β + γ) := by linarith
  have hsinα : Real.sin α = Real.sin β * Real.cos γ + Real.cos β * Real.sin γ := by
    rw [hα, Real.sin_pi_sub, Real.sin_add]
  ext i; fin_cases i <;>
    simp [rot, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add] <;>
    rw [hsinα] <;> ring

private lemma mk_sides {na A0 B0 C0 : Plane} (hna : ‖na‖ = 1)
    {α β γ : ℝ} (hsum : α + β + γ = Real.pi)
    (hsα : Real.sin α ≠ 0) (hsβ : Real.sin β ≠ 0) (hsγ : Real.sin γ ≠ 0) :
    let A := mkA na B0 C0 β γ
    let B := mkB na A0 C0 β
    let C := mkC na A0 B0 γ
    let S := dot na A0 * Real.sin α +
      dot (rot (Real.pi - γ) na) B0 * Real.sin β +
      dot (rot (Real.pi + β) na) C0 * Real.sin γ
    let ua := rot (Real.pi / 2) na
    let ub := rot (Real.pi - γ) ua
    let uc := rot (Real.pi + β) ua
    C - B = (S / (Real.sin β * Real.sin γ)) • ua ∧
      A - C = (S / (Real.sin γ * Real.sin α)) • ub ∧
      B - A = (S / (Real.sin α * Real.sin β)) • uc := by
  intro A B C S ua ub uc
  set nb := rot (Real.pi - γ) na
  set nc := rot (Real.pi + β) na
  have hbc : cross nb nc ≠ 0 := by rw [cross_nb_nc hna hsum]; exact hsα
  have hca : cross nc na ≠ 0 := by rw [cross_nc_na hna β]; exact hsβ
  have hab : cross na nb ≠ 0 := by rw [cross_na_nb hna γ]; exact hsγ
  have hA := solveLines_spec hbc (dot nb B0) (dot nc C0)
  have hB := solveLines_spec hca (dot nc C0) (dot na A0)
  have hC := solveLines_spec hab (dot na A0) (dot nb B0)
  change dot nb A = dot nb B0 ∧ dot nc A = dot nc C0 at hA
  change dot nc B = dot nc C0 ∧ dot na B = dot na A0 at hB
  change dot na C = dot na A0 ∧ dot nb C = dot nb B0 at hC
  have hdot_na_ua : dot na ua = 0 := by
    dsimp [ua]; rw [dot_rot_self, Real.cos_pi_div_two, zero_mul]
  have hdot_nb_ua : dot nb ua = Real.sin γ := by
    dsimp [nb, ua]; rw [dot_rot_left, ← rot_add_angle]
    rw [show -(Real.pi - γ) + Real.pi / 2 = γ - Real.pi / 2 by ring]
    rw [dot_rot_self, hna, one_pow, mul_one, Real.cos_sub_pi_div_two]
  have hdot_nb_ub : dot nb ub = 0 := by
    dsimp [nb, ub, ua]; rw [dot_rot_rot, dot_rot_self, Real.cos_pi_div_two, zero_mul]
  have hdot_nc_ub : dot nc ub = Real.sin α := by
    dsimp [nc, ub, ua]; rw [dot_rot_left, ← rot_add_angle, ← rot_add_angle]
    rw [show -(Real.pi + β) + (Real.pi - γ) + Real.pi / 2 = Real.pi / 2 - (β + γ) by ring]
    rw [dot_rot_self, hna, one_pow, mul_one, Real.cos_pi_div_two_sub]
    have hα : α = Real.pi - (β + γ) := by linarith
    rw [hα, Real.sin_pi_sub]
  have hdot_nc_uc : dot nc uc = 0 := by
    dsimp [nc, uc, ua]; rw [dot_rot_rot, dot_rot_self, Real.cos_pi_div_two, zero_mul]
  have hdot_na_uc : dot na uc = Real.sin β := by
    dsimp [uc, ua]; rw [← rot_add_angle]
    rw [show Real.pi + β + Real.pi / 2 = Real.pi / 2 + (Real.pi + β) by ring]
    rw [dot_rot_self, hna, one_pow, mul_one, Real.cos_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
      show Real.pi + β = β + Real.pi by ring, Real.sin_add_pi, neg_neg]
  have hsum_dot : ∀ X : Plane,
      Real.sin α * dot na X + Real.sin β * dot nb X + Real.sin γ * dot nc X = 0 := by
    intro X
    have hid := normal_zero_sum hsum na
    have h0 : dot (Real.sin α • na + Real.sin β • nb + Real.sin γ • nc) X = 0 := by
      rw [hid]; simp [dot]
    simpa [dot_add_left, dot_smul_left] using h0
  refine ⟨?_, ?_, ?_⟩
  · apply vec_eq_of_dot_eq hab
    · rw [dot_sub_right, hC.1, hB.2, sub_self, dot_smul_right, hdot_na_ua, mul_zero]
    · rw [dot_sub_right, hC.2, dot_smul_right, hdot_nb_ua]
      have hXB := hsum_dot B
      rw [hB.1, hB.2] at hXB
      dsimp [S]; field_simp; linarith
  · apply vec_eq_of_dot_eq hbc
    · rw [dot_sub_right, hA.1, hC.2, sub_self, dot_smul_right, hdot_nb_ub, mul_zero]
    · rw [dot_sub_right, hA.2, dot_smul_right, hdot_nc_ub]
      have hXC := hsum_dot C
      rw [hC.1, hC.2] at hXC
      dsimp [S]; field_simp; linarith
  · apply vec_eq_of_dot_eq hca
    · rw [dot_sub_right, hB.1, hA.2, sub_self, dot_smul_right, hdot_nc_uc, mul_zero]
    · rw [dot_sub_right, hB.2, dot_smul_right, hdot_na_uc]
      have hXA := hsum_dot A
      rw [hA.1, hA.2] at hXA
      dsimp [S]; field_simp; linarith

private lemma angle_eq_of_unit {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) (hdot : dot u v = Real.cos θ) :
    InnerProductGeometry.angle u v = θ := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; linarith
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; linarith
  have hcos : Real.cos (InnerProductGeometry.angle u v) = Real.cos θ := by
    rw [cos_angle_eq, hu, hv, mul_one, div_one, hdot]
  exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg u v,
    InnerProductGeometry.angle_le_pi u v⟩ ⟨hθ0, hθpi⟩ hcos

private lemma mk_triangle_props {na A0 B0 C0 A1 B1 C1 : Plane} (hna : ‖na‖ = 1)
    (h1 : acuteTriangle A1 B1 C1)
    (hS : 0 < dot na A0 * Real.sin (angleAt A1 B1 C1) +
      dot (rot (Real.pi - angleAt C1 A1 B1) na) B0 * Real.sin (angleAt B1 C1 A1) +
      dot (rot (Real.pi + angleAt B1 C1 A1) na) C0 * Real.sin (angleAt C1 A1 B1)) :
    let α := angleAt A1 B1 C1
    let β := angleAt B1 C1 A1
    let γ := angleAt C1 A1 B1
    let A := mkA na B0 C0 β γ
    let B := mkB na A0 C0 β
    let C := mkC na A0 B0 γ
    let S := dot na A0 * Real.sin α +
      dot (rot (Real.pi - γ) na) B0 * Real.sin β +
      dot (rot (Real.pi + β) na) C0 * Real.sin γ
    acuteTriangle A B C ∧
      similarWith A1 B1 C1 A B C ∧
      area A B C = S ^ 2 / (2 * Real.sin α * Real.sin β * Real.sin γ) := by
  intro α β γ A B C S
  have hb := acute_angles_bounds h1
  have hsum : α + β + γ = Real.pi := acute_angle_sum h1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb.1.1 (by linarith [hb.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 (by linarith [hb.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb.2.2.1 (by linarith [hb.2.2.2])
  have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1.1], hb.1.2⟩
  have hcβ : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.2.1.1], hb.2.1.2⟩
  have hcγ : 0 < Real.cos γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.2.2.1], hb.2.2.2⟩
  obtain ⟨hCB, hAC, hBA⟩ := mk_sides hna hsum hsα.ne' hsβ.ne' hsγ.ne'
  set ua := rot (Real.pi / 2) na
  set ub := rot (Real.pi - γ) ua
  set uc := rot (Real.pi + β) ua
  have hua : ‖ua‖ = 1 := by dsimp [ua]; rw [norm_rot, hna]
  have hub : ‖ub‖ = 1 := by dsimp [ub]; rw [norm_rot, hua]
  have huc : ‖uc‖ = 1 := by dsimp [uc]; rw [norm_rot, hua]
  have hB_A : B - A = (S / (Real.sin α * Real.sin β)) • uc := hBA
  have hC_A : C - A = (S / (Real.sin γ * Real.sin α)) • (-ub) := by
    rw [← neg_sub A C, hAC, smul_neg]
  have hA_B : A - B = (S / (Real.sin α * Real.sin β)) • (-uc) := by
    rw [← neg_sub B A, hBA, smul_neg]
  have hC_B : C - B = (S / (Real.sin β * Real.sin γ)) • ua := hCB
  have hA_C : A - C = (S / (Real.sin γ * Real.sin α)) • ub := hAC
  have hB_C : B - C = (S / (Real.sin β * Real.sin γ)) • (-ua) := by
    rw [← neg_sub C B, hCB, smul_neg]
  have hdot_uc_ub : dot uc (-ub) = Real.cos α := by
    rw [dot_comm, ← neg_one_smul ℝ ub, dot_smul_left]
    dsimp [uc, ub]; rw [dot_rot_left, ← rot_add_angle]
    rw [show -(Real.pi - γ) + (Real.pi + β) = β + γ by ring, dot_rot_self, hua, one_pow, mul_one]
    have hα : α = Real.pi - (β + γ) := by linarith
    rw [hα, Real.cos_pi_sub]; ring
  have hdot_ua_uc : dot ua (-uc) = Real.cos β := by
    rw [dot_comm, ← neg_one_smul ℝ uc, dot_smul_left]
    dsimp [uc]; rw [dot_comm _ ua, dot_rot_self, hua, one_pow, mul_one,
      show Real.pi + β = β + Real.pi by ring, Real.cos_add_pi]
    ring
  have hdot_ub_ua : dot ub (-ua) = Real.cos γ := by
    rw [dot_comm, ← neg_one_smul ℝ ua, dot_smul_left]
    dsimp [ub]; rw [dot_rot_self, hua, one_pow, mul_one, Real.cos_pi_sub]
    ring
  have hcross_uc_ub : cross uc (-ub) = Real.sin α := by
    rw [← neg_one_smul ℝ ub, cross_smul_right]
    dsimp [uc, ub]; rw [cross_rot_left, ← rot_add_angle]
    rw [show -(Real.pi + β) + (Real.pi - γ) = -(β + γ) by ring, cross_rot_self,
      hua, one_pow, mul_one, Real.sin_neg]
    have hα : α = Real.pi - (β + γ) := by linarith
    rw [hα, Real.sin_pi_sub]; ring
  have hcross_BA_CA : cross (B - A) (C - A) =
      S ^ 2 / (Real.sin α * Real.sin β * Real.sin γ) := by
    rw [hB_A, hC_A, cross_smul_left, cross_smul_right, hcross_uc_ub]
    field_simp
  have hdot_A : 0 < dot (B - A) (C - A) := by
    rw [hB_A, hC_A, dot_smul_left, dot_smul_right, hdot_uc_ub]
    positivity
  have hdot_B : 0 < dot (A - B) (C - B) := by
    rw [hA_B, hC_B, dot_smul_left, dot_smul_right, dot_comm (-uc) ua, hdot_ua_uc]
    positivity
  have hdot_C : 0 < dot (A - C) (B - C) := by
    rw [hA_C, hB_C, dot_smul_left, dot_smul_right, hdot_ub_ua]
    positivity
  have hnc : noncollinear A B C := by
    rw [noncollinear, hcross_BA_CA]
    positivity
  have hS0 : S ≠ 0 := hS.ne'
  refine ⟨⟨hnc, hdot_A, hdot_B, hdot_C⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp [angleAt]
    have hcos := cos_angle_eq (u := B - A) (v := C - A)
    rw [hB_A, hC_A, dot_smul_left, dot_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), huc,
      show ‖-ub‖ = 1 by rw [norm_neg, hub], mul_one, mul_one, hdot_uc_ub] at hcos
    have hcos' : Real.cos (InnerProductGeometry.angle (B - A) (C - A)) = Real.cos α := by
      rw [hB_A, hC_A, hcos]; field_simp
    dsimp [α, β, γ, angleAt] at *
    exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨hb.1.1.le, by linarith [hb.1.2, Real.pi_pos]⟩ hcos'
  · dsimp [angleAt]
    have hcos := cos_angle_eq (u := C - B) (v := A - B)
    rw [hC_B, hA_B, dot_smul_left, dot_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hua,
      show ‖-uc‖ = 1 by rw [norm_neg, huc], mul_one, mul_one, hdot_ua_uc] at hcos
    have hcos' : Real.cos (InnerProductGeometry.angle (C - B) (A - B)) = Real.cos β := by
      rw [hC_B, hA_B, hcos]; field_simp
    dsimp [α, β, γ, angleAt] at *
    exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨hb.2.1.1.le, by linarith [hb.2.1.2, Real.pi_pos]⟩ hcos'
  · dsimp [angleAt]
    have hcos := cos_angle_eq (u := A - C) (v := B - C)
    rw [hA_C, hB_C, dot_smul_left, dot_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hub,
      show ‖-ua‖ = 1 by rw [norm_neg, hua], mul_one, mul_one, hdot_ub_ua] at hcos
    have hcos' : Real.cos (InnerProductGeometry.angle (A - C) (B - C)) = Real.cos γ := by
      rw [hA_C, hB_C, hcos]; field_simp
    dsimp [α, β, γ, angleAt] at *
    exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨hb.2.2.1.le, by linarith [hb.2.2.2, Real.pi_pos]⟩ hcos'
  · dsimp [area]
    rw [hcross_BA_CA, abs_of_pos (by positivity)]
    ring

private lemma admissible_ccw_rep {A0 B0 C0 A1 B1 C1 A B C : Plane}
    (h1 : acuteTriangle A1 B1 C1)
    (hA : acuteTriangle A B C) (hsim : similarWith A1 B1 C1 A B C)
    (hcirc : circumscribed A0 B0 C0 A B C)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    let α := angleAt A1 B1 C1
    let β := angleAt B1 C1 A1
    let γ := angleAt C1 A1 B1
    let ua := (1 / ‖C - B‖) • (C - B)
    let na := rot (-Real.pi / 2) ua
    ‖na‖ = 1 ∧
      A = mkA na B0 C0 β γ ∧
      B = mkB na A0 C0 β ∧
      C = mkC na A0 B0 γ ∧
      0 < dot na (vecV A0 B0 C0 α β γ) ∧
      area A B C = (dot na (vecV A0 B0 C0 α β γ)) ^ 2 /
        (2 * Real.sin α * Real.sin β * Real.sin γ) := by
  intro α β γ ua na
  have hb := acute_angles_bounds h1
  have hsum : α + β + γ = Real.pi := acute_angle_sum h1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb.1.1 (by linarith [hb.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 (by linarith [hb.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb.2.2.1 (by linarith [hb.2.2.2])
  have hne := acute_ne hA
  have hBC : C - B ≠ 0 := sub_ne_zero.mpr hne.2.1.symm
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr hne.1.symm
  have hBA : A - B ≠ 0 := sub_ne_zero.mpr hne.1
  have hAC : C - A ≠ 0 := sub_ne_zero.mpr hne.2.2
  have hCA : A - C ≠ 0 := sub_ne_zero.mpr hne.2.2.symm
  have hCB : B - C ≠ 0 := sub_ne_zero.mpr hne.2.1
  have hnBC : 0 < ‖C - B‖ := norm_pos_of_ne_zero hBC
  have hnBA : 0 < ‖A - B‖ := norm_pos_of_ne_zero hBA
  have hnCA : 0 < ‖A - C‖ := norm_pos_of_ne_zero hCA
  have hua : ‖ua‖ = 1 := by
    dsimp [ua]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hnBC.ne']
  have hna : ‖na‖ = 1 := by dsimp [na]; rw [norm_rot, hua]
  have hua_eq : ua = rot (Real.pi / 2) na := by
    dsimp [na]; rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring, rot_add_neg]
  have hpos_tri : 0 < cross (B - A) (C - A) := circumscribed_pos_cross hpos0 hcirc
  -- unit vectors along A - B and A - C
  set wAB := (1 / ‖A - B‖) • (A - B)
  set wAC := (1 / ‖A - C‖) • (A - C)
  have hwAB_eq : wAB = rot β ua := by
    apply eq_rot_of_unit hua β
    · dsimp [wAB, ua]; rw [dot_smul_left, dot_smul_right]
      have hcos := cos_angle_eq (u := C - B) (v := A - B)
      rw [show InnerProductGeometry.angle (C - B) (A - B) = β from hsim.2.1] at hcos
      rw [hcos]; field_simp
    · dsimp [wAB, ua]; rw [cross_smul_left, cross_smul_right]
      have hc : cross (C - B) (A - B) = |cross (C - B) (A - B)| := by
        rw [← cross_cyclic]; exact (abs_of_pos hpos_tri).symm
      have hsin := sin_angle_eq hBC hBA
      rw [show InnerProductGeometry.angle (C - B) (A - B) = β from hsim.2.1] at hsin
      rw [hc, hsin]; field_simp
  have hwAC_eq : wAC = rot (Real.pi - γ) ua := by
    have h1eq : wAC = rot (-γ) (-ua) := by
      apply eq_rot_of_unit (by rw [norm_neg, hua]) (-γ)
      · rw [← neg_one_smul ℝ ua, dot_smul_left]
        dsimp [wAC, ua]
        rw [dot_smul_left, dot_smul_right,
          show -1 * (1 / ‖C - B‖ * (1 / ‖A - C‖ * dot (C - B) (A - C))) =
            1 / ‖B - C‖ * (1 / ‖A - C‖ * dot (B - C) (A - C)) by
              rw [norm_sub_rev C B]; simp [dot]; ring]
        have hcos := cos_angle_eq (u := B - C) (v := A - C)
        rw [show InnerProductGeometry.angle (B - C) (A - C) = γ from by
            rw [InnerProductGeometry.angle_comm]; exact hsim.2.2] at hcos
        rw [Real.cos_neg, hcos]
        field_simp
      · rw [← neg_one_smul ℝ ua, cross_smul_left]
        dsimp [wAC, ua]
        rw [cross_smul_left, cross_smul_right]
        have hc : cross (C - B) (A - C) = |cross (A - C) (B - C)| := by
          have : cross (C - B) (A - C) = cross (A - C) (B - C) := by
            simp only [cross, PiLp.sub_apply]; ring
          rw [this, ← cross_cyclic2, abs_of_pos hpos_tri]
        have hsin := sin_angle_eq hCA hCB
        rw [show InnerProductGeometry.angle (A - C) (B - C) = γ from hsim.2.2] at hsin
        rw [Real.sin_neg, hc, hsin, norm_sub_rev C B]
        field_simp
    rw [h1eq, rot_neg, show Real.pi - γ = Real.pi + (-γ) by ring, rot_add_angle, rot_pi]
  set nb := rot (Real.pi - γ) na
  set nc := rot (Real.pi + β) na
  have hbc : cross nb nc ≠ 0 := by rw [cross_nb_nc hna hsum]; exact hsα.ne'
  have hca : cross nc na ≠ 0 := by rw [cross_nc_na hna β]; exact hsβ.ne'
  have hab : cross na nb ≠ 0 := by rw [cross_na_nb hna γ]; exact hsγ.ne'
  have hdot_na_CB : dot na (C - B) = 0 := by
    have : C - B = ‖C - B‖ • ua := by dsimp [ua]; rw [smul_smul, mul_one_div_cancel hnBC.ne', one_smul]
    rw [this, dot_smul_right, hua_eq, dot_rot_self, Real.cos_pi_div_two, zero_mul, mul_zero]
  have hdot_nb_AC : dot nb (A - C) = 0 := by
    have : A - C = ‖A - C‖ • wAC := by dsimp [wAC]; rw [smul_smul, mul_one_div_cancel hnCA.ne', one_smul]
    rw [this, hwAC_eq, dot_smul_right, hua_eq]
    dsimp [nb]; rw [dot_rot_rot, dot_rot_self, Real.cos_pi_div_two, zero_mul, mul_zero]
  have hdot_nc_BA : dot nc (B - A) = 0 := by
    have : B - A = ‖A - B‖ • (-wAB) := by
      dsimp [wAB]; rw [smul_neg, smul_smul, mul_one_div_cancel hnBA.ne', one_smul, neg_sub]
    rw [this, hwAB_eq, dot_smul_right, hua_eq, ← rot_pi (rot β (rot (Real.pi / 2) na)),
      ← rot_add_angle, show Real.pi + β = Real.pi + β by rfl]
    dsimp [nc]; rw [dot_rot_rot, dot_rot_self, Real.cos_pi_div_two, zero_mul, mul_zero]
  rcases hcirc with ⟨⟨t1, _, _, hA0⟩, ⟨t2, _, _, hB0⟩, ⟨t3, _, _, hC0⟩⟩
  have hpa_B : dot na B = dot na A0 := by
    rw [hA0, dot_add_right, dot_smul_right, hdot_na_CB, mul_zero, add_zero]
  have hpa_C : dot na C = dot na A0 := by
    have : dot na C - dot na B = 0 := by rw [← dot_sub_right, hdot_na_CB]
    linarith
  have hpb_C : dot nb C = dot nb B0 := by
    rw [hB0, dot_add_right, dot_smul_right, hdot_nb_AC, mul_zero, add_zero]
  have hpb_A : dot nb A = dot nb B0 := by
    have : dot nb A - dot nb C = 0 := by rw [← dot_sub_right, hdot_nb_AC]
    linarith
  have hpc_A : dot nc A = dot nc C0 := by
    rw [hC0, dot_add_right, dot_smul_right, hdot_nc_BA, mul_zero, add_zero]
  have hpc_B : dot nc B = dot nc C0 := by
    have : dot nc B - dot nc A = 0 := by rw [← dot_sub_right, hdot_nc_BA]
    linarith
  have hA_eq : A = mkA na B0 C0 β γ := solveLines_unique hbc hpb_A hpc_A
  have hB_eq : B = mkB na A0 C0 β := solveLines_unique hca hpc_B hpa_B
  have hC_eq : C = mkC na A0 B0 γ := solveLines_unique hab hpa_C hpb_C
  have hV_eq := dot_vecV_ccw hpos0 (α := α) (β := β) (γ := γ) na
  set S := dot na A0 * Real.sin α + dot nb B0 * Real.sin β + dot nc C0 * Real.sin γ
  have hS_eq : S = dot na (vecV A0 B0 C0 α β γ) := hV_eq.symm
  obtain ⟨hCB_mk, _, _⟩ := mk_sides hna hsum hsα.ne' hsβ.ne' hsγ.ne'
  have hCB_s : C - B = (S / (Real.sin β * Real.sin γ)) • ua := by
    rw [hC_eq, hB_eq, hua_eq]; exact hCB_mk
  have hdot_ua : dot ua (C - B) = ‖C - B‖ := by
    dsimp [ua]; rw [dot_smul_left, ← norm_sq_eq_dot]
    field_simp
  have hS_pos : 0 < S := by
    have hdot_s : dot ua (C - B) = S / (Real.sin β * Real.sin γ) := by
      rw [hCB_s, dot_smul_right, ← norm_sq_eq_dot, hua, one_pow, mul_one]
    have hpos_div : 0 < S / (Real.sin β * Real.sin γ) := by linarith
    have hden : 0 < Real.sin β * Real.sin γ := mul_pos hsβ hsγ
    exact (div_pos_iff_of_pos_right hden).mp hpos_div
  have hprops := mk_triangle_props (A0 := A0) (B0 := B0) (C0 := C0) hna h1
    (by dsimp [S, α, β, γ] at hS_pos; exact hS_pos)
  dsimp only at hprops
  rw [← hA_eq, ← hB_eq, ← hC_eq] at hprops
  refine ⟨hna, hA_eq, hB_eq, hC_eq, by dsimp [α, β, γ] at hS_eq; rwa [← hS_eq], ?_⟩
  dsimp [α, β, γ] at hS_eq
  rw [← hS_eq]
  exact hprops.2.2

private lemma ccw_bound {A0 B0 C0 A1 B1 C1 A B C : Plane}
    (h1 : acuteTriangle A1 B1 C1)
    (hA : acuteTriangle A B C) (hsim : similarWith A1 B1 C1 A B C)
    (hcirc : circumscribed A0 B0 C0 A B C)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    area A B C ≤ maxAreaFor A0 B0 C0 A1 B1 C1 ∧
      (area A B C = maxAreaFor A0 B0 C0 A1 B1 C1 ↔
        cross (rot (-Real.pi / 2) ((1 / ‖C - B‖) • (C - B)))
          (vecV A0 B0 C0 (angleAt A1 B1 C1) (angleAt B1 C1 A1) (angleAt C1 A1 B1)) = 0) := by
  set α := angleAt A1 B1 C1
  set β := angleAt B1 C1 A1
  set γ := angleAt C1 A1 B1
  set V := vecV A0 B0 C0 α β γ
  set na := rot (-Real.pi / 2) ((1 / ‖C - B‖) • (C - B))
  have hb := acute_angles_bounds h1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb.1.1 (by linarith [hb.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 (by linarith [hb.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb.2.2.1 (by linarith [hb.2.2.2])
  have hden : 0 < 2 * Real.sin α * Real.sin β * Real.sin γ := by positivity
  obtain ⟨hna, _, _, _, _, harea⟩ := admissible_ccw_rep h1 hA hsim hcirc hpos0
  have hsq : (dot na V) ^ 2 + (cross na V) ^ 2 = ‖V‖ ^ 2 := by
    have := sq_dot_add_sq_cross na V
    rwa [hna, one_pow, one_mul] at this
  have hle : (dot na V) ^ 2 ≤ ‖V‖ ^ 2 := by linarith [sq_nonneg (cross na V)]
  have hmax : maxAreaFor A0 B0 C0 A1 B1 C1 =
      ‖V‖ ^ 2 / (2 * Real.sin α * Real.sin β * Real.sin γ) := rfl
  rw [harea, hmax]
  constructor
  · exact div_le_div_of_nonneg_right hle hden.le
  · constructor
    · intro heq
      have h1sq : (dot na V) ^ 2 = ‖V‖ ^ 2 := (div_left_inj₀ hden.ne').mp heq
      have hc0 : (cross na V) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hc0
    · intro hc0
      have h1sq : (dot na V) ^ 2 = ‖V‖ ^ 2 := by rw [hc0] at hsq; linarith
      rw [h1sq]

private lemma vecV_eq_neg_sum {A0 B0 C0 : Plane} (hpos0 : 0 < cross (B0 - A0) (C0 - A0))
    {α β γ : ℝ} (hsum : α + β + γ = Real.pi) :
    vecV A0 B0 C0 α β γ =
      -(Real.sin β • rot γ (B0 - A0) + Real.sin γ • rot (-β) (C0 - A0)) := by
  dsimp [vecV]; split_ifs
  have hid := sin_rot_zero_sum hsum A0
  have hrb1 : rot (γ - Real.pi) B0 = -rot γ B0 := by
    rw [show γ - Real.pi = -Real.pi + γ by ring, rot_add_angle]
    ext i; fin_cases i <;> simp [rot]
  have hrc1 : rot (Real.pi - β) C0 = -rot (-β) C0 := by
    rw [show Real.pi - β = Real.pi + (-β) by ring, rot_add_angle, rot_pi]
  have hrb2 : rot (γ - Real.pi) A0 = -rot γ A0 := by
    rw [show γ - Real.pi = -Real.pi + γ by ring, rot_add_angle]
    ext i; fin_cases i <;> simp [rot]
  have hrc2 : rot (Real.pi - β) A0 = -rot (-β) A0 := by
    rw [show Real.pi - β = Real.pi + (-β) by ring, rot_add_angle, rot_pi]
  rw [rot_sub, rot_sub, hrb1, hrc1]
  rw [hrb2, hrc2] at hid
  have hi0 := congrArg (fun v : Plane => v 0) hid
  have hi1 := congrArg (fun v : Plane => v 1) hid
  ext i; fin_cases i
  · simp at hi0 ⊢; linarith
  · simp at hi1 ⊢; linarith

private lemma eq_dot_smul_of_cross_eq_zero {u v : Plane} (hu : ‖u‖ = 1)
    (hc : cross v u = 0) : v = dot v u • u := by
  have hu2 : u 0 * u 0 + u 1 * u 1 = 1 := by
    have := norm_sq_eq_dot u; rw [hu, one_pow] at this; simpa [dot] using this.symm
  have hcv : v 0 * u 1 - v 1 * u 0 = 0 := by simpa [cross] using hc
  ext i; fin_cases i <;> simp [dot]
  · linear_combination u 1 * hcv - v 0 * hu2
  · linear_combination -u 0 * hcv - v 1 * hu2

private lemma isPedal_iff_cross_zero {A0 B0 C0 A1 B1 C1 A B C : Plane}
    (h1 : acuteTriangle A1 B1 C1)
    (hA : acuteTriangle A B C) (hsim : similarWith A1 B1 C1 A B C)
    (hcirc : circumscribed A0 B0 C0 A B C)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    isPedal A0 B0 C0 A B C ↔
      cross (rot (-Real.pi / 2) ((1 / ‖C - B‖) • (C - B)))
        (vecV A0 B0 C0 (angleAt A1 B1 C1) (angleAt B1 C1 A1) (angleAt C1 A1 B1)) = 0 := by
  set α := angleAt A1 B1 C1
  set β := angleAt B1 C1 A1
  set γ := angleAt C1 A1 B1
  set V := vecV A0 B0 C0 α β γ
  set na := rot (-Real.pi / 2) ((1 / ‖C - B‖) • (C - B))
  set nb := rot (Real.pi - γ) na
  set nc := rot (Real.pi + β) na
  have hb := acute_angles_bounds h1
  have hsum : α + β + γ = Real.pi := acute_angle_sum h1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb.1.1 (by linarith [hb.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb.2.1.1 (by linarith [hb.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb.2.2.1 (by linarith [hb.2.2.2])
  obtain ⟨hna, hA_eq, hB_eq, hC_eq, hS_pos, _⟩ := admissible_ccw_rep h1 hA hsim hcirc hpos0
  have hS : 0 < dot na V := hS_pos
  have hS_eq := dot_vecV_ccw hpos0 (α := α) (β := β) (γ := γ) na
  obtain ⟨hCB, hAC, hBA⟩ := mk_sides (A0 := A0) (B0 := B0) (C0 := C0) hna hsum hsα.ne' hsβ.ne' hsγ.ne'
  rw [← hB_eq, ← hC_eq, ← hS_eq] at hCB
  rw [← hA_eq, ← hC_eq, ← hS_eq] at hAC
  rw [← hB_eq, ← hA_eq, ← hS_eq] at hBA
  set ua := rot (Real.pi / 2) na
  set ub := rot (Real.pi - γ) ua
  set uc := rot (Real.pi + β) ua
  have hperp_a : ∀ P : Plane, dot (P - A0) (C - B) = 0 ↔ cross (P - A0) na = 0 := by
    intro P
    rw [hCB, dot_smul_right, mul_eq_zero]
    have hcoeff : dot na V / (Real.sin β * Real.sin γ) ≠ 0 := by positivity
    rw [or_iff_right hcoeff]
    dsimp [ua]
    have : dot (P - A0) (rot (Real.pi / 2) na) = -cross (P - A0) na := by
      simp [dot, cross, rot]; ring
    rw [this, neg_eq_zero]
  have hperp_b : ∀ P : Plane, dot (P - B0) (A - C) = 0 ↔ cross (P - B0) nb = 0 := by
    intro P
    rw [hAC, dot_smul_right, mul_eq_zero]
    have hcoeff : dot na V / (Real.sin γ * Real.sin α) ≠ 0 := by positivity
    rw [or_iff_right hcoeff]
    dsimp [nb, ub, ua]
    rw [← rot_add_angle, show Real.pi - γ + Real.pi / 2 = Real.pi / 2 + (Real.pi - γ) by ring,
      rot_add_angle]
    have : dot (P - B0) (rot (Real.pi / 2) nb) = -cross (P - B0) nb := by
      simp [dot, cross, rot]; ring
    rw [this, neg_eq_zero]
  have hperp_c : ∀ P : Plane, dot (P - C0) (B - A) = 0 ↔ cross (P - C0) nc = 0 := by
    intro P
    rw [hBA, dot_smul_right, mul_eq_zero]
    have hcoeff : dot na V / (Real.sin α * Real.sin β) ≠ 0 := by positivity
    rw [or_iff_right hcoeff]
    dsimp [nc, uc, ua]
    rw [← rot_add_angle, show Real.pi + β + Real.pi / 2 = Real.pi / 2 + (Real.pi + β) by ring,
      rot_add_angle]
    have : dot (P - C0) (rot (Real.pi / 2) nc) = -cross (P - C0) nc := by
      simp [dot, cross, rot]; ring
    rw [this, neg_eq_zero]
  have hna_nb : cross na nb = Real.sin γ := cross_na_nb hna γ
  have hna_nc : cross na nc = -Real.sin β := by
    rw [cross_antisymm, cross_nc_na hna β]
  have hconc_val : ∀ s : ℝ,
      Real.sin γ * cross (A0 + s • na - C0) nc +
        Real.sin β * cross (A0 + s • na - B0) nb = cross na V := by
    intro s
    rw [show A0 + s • na - C0 = (A0 - C0) + s • na by abel,
        show A0 + s • na - B0 = (A0 - B0) + s • na by abel,
        cross_add_left, cross_add_left, cross_smul_left, cross_smul_left,
        hna_nc, hna_nb]
    have hc1 : cross (A0 - C0) nc = cross (rot (-β) (C0 - A0)) na := by
      dsimp [nc]
      simp [cross, rot, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
      ring
    have hc2 : cross (A0 - B0) nb = cross (rot γ (B0 - A0)) na := by
      dsimp [nb]
      simp [cross, rot, Real.cos_sub, Real.sin_sub]
      ring
    rw [hc1, hc2,
      show Real.sin γ * (cross (rot (-β) (C0 - A0)) na + s * -Real.sin β) +
          Real.sin β * (cross (rot γ (B0 - A0)) na + s * Real.sin γ) =
        Real.sin γ * cross (rot (-β) (C0 - A0)) na +
          Real.sin β * cross (rot γ (B0 - A0)) na by ring,
      ← cross_smul_left, ← cross_smul_left, ← cross_add_left]
    have hV_eq : V = -(Real.sin β • rot γ (B0 - A0) + Real.sin γ • rot (-β) (C0 - A0)) :=
      vecV_eq_neg_sum hpos0 hsum
    have hcross_neg : cross (Real.sin γ • rot (-β) (C0 - A0) + Real.sin β • rot γ (B0 - A0)) na =
        cross (-V) na := by
      rw [show Real.sin γ • rot (-β) (C0 - A0) + Real.sin β • rot γ (B0 - A0) = -V by
        rw [hV_eq]; abel]
    rw [hcross_neg, ← neg_one_smul ℝ V, cross_smul_left, cross_antisymm]
    ring
  constructor
  · rintro ⟨P, hPa, hPb, hPc⟩
    rw [hperp_a] at hPa
    rw [hperp_b] at hPb
    rw [hperp_c] at hPc
    have hP : P = A0 + dot (P - A0) na • na := by
      have := eq_dot_smul_of_cross_eq_zero hna hPa
      exact eq_add_of_sub_eq' this
    rw [hP] at hPb hPc
    have := hconc_val (dot (P - A0) na)
    rw [hPb, hPc] at this
    linarith
  · intro hcV
    set s := -cross (A0 - B0) nb / Real.sin γ
    refine ⟨A0 + s • na, ?_, ?_, ?_⟩
    · rw [hperp_a, show A0 + s • na - A0 = s • na by abel, cross_smul_left, cross_self, mul_zero]
    · rw [hperp_b, show A0 + s • na - B0 = (A0 - B0) + s • na by abel,
        cross_add_left, cross_smul_left, hna_nb]
      dsimp [s]; field_simp; ring
    · rw [hperp_c]
      have hPb0 : cross (A0 + s • na - B0) nb = 0 := by
        rw [show A0 + s • na - B0 = (A0 - B0) + s • na by abel,
          cross_add_left, cross_smul_left, hna_nb]
        dsimp [s]; field_simp; ring
      have hv := hconc_val s
      rw [hcV, hPb0, mul_zero, add_zero, mul_eq_zero] at hv
      exact hv.resolve_left hsγ.ne'

/-! ### Stage 6: Existence, `vecV ≠ 0`, and `circumscribed` -/

private lemma vecV_ne_zero {A0 B0 C0 A1 B1 C1 : Plane}
    (h0 : acuteTriangle A0 B0 C0) (h1 : acuteTriangle A1 B1 C1)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    vecV A0 B0 C0 (angleAt A1 B1 C1) (angleAt B1 C1 A1) (angleAt C1 A1 B1) ≠ 0 := by
  set α := angleAt A1 B1 C1
  set β := angleAt B1 C1 A1
  set γ := angleAt C1 A1 B1
  set α0 := angleAt A0 B0 C0
  set V := vecV A0 B0 C0 α β γ
  have hb1 := acute_angles_bounds h1
  have hb0 := acute_angles_bounds h0
  have hsum1 : α + β + γ = Real.pi := acute_angle_sum h1
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb1.2.2.1 (by linarith [hb1.2.2.2])
  have hs_sum : 0 < Real.sin (α + α0) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hb1.1.1, hb0.1.1]) (by linarith [hb1.1.2, hb0.1.2])
  have hne0 := acute_ne h0
  have hAB0 : B0 - A0 ≠ 0 := sub_ne_zero.mpr hne0.1.symm
  have hAC0 : C0 - A0 ≠ 0 := sub_ne_zero.mpr hne0.2.2
  have hnAB0 : 0 < ‖B0 - A0‖ := norm_pos_of_ne_zero hAB0
  have hnAC0 : 0 < ‖C0 - A0‖ := norm_pos_of_ne_zero hAC0
  set u0 := (1 / ‖B0 - A0‖) • (B0 - A0)
  set w0 := (1 / ‖C0 - A0‖) • (C0 - A0)
  have hu0 : ‖u0‖ = 1 := by
    dsimp [u0]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hnAB0.ne']
  have hw0_eq : w0 = rot α0 u0 := by
    apply eq_rot_of_unit hu0 α0
    · dsimp [w0, u0]; rw [dot_smul_left, dot_smul_right]
      have hcos := cos_angle_eq (u := B0 - A0) (v := C0 - A0)
      rw [show InnerProductGeometry.angle (B0 - A0) (C0 - A0) = α0 from rfl] at hcos
      rw [hcos]; field_simp
    · dsimp [w0, u0]; rw [cross_smul_left, cross_smul_right]
      have hc : cross (B0 - A0) (C0 - A0) = |cross (B0 - A0) (C0 - A0)| := (abs_of_pos hpos0).symm
      have hsin := sin_angle_eq hAB0 hAC0
      rw [show InnerProductGeometry.angle (B0 - A0) (C0 - A0) = α0 from rfl] at hsin
      rw [hc, hsin]; field_simp
  have hC0_eq : C0 - A0 = (‖C0 - A0‖ / ‖B0 - A0‖) • rot α0 (B0 - A0) := by
    have hw : C0 - A0 = ‖C0 - A0‖ • w0 := by
      dsimp [w0]; rw [smul_smul, mul_one_div_cancel hnAC0.ne', one_smul]
    nth_rw 1 [hw]; rw [hw0_eq]; dsimp [u0]; rw [rot_smul, smul_smul]; congr 1; field_simp [hnAB0.ne']
  have hcross_pos : 0 < cross (rot γ (B0 - A0)) V := by
    rw [show V = -(Real.sin β • rot γ (B0 - A0) + Real.sin γ • rot (-β) (C0 - A0)) from
      vecV_eq_neg_sum hpos0 hsum1]
    rw [← neg_one_smul ℝ, cross_smul_right, cross_add_right, cross_smul_right, cross_smul_right,
      cross_self, mul_zero, zero_add]
    rw [cross_rot_left, ← rot_add_angle, show -γ + -β = α - Real.pi by linarith,
      show α - Real.pi = -Real.pi + α by ring, rot_add_angle,
      show rot (-Real.pi) (rot α (C0 - A0)) = -rot α (C0 - A0) by
        ext i; fin_cases i <;> simp [rot],
      ← neg_one_smul ℝ (rot α (C0 - A0)), cross_smul_right,
      hC0_eq, rot_smul, ← rot_add_angle, cross_smul_right, cross_rot_self]
    have hval : (-1 : ℝ) * (Real.sin γ * ((-1 : ℝ) * (‖C0 - A0‖ / ‖B0 - A0‖ *
        (Real.sin (α + α0) * ‖B0 - A0‖ ^ 2)))) =
        Real.sin γ * ‖C0 - A0‖ * ‖B0 - A0‖ * Real.sin (α + α0) := by
      field_simp
    rw [hval]
    positivity
  intro hV0
  rw [hV0] at hcross_pos
  have : cross (rot γ (B0 - A0)) 0 = 0 := by simp [cross]
  rw [this] at hcross_pos
  exact lt_irrefl 0 hcross_pos

private lemma K_cos_lt_one {α β γ α0 β0 γ0 : ℝ}
    (hα : 0 < α ∧ α < Real.pi / 2) (hβ : 0 < β ∧ β < Real.pi / 2) (hγ : 0 < γ ∧ γ < Real.pi / 2)
    (hα0 : 0 < α0 ∧ α0 < Real.pi / 2) (hβ0 : 0 < β0 ∧ β0 < Real.pi / 2)
    (hγ0 : 0 < γ0 ∧ γ0 < Real.pi / 2)
    (hsum : α + β + γ = Real.pi) (hsum0 : α0 + β0 + γ0 = Real.pi) :
    Real.sin β0 * Real.sin γ * Real.cos (α + α0) < Real.sin γ0 * Real.sin β := by
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 (by linarith [hγ.2])
  have hsβ0 : 0 < Real.sin β0 := Real.sin_pos_of_pos_of_lt_pi hβ0.1 (by linarith [hβ0.2])
  have hsγ0 : 0 < Real.sin γ0 := Real.sin_pos_of_pos_of_lt_pi hγ0.1 (by linarith [hγ0.2])
  by_cases hcos : Real.cos (α + α0) ≤ 0
  · have hle : Real.sin β0 * Real.sin γ * Real.cos (α + α0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos hsβ0 hsγ).le hcos
    have hgt : 0 < Real.sin γ0 * Real.sin β := mul_pos hsγ0 hsβ
    linarith
  · push Not at hcos
    set x := Real.pi / 2 - β
    set y := Real.pi / 2 - β0
    have hx : 0 < x ∧ x < α := ⟨by dsimp [x]; linarith [hβ.2], by dsimp [x]; linarith [hγ.2, Real.pi_pos]⟩
    have hy : 0 < y ∧ y < α0 := ⟨by dsimp [y]; linarith [hβ0.2], by dsimp [y]; linarith [hγ0.2, Real.pi_pos]⟩
    have hsinβ : Real.sin β = Real.cos x := by
      rw [← Real.cos_pi_div_two_sub]
    have hsinβ0 : Real.sin β0 = Real.cos y := by
      rw [← Real.cos_pi_div_two_sub]
    have hsinγ : Real.sin γ = Real.cos (α - x) := by
      have : γ = Real.pi / 2 - (α - x) := by dsimp [x]; linarith
      rw [this, Real.sin_pi_div_two_sub]
    have hsinγ0 : Real.sin γ0 = Real.cos (α0 - y) := by
      have : γ0 = Real.pi / 2 - (α0 - y) := by dsimp [y]; linarith
      rw [this, Real.sin_pi_div_two_sub]
    have hcos_y_le : Real.cos y ≤ 1 := Real.cos_le_one y
    have hcos_ax_le : Real.cos (α - x) ≤ 1 := Real.cos_le_one (α - x)
    have hcos_x_gt : Real.cos α < Real.cos x :=
      Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hα.2, Real.pi_pos]⟩
        ⟨hα.1.le, by linarith [hα.2, Real.pi_pos]⟩ hx.2
    have hcos_ay_gt : Real.cos α0 < Real.cos (α0 - y) :=
      Real.strictAntiOn_cos ⟨by linarith [hy.2], by linarith [hα0.2, Real.pi_pos]⟩
        ⟨hα0.1.le, by linarith [hα0.2, Real.pi_pos]⟩ (by linarith [hy.1])
    have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], hα.2⟩
    have hcα0 : 0 < Real.cos α0 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα0.1], hα0.2⟩
    have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have hsα0 : 0 < Real.sin α0 := Real.sin_pos_of_pos_of_lt_pi hα0.1 (by linarith [hα0.2, Real.pi_pos])
    have hcos_sum_lt : Real.cos (α + α0) < Real.cos α * Real.cos α0 := by
      rw [Real.cos_add]; nlinarith only [mul_pos hsα hsα0]
    have hnum_le : Real.cos y * Real.cos (α - x) * Real.cos (α + α0) ≤ Real.cos (α + α0) := by
      have hcy0 : 0 ≤ Real.cos y := by rw [← hsinβ0]; exact hsβ0.le
      have hcax0 : 0 ≤ Real.cos (α - x) := by rw [← hsinγ]; exact hsγ.le
      have hmul1 : Real.cos y * Real.cos (α - x) ≤ 1 := by
        nlinarith only [hcos_y_le, hcos_ax_le, hcy0, hcax0]
      nlinarith only [hmul1, hcos]
    have hden_gt : Real.cos α * Real.cos α0 < Real.cos (α0 - y) * Real.cos x := by
      nlinarith only [hcos_ay_gt, hcos_x_gt, hcα, hcα0]
    rw [hsinβ, hsinβ0, hsinγ, hsinγ0]
    linarith

private lemma mk_onSegment_BC {A0 B0 C0 A1 B1 C1 : Plane}
    (h0 : acuteTriangle A0 B0 C0) (h1 : acuteTriangle A1 B1 C1)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    let α := angleAt A1 B1 C1
    let β := angleAt B1 C1 A1
    let γ := angleAt C1 A1 B1
    let V := vecV A0 B0 C0 α β γ
    let na := (1 / ‖V‖) • V
    onSegment (mkB na A0 C0 β) (mkC na A0 B0 γ) A0 := by
  intro α β γ V na
  have hb1 := acute_angles_bounds h1
  have hb0 := acute_angles_bounds h0
  have hsum1 : α + β + γ = Real.pi := acute_angle_sum h1
  have hsum0 : angleAt A0 B0 C0 + angleAt B0 C0 A0 + angleAt C0 A0 B0 = Real.pi := acute_angle_sum h0
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb1.1.1 (by linarith [hb1.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb1.2.1.1 (by linarith [hb1.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb1.2.2.1 (by linarith [hb1.2.2.2])
  have hsγ0 : 0 < Real.sin (angleAt C0 A0 B0) :=
    Real.sin_pos_of_pos_of_lt_pi hb0.2.2.1 (by linarith [hb0.2.2.2])
  have hVne : V ≠ 0 := vecV_ne_zero h0 h1 hpos0
  have hVpos : 0 < ‖V‖ := norm_pos_of_ne_zero hVne
  have hna : ‖na‖ = 1 := by
    dsimp [na]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hVpos.ne']
  set nb := rot (Real.pi - γ) na
  set nc := rot (Real.pi + β) na
  set ua := rot (Real.pi / 2) na
  set B := mkB na A0 C0 β
  set C := mkC na A0 B0 γ
  have hua : ‖ua‖ = 1 := by dsimp [ua]; rw [norm_rot, hna]
  have hca : cross nc na ≠ 0 := by rw [cross_nc_na hna β]; exact hsβ.ne'
  have hab : cross na nb ≠ 0 := by rw [cross_na_nb hna γ]; exact hsγ.ne'
  have hB := solveLines_spec hca (dot nc C0) (dot na A0)
  have hC := solveLines_spec hab (dot na A0) (dot nb B0)
  change dot nc B = dot nc C0 ∧ dot na B = dot na A0 at hB
  change dot na C = dot na A0 ∧ dot nb C = dot nb B0 at hC
  have hdot_na_B : dot (B - A0) na = 0 := by rw [dot_comm, dot_sub_right, hB.2, sub_self]
  have hdot_na_C : dot (C - A0) na = 0 := by rw [dot_comm, dot_sub_right, hC.1, sub_self]
  have hB_eq : B - A0 = dot (B - A0) ua • ua := by
    apply eq_dot_smul_of_cross_eq_zero hua
    have : cross (B - A0) ua = dot (B - A0) na := by
      dsimp [ua]; simp [dot, cross, rot]
    rw [this, hdot_na_B]
  have hC_eq : C - A0 = dot (C - A0) ua • ua := by
    apply eq_dot_smul_of_cross_eq_zero hua
    have : cross (C - A0) ua = dot (C - A0) na := by
      dsimp [ua]; simp [dot, cross, rot]
    rw [this, hdot_na_C]
  have hdot_nc_ua : dot nc ua = -Real.sin β := by
    dsimp [nc, ua]; rw [dot_rot_left, ← rot_add_angle,
      show -(Real.pi + β) + Real.pi / 2 = -(Real.pi / 2 + β) by ring,
      dot_rot_self, hna, one_pow, mul_one, Real.cos_neg, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have hdot_nb_ua : dot nb ua = Real.sin γ := by
    dsimp [nb, ua]; rw [dot_rot_left, ← rot_add_angle,
      show -(Real.pi - γ) + Real.pi / 2 = γ - Real.pi / 2 by ring,
      dot_rot_self, hna, one_pow, mul_one, Real.cos_sub_pi_div_two]
  have hsB_eq : dot (B - A0) ua * (-Real.sin β) = dot nc (C0 - A0) := by
    have h1eq : dot nc (B - A0) = dot nc (C0 - A0) := by
      rw [dot_sub_right, dot_sub_right, hB.1]
    rw [← h1eq]; nth_rw 2 [hB_eq]; rw [dot_smul_right, hdot_nc_ua]
  have hsC_eq : dot (C - A0) ua * Real.sin γ = dot nb (B0 - A0) := by
    have h1eq : dot nb (C - A0) = dot nb (B0 - A0) := by
      rw [dot_sub_right, dot_sub_right, hC.2]
    rw [← h1eq]; nth_rw 2 [hC_eq]; rw [dot_smul_right, hdot_nb_ua]
  -- Compute dot (rot (π + β) V) (C0 - A0) and dot (rot (π - γ) V) (B0 - A0)
  have hne0 := acute_ne h0
  have hAB0 : B0 - A0 ≠ 0 := sub_ne_zero.mpr hne0.1.symm
  have hAC0 : C0 - A0 ≠ 0 := sub_ne_zero.mpr hne0.2.2
  have hnAB0 : 0 < ‖B0 - A0‖ := norm_pos_of_ne_zero hAB0
  have hnAC0 : 0 < ‖C0 - A0‖ := norm_pos_of_ne_zero hAC0
  set α0 := angleAt A0 B0 C0
  set β0 := angleAt B0 C0 A0
  set γ0 := angleAt C0 A0 B0
  have hC0_rot : C0 - A0 = (‖C0 - A0‖ / ‖B0 - A0‖) • rot α0 (B0 - A0) := by
    set u0 := (1 / ‖B0 - A0‖) • (B0 - A0)
    set w0 := (1 / ‖C0 - A0‖) • (C0 - A0)
    have hu0 : ‖u0‖ = 1 := by
      dsimp [u0]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hnAB0.ne']
    have hw0_eq : w0 = rot α0 u0 := by
      apply eq_rot_of_unit hu0 α0
      · dsimp [w0, u0]; rw [dot_smul_left, dot_smul_right]
        have hcos := cos_angle_eq (u := B0 - A0) (v := C0 - A0)
        rw [show InnerProductGeometry.angle (B0 - A0) (C0 - A0) = α0 from rfl] at hcos
        rw [hcos]; field_simp
      · dsimp [w0, u0]; rw [cross_smul_left, cross_smul_right]
        have hc : cross (B0 - A0) (C0 - A0) = |cross (B0 - A0) (C0 - A0)| := (abs_of_pos hpos0).symm
        have hsin := sin_angle_eq hAB0 hAC0
        rw [show InnerProductGeometry.angle (B0 - A0) (C0 - A0) = α0 from rfl] at hsin
        rw [hc, hsin]; field_simp
    have hw : C0 - A0 = ‖C0 - A0‖ • w0 := by
      dsimp [w0]; rw [smul_smul, mul_one_div_cancel hnAC0.ne', one_smul]
    nth_rw 1 [hw, hw0_eq]; dsimp [u0]; rw [rot_smul, smul_smul]; congr 1; field_simp [hnAB0.ne']
  have hB0_rot : B0 - A0 = (‖B0 - A0‖ / ‖C0 - A0‖) • rot (-α0) (C0 - A0) := by
    nth_rw 2 [hC0_rot]; rw [rot_smul, rot_neg_add, smul_smul]
    have : ‖B0 - A0‖ / ‖C0 - A0‖ * (‖C0 - A0‖ / ‖B0 - A0‖) = 1 := by field_simp
    rw [this, one_smul]
  have hV_eq := vecV_eq_neg_sum hpos0 hsum1
  have hrot_nc_V : dot (rot (Real.pi + β) V) (C0 - A0) =
      ‖C0 - A0‖ * (Real.sin γ * ‖C0 - A0‖ - Real.sin β * ‖B0 - A0‖ * Real.cos (α + α0)) := by
    dsimp [V]
    rw [hV_eq, rot_neg, ← neg_one_smul ℝ, dot_smul_left, rot_add, rot_smul, rot_smul,
      ← rot_add_angle, ← rot_add_angle,
      show Real.pi + β + γ = 2 * Real.pi - α by linarith,
      show Real.pi + β + (-β) = Real.pi by ring, rot_pi,
      dot_add_left, dot_smul_left, dot_smul_left]
    have h2pi : rot (2 * Real.pi - α) (B0 - A0) = rot (-α) (B0 - A0) := by
      rw [sub_eq_add_neg, rot_add_angle]
      ext i; fin_cases i <;> simp [rot]
    have hdot1 : dot (rot (-α) (B0 - A0)) (C0 - A0) =
        ‖B0 - A0‖ * ‖C0 - A0‖ * Real.cos (α + α0) := by
      nth_rw 1 [hC0_rot]; rw [dot_smul_right, dot_rot_left, ← rot_add_angle,
        show -(-α) + α0 = α + α0 by ring, dot_rot_self, mul_comm (Real.cos (α + α0)),
        ← mul_assoc]
      have : ‖C0 - A0‖ / ‖B0 - A0‖ * ‖B0 - A0‖ ^ 2 = ‖B0 - A0‖ * ‖C0 - A0‖ := by field_simp
      rw [this]
    have hdot2 : dot (-(C0 - A0)) (C0 - A0) = -(‖C0 - A0‖ ^ 2) := by
      rw [← neg_one_smul ℝ (C0 - A0), dot_smul_left, ← norm_sq_eq_dot]; ring
    rw [h2pi, hdot1, hdot2]; ring
  have hrot_nb_V : dot (rot (Real.pi - γ) V) (B0 - A0) =
      ‖B0 - A0‖ * (Real.sin β * ‖B0 - A0‖ - Real.sin γ * ‖C0 - A0‖ * Real.cos (α + α0)) := by
    dsimp [V]
    rw [hV_eq, rot_neg, ← neg_one_smul ℝ, dot_smul_left, rot_add, rot_smul, rot_smul,
      ← rot_add_angle, ← rot_add_angle,
      show Real.pi - γ + γ = Real.pi by ring, rot_pi,
      show Real.pi - γ + (-β) = α by linarith,
      dot_add_left, dot_smul_left, dot_smul_left]
    have hdot1 : dot (-(B0 - A0)) (B0 - A0) = -(‖B0 - A0‖ ^ 2) := by
      rw [← neg_one_smul ℝ (B0 - A0), dot_smul_left, ← norm_sq_eq_dot]; ring
    have hdot2 : dot (rot α (C0 - A0)) (B0 - A0) =
        ‖B0 - A0‖ * ‖C0 - A0‖ * Real.cos (α + α0) := by
      nth_rw 1 [hB0_rot]; rw [dot_smul_right, dot_rot_left, ← rot_add_angle,
        show -α + -α0 = -(α + α0) by ring, dot_rot_self, Real.cos_neg]
      have : ‖B0 - A0‖ / ‖C0 - A0‖ * ‖C0 - A0‖ ^ 2 = ‖B0 - A0‖ * ‖C0 - A0‖ := by field_simp
      rw [mul_comm (Real.cos (α + α0)), ← mul_assoc, this]
    rw [hdot1, hdot2]; ring
  have hlos : ‖C0 - A0‖ * Real.sin γ0 = ‖B0 - A0‖ * Real.sin β0 := law_of_sines_ratio h0
  have hK1 : Real.sin β0 * Real.sin γ * Real.cos (α + α0) < Real.sin γ0 * Real.sin β :=
    K_cos_lt_one hb1.1 hb1.2.1 hb1.2.2 hb0.1 hb0.2.1 hb0.2.2 hsum1 hsum0
  have hK2 : Real.sin γ0 * Real.sin β * Real.cos (α + α0) < Real.sin β0 * Real.sin γ :=
    K_cos_lt_one hb1.1 hb1.2.2 hb1.2.1 hb0.1 hb0.2.2 hb0.2.1
      (by linarith) (by linarith)
  have hpos_B : 0 < dot nc (C0 - A0) := by
    dsimp [nc, na]; rw [rot_smul, dot_smul_left, hrot_nc_V]
    have hnum : 0 < Real.sin γ * ‖C0 - A0‖ - Real.sin β * ‖B0 - A0‖ * Real.cos (α + α0) := by
      have heq : (Real.sin γ * ‖C0 - A0‖ - Real.sin β * ‖B0 - A0‖ * Real.cos (α + α0)) * Real.sin γ0 =
          ‖B0 - A0‖ * (Real.sin β0 * Real.sin γ - Real.sin γ0 * Real.sin β * Real.cos (α + α0)) := by
        linear_combination Real.sin γ * hlos
      have hpos_rhs : 0 < ‖B0 - A0‖ * (Real.sin β0 * Real.sin γ - Real.sin γ0 * Real.sin β * Real.cos (α + α0)) :=
        mul_pos hnAB0 (by linarith)
      exact (mul_pos_iff_of_pos_right hsγ0).mp (by linarith)
    positivity
  have hpos_C : 0 < dot nb (B0 - A0) := by
    dsimp [nb, na]; rw [rot_smul, dot_smul_left, hrot_nb_V]
    have hnum : 0 < Real.sin β * ‖B0 - A0‖ - Real.sin γ * ‖C0 - A0‖ * Real.cos (α + α0) := by
      have heq : (Real.sin β * ‖B0 - A0‖ - Real.sin γ * ‖C0 - A0‖ * Real.cos (α + α0)) * Real.sin γ0 =
          ‖B0 - A0‖ * (Real.sin γ0 * Real.sin β - Real.sin β0 * Real.sin γ * Real.cos (α + α0)) := by
        linear_combination -Real.sin γ * Real.cos (α + α0) * hlos
      have hpos_rhs : 0 < ‖B0 - A0‖ * (Real.sin γ0 * Real.sin β - Real.sin β0 * Real.sin γ * Real.cos (α + α0)) :=
        mul_pos hnAB0 (by linarith)
      exact (mul_pos_iff_of_pos_right hsγ0).mp (by linarith)
    positivity
  have hsB_neg : dot (B - A0) ua < 0 := by
    have hdiv : dot (B - A0) ua = -dot nc (C0 - A0) / Real.sin β := by
      field_simp [hsβ.ne']; linarith
    rw [hdiv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos_B) hsβ
  have hsC_pos : 0 < dot (C - A0) ua := by
    have hdiv : dot (C - A0) ua = dot nb (B0 - A0) / Real.sin γ := by
      field_simp [hsγ.ne']; linarith
    rw [hdiv]
    exact div_pos hpos_C hsγ
  set sB := dot (B - A0) ua
  set sC := dot (C - A0) ua
  refine ⟨-sB / (sC - sB), div_nonneg (by linarith) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith), ?_⟩
  have hCB : C - B = (sC - sB) • ua := by
    rw [show C - B = (C - A0) - (B - A0) by abel, hC_eq, hB_eq, ← sub_smul]
  rw [hCB, smul_smul, show (-sB / (sC - sB)) * (sC - sB) = -sB by
    have hne : sC - sB ≠ 0 := by linarith
    field_simp,
    neg_smul, ← hB_eq]
  abel

private lemma vecV_cyclic {A0 B0 C0 : Plane}
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0))
    {α β γ : ℝ} (hsum : α + β + γ = Real.pi) :
    vecV B0 C0 A0 β γ α = rot (Real.pi - γ) (vecV A0 B0 C0 α β γ) := by
  have hpos1 : 0 < cross (C0 - B0) (A0 - B0) := by rwa [← cross_cyclic]
  dsimp [vecV]
  simp only [hpos0, hpos1, ↓reduceIte]
  rw [rot_add, rot_add, rot_smul, rot_smul, rot_smul,
    ← rot_add_angle, ← rot_add_angle]
  have h1 : Real.pi - γ + (γ - Real.pi) = 0 := by ring
  have h2 : Real.pi - γ + (Real.pi - β) = α - Real.pi + 2 * Real.pi := by linarith
  have h2pi : ∀ v : Plane, rot (α - Real.pi + 2 * Real.pi) v = rot (α - Real.pi) v := by
    intro v; rw [rot_add_angle, show rot (2 * Real.pi) v = v by ext i; fin_cases i <;> simp [rot]]
  rw [h1, rot_zero, h2, h2pi]
  abel

/-! ### Stage 7: Existence and uniqueness (CCW case) -/

private lemma statement_ccw {A0 B0 C0 A1 B1 C1 : Plane}
    (h0 : acuteTriangle A0 B0 C0) (h1 : acuteTriangle A1 B1 C1)
    (hpos0 : 0 < cross (B0 - A0) (C0 - A0)) :
    (∀ A B C : Plane,
        acuteTriangle A B C →
        similarWith A1 B1 C1 A B C →
        circumscribed A0 B0 C0 A B C →
        area A B C ≤ maxAreaFor A0 B0 C0 A1 B1 C1 ∧
          (area A B C = maxAreaFor A0 B0 C0 A1 B1 C1 ↔
            isPedal A0 B0 C0 A B C)) ∧
      (∃ A B C : Plane, IsMaximizer A0 B0 C0 A1 B1 C1 A B C) ∧
        (∀ A B C A' B' C' : Plane,
          IsMaximizer A0 B0 C0 A1 B1 C1 A B C →
          IsMaximizer A0 B0 C0 A1 B1 C1 A' B' C' →
          A = A' ∧ B = B' ∧ C = C') := by
  set α := angleAt A1 B1 C1
  set β := angleAt B1 C1 A1
  set γ := angleAt C1 A1 B1
  set V := vecV A0 B0 C0 α β γ
  have hb1 := acute_angles_bounds h1
  have hsum1 : α + β + γ = Real.pi := acute_angle_sum h1
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hb1.1.1 (by linarith [hb1.1.2])
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hb1.2.1.1 (by linarith [hb1.2.1.2])
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hb1.2.2.1 (by linarith [hb1.2.2.2])
  have hVne : V ≠ 0 := vecV_ne_zero h0 h1 hpos0
  have hVpos : 0 < ‖V‖ := norm_pos_of_ne_zero hVne
  refine ⟨?_, ?_, ?_⟩
  · intro A B C hA hsim hcirc
    obtain ⟨hle, heq⟩ := ccw_bound h1 hA hsim hcirc hpos0
    have hped := isPedal_iff_cross_zero h1 hA hsim hcirc hpos0
    exact ⟨hle, heq.trans hped.symm⟩
  · set na := (1 / ‖V‖) • V
    have hna : ‖na‖ = 1 := by
      dsimp [na]; rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hVpos.ne']
    have hS_pos : 0 < dot na V := by
      dsimp [na]; rw [dot_smul_left, ← norm_sq_eq_dot, one_div, sq, ← mul_assoc,
        inv_mul_cancel₀ hVpos.ne', one_mul]
      exact hVpos
    have hS_eq := dot_vecV_ccw hpos0 (α := α) (β := β) (γ := γ) na
    set A := mkA na B0 C0 β γ
    set B := mkB na A0 C0 β
    set C := mkC na A0 B0 γ
    have hprops := mk_triangle_props hna h1 (by rw [← hS_eq]; exact hS_pos)
    have harea : area A B C = maxAreaFor A0 B0 C0 A1 B1 C1 := by
      rw [hprops.2.2, ← hS_eq]
      have hd : dot na V = ‖V‖ := by
        dsimp [na]; rw [dot_smul_left, ← norm_sq_eq_dot, one_div, sq, ← mul_assoc,
          inv_mul_cancel₀ hVpos.ne', one_mul]
      rw [hd]; rfl
    have hcirc1 : onSegment B C A0 := mk_onSegment_BC h0 h1 hpos0
    -- Cyclic applications for B0 ∈ CA and C0 ∈ AB
    have h0_cyc1 : acuteTriangle B0 C0 A0 := by
      rcases h0 with ⟨hnc0, hdA0, hdB0, hdC0⟩
      refine ⟨?_, by rwa [dot_comm], by rwa [dot_comm], hdA0⟩
      rw [noncollinear, ← cross_cyclic]; exact hnc0
    have h1_cyc1 : acuteTriangle B1 C1 A1 := by
      rcases h1 with ⟨hnc1, hdA1, hdB1, hdC1⟩
      refine ⟨?_, by rwa [dot_comm], by rwa [dot_comm], hdA1⟩
      rw [noncollinear, ← cross_cyclic]; exact hnc1
    have hpos1 : 0 < cross (C0 - B0) (A0 - B0) := by rwa [← cross_cyclic]
    have hcirc2_raw := mk_onSegment_BC h0_cyc1 h1_cyc1 hpos1
    dsimp only at hcirc2_raw
    set nb := rot (Real.pi - γ) na
    set nc := rot (Real.pi + β) na
    have hnb_eq : (1 / ‖vecV B0 C0 A0 β γ α‖) • vecV B0 C0 A0 β γ α = nb := by
      have hvc := vecV_cyclic hpos0 hsum1
      dsimp [α, β, γ] at hvc
      rw [hvc, norm_rot]
      dsimp [nb, na]; rw [rot_smul]
    have hB_mkB : mkB nb B0 A0 γ = C := by
      have h1_rot : rot (Real.pi + γ) nb = na := by
        dsimp [nb]; rw [← rot_add_angle, show Real.pi + γ + (Real.pi - γ) = 2 * Real.pi by ring]
        ext i; fin_cases i <;> simp [rot]
      have hC_spec := solveLines_spec (by rw [cross_na_nb hna γ]; exact hsγ.ne') (dot na A0) (dot nb B0)
      dsimp [mkB]; rw [h1_rot]
      exact (solveLines_unique (by rw [cross_na_nb hna γ]; exact hsγ.ne')
        hC_spec.1 hC_spec.2).symm
    have hA_mkC : mkC nb B0 C0 α = A := by
      have h1_rot : rot (Real.pi - α) nb = nc := by
        dsimp [nb, nc]; rw [← rot_add_angle, show Real.pi - α + (Real.pi - γ) = Real.pi + β by linarith]
      have hA_spec := solveLines_spec (by rw [cross_nb_nc hna hsum1]; exact hsα.ne') (dot nb B0) (dot nc C0)
      dsimp [mkC]; rw [h1_rot]
      exact (solveLines_unique (by rw [cross_nb_nc hna hsum1]; exact hsα.ne')
        hA_spec.1 hA_spec.2).symm
    have hcirc2 : onSegment C A B0 := by
      dsimp [α, β, γ] at hnb_eq
      rw [hnb_eq, hB_mkB, hA_mkC] at hcirc2_raw
      exact hcirc2_raw
    -- Second cyclic shift for C0 ∈ AB
    have h0_cyc2 : acuteTriangle C0 A0 B0 := by
      rcases h0 with ⟨hnc0, hdA0, hdB0, hdC0⟩
      refine ⟨?_, hdC0, by rwa [dot_comm], by rwa [dot_comm]⟩
      rw [noncollinear, ← cross_cyclic2]; exact hnc0
    have h1_cyc2 : acuteTriangle C1 A1 B1 := by
      rcases h1 with ⟨hnc1, hdA1, hdB1, hdC1⟩
      refine ⟨?_, hdC1, by rwa [dot_comm], by rwa [dot_comm]⟩
      rw [noncollinear, ← cross_cyclic2]; exact hnc1
    have hpos2 : 0 < cross (A0 - C0) (B0 - C0) := by rwa [← cross_cyclic2]
    have hcirc3_raw := mk_onSegment_BC h0_cyc2 h1_cyc2 hpos2
    dsimp only at hcirc3_raw
    have hnc_eq : (1 / ‖vecV C0 A0 B0 γ α β‖) • vecV C0 A0 B0 γ α β = nc := by
      have hvc1 := vecV_cyclic hpos1 (by linarith : β + γ + α = Real.pi)
      have hvc0 := vecV_cyclic hpos0 hsum1
      dsimp [α, β, γ] at hvc1 hvc0
      rw [hvc1, hvc0, ← rot_add_angle, show Real.pi - α + (Real.pi - γ) = Real.pi + β by linarith,
        norm_rot]
      dsimp [nc, na]; rw [rot_smul]
    have hA_mkB : mkB nc C0 B0 α = A := by
      have h1_rot : rot (Real.pi + α) nc = nb := by
        dsimp [nb, nc]; rw [← rot_add_angle,
          show Real.pi + α + (Real.pi + β) = (Real.pi - γ) + 2 * Real.pi by linarith,
          rot_add_angle, show rot (2 * Real.pi) na = na by ext i; fin_cases i <;> simp [rot]]
      have hA_spec := solveLines_spec (by rw [cross_nb_nc hna hsum1]; exact hsα.ne') (dot nb B0) (dot nc C0)
      dsimp [mkB]; rw [h1_rot]
      exact (solveLines_unique (by rw [cross_nb_nc hna hsum1]; exact hsα.ne')
        hA_spec.1 hA_spec.2).symm
    have hB_mkC : mkC nc C0 A0 β = B := by
      have h1_rot : rot (Real.pi - β) nc = na := by
        dsimp [nc]; rw [← rot_add_angle, show Real.pi - β + (Real.pi + β) = 2 * Real.pi by ring]
        ext i; fin_cases i <;> simp [rot]
      have hB_spec := solveLines_spec (by rw [cross_nc_na hna β]; exact hsβ.ne') (dot nc C0) (dot na A0)
      dsimp [mkC]; rw [h1_rot]
      exact (solveLines_unique (by rw [cross_nc_na hna β]; exact hsβ.ne')
        hB_spec.1 hB_spec.2).symm
    have hcirc3 : onSegment A B C0 := by
      dsimp [α, β, γ] at hnc_eq
      rw [hnc_eq, hA_mkB, hB_mkC] at hcirc3_raw
      exact hcirc3_raw
    exact ⟨A, B, C, hprops.1, hprops.2.1, ⟨hcirc1, hcirc2, hcirc3⟩, harea⟩
  · intro A B C A' B' C' hM hM'
    rcases hM with ⟨hA, hsim, hcirc, harea⟩
    rcases hM' with ⟨hA', hsim', hcirc', harea'⟩
    obtain ⟨hna, hA_eq, hB_eq, hC_eq, hS_pos, _⟩ := admissible_ccw_rep h1 hA hsim hcirc hpos0
    obtain ⟨hna', hA_eq', hB_eq', hC_eq', hS_pos', _⟩ := admissible_ccw_rep h1 hA' hsim' hcirc' hpos0
    have hc := (ccw_bound h1 hA hsim hcirc hpos0).2.mp harea
    have hc' := (ccw_bound h1 hA' hsim' hcirc' hpos0).2.mp harea'
    set na := rot (-Real.pi / 2) ((1 / ‖C - B‖) • (C - B))
    set na' := rot (-Real.pi / 2) ((1 / ‖C' - B'‖) • (C' - B'))
    have hna_eq : na = (1 / ‖V‖) • V := by
      have hsq : (dot na V) ^ 2 = ‖V‖ ^ 2 := by
        have := sq_dot_add_sq_cross na V; rw [hna, one_pow, one_mul, hc, zero_pow two_ne_zero, add_zero] at this; exact this
      have hdot : dot na V = ‖V‖ := by nlinarith only [hsq, hS_pos, hVpos]
      have hsub : na = dot na ((1 / ‖V‖) • V) • ((1 / ‖V‖) • V) := by
        apply eq_dot_smul_of_cross_eq_zero
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hVpos.ne']
        · rw [cross_smul_right, hc, mul_zero]
      rw [hsub, dot_smul_right, hdot, one_div, inv_mul_cancel₀ hVpos.ne', one_smul]
    have hna_eq' : na' = (1 / ‖V‖) • V := by
      have hsq : (dot na' V) ^ 2 = ‖V‖ ^ 2 := by
        have := sq_dot_add_sq_cross na' V; rw [hna', one_pow, one_mul, hc', zero_pow two_ne_zero, add_zero] at this; exact this
      have hdot : dot na' V = ‖V‖ := by nlinarith only [hsq, hS_pos', hVpos]
      have hsub : na' = dot na' ((1 / ‖V‖) • V) • ((1 / ‖V‖) • V) := by
        apply eq_dot_smul_of_cross_eq_zero
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hVpos.ne']
        · rw [cross_smul_right, hc', mul_zero]
      rw [hsub, dot_smul_right, hdot, one_div, inv_mul_cancel₀ hVpos.ne', one_smul]
    have hna_same : na = na' := hna_eq.trans hna_eq'.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hA_eq, hA_eq', hna_same]
    · rw [hB_eq, hB_eq', hna_same]
    · rw [hC_eq, hC_eq', hna_same]

/-! ### Stage 8: Reflection reduction and `main` -/

private noncomputable def refl (v : Plane) : Plane := !₂[v 0, -v 1]

private lemma refl_refl (v : Plane) : refl (refl v) = v := by
  ext i; fin_cases i <;> simp [refl]

private lemma refl_add (u v : Plane) : refl (u + v) = refl u + refl v := by
  ext i; fin_cases i
  · simp [refl]
  · simp [refl]; ring

private lemma refl_sub (u v : Plane) : refl (u - v) = refl u - refl v := by
  ext i; fin_cases i
  · simp [refl]
  · simp [refl]; ring

private lemma refl_smul (c : ℝ) (v : Plane) : refl (c • v) = c • refl v := by
  ext i; fin_cases i <;> simp [refl]

private lemma dot_refl (u v : Plane) : dot (refl u) (refl v) = dot u v := by
  simp [dot, refl]

private lemma cross_refl (u v : Plane) : cross (refl u) (refl v) = -cross u v := by
  simp [cross, refl]; ring

private lemma norm_refl (v : Plane) : ‖refl v‖ = ‖v‖ := by
  have h : ‖refl v‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_eq_dot, norm_sq_eq_dot, dot_refl]
  nlinarith [norm_nonneg (refl v), norm_nonneg v]

private lemma rot_refl (θ : ℝ) (v : Plane) : rot θ (refl v) = refl (rot (-θ) v) := by
  ext i; fin_cases i
  · simp [rot, refl, Real.cos_neg, Real.sin_neg]
  · simp [rot, refl, Real.cos_neg, Real.sin_neg]; ring

private lemma angleAt_refl (V X Y : Plane) : angleAt (refl V) (refl X) (refl Y) = angleAt V X Y := by
  dsimp [angleAt]
  by_cases hX : X - V = 0
  · have hX' : refl X - refl V = 0 := by rw [← refl_sub, hX]; ext i; fin_cases i <;> simp [refl]
    rw [hX, hX', InnerProductGeometry.angle_zero_left, InnerProductGeometry.angle_zero_left]
  · by_cases hY : Y - V = 0
    · have hY' : refl Y - refl V = 0 := by rw [← refl_sub, hY]; ext i; fin_cases i <;> simp [refl]
      rw [hY, hY', InnerProductGeometry.angle_zero_right, InnerProductGeometry.angle_zero_right]
    · have hcos : Real.cos (InnerProductGeometry.angle (refl X - refl V) (refl Y - refl V)) =
          Real.cos (InnerProductGeometry.angle (X - V) (Y - V)) := by
        rw [cos_angle_eq, cos_angle_eq, ← refl_sub, ← refl_sub, dot_refl, norm_refl, norm_refl]
      exact Real.injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _,
        InnerProductGeometry.angle_le_pi _ _⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hcos

private lemma acuteTriangle_refl {A B C : Plane} :
    acuteTriangle (refl A) (refl B) (refl C) ↔ acuteTriangle A B C := by
  simp only [acuteTriangle, noncollinear, ← refl_sub, cross_refl, neg_ne_zero, dot_refl]

private lemma similarWith_refl {A1 B1 C1 A B C : Plane} :
    similarWith A1 B1 C1 (refl A) (refl B) (refl C) ↔ similarWith A1 B1 C1 A B C := by
  simp only [similarWith, angleAt_refl]

private lemma onSegment_refl {P Q X : Plane} :
    onSegment (refl P) (refl Q) (refl X) ↔ onSegment P Q X := by
  constructor
  · rintro ⟨t, ht0, ht1, hX⟩
    refine ⟨t, ht0, ht1, ?_⟩
    have := congrArg refl hX
    rw [refl_refl, refl_add, refl_smul, refl_sub, refl_refl, refl_refl] at this
    exact this
  · rintro ⟨t, ht0, ht1, hX⟩
    exact ⟨t, ht0, ht1, by rw [hX, refl_add, refl_smul, refl_sub]⟩

private lemma circumscribed_refl {A0 B0 C0 A B C : Plane} :
    circumscribed (refl A0) (refl B0) (refl C0) (refl A) (refl B) (refl C) ↔
      circumscribed A0 B0 C0 A B C := by
  simp only [circumscribed, onSegment_refl]

private lemma isPedal_refl {A0 B0 C0 A B C : Plane} :
    isPedal (refl A0) (refl B0) (refl C0) (refl A) (refl B) (refl C) ↔
      isPedal A0 B0 C0 A B C := by
  constructor
  · rintro ⟨P, h1, h2, h3⟩
    refine ⟨refl P, ?_, ?_, ?_⟩
    · rw [← dot_refl (refl P - A0) (C - B), refl_sub, refl_refl, refl_sub]; exact h1
    · rw [← dot_refl (refl P - B0) (A - C), refl_sub, refl_refl, refl_sub]; exact h2
    · rw [← dot_refl (refl P - C0) (B - A), refl_sub, refl_refl, refl_sub]; exact h3
  · rintro ⟨P, h1, h2, h3⟩
    refine ⟨refl P, ?_, ?_, ?_⟩
    · rw [← refl_sub, ← refl_sub, dot_refl]; exact h1
    · rw [← refl_sub, ← refl_sub, dot_refl]; exact h2
    · rw [← refl_sub, ← refl_sub, dot_refl]; exact h3

private lemma area_refl (A B C : Plane) : area (refl A) (refl B) (refl C) = area A B C := by
  dsimp [area]; rw [← refl_sub, ← refl_sub, cross_refl, abs_neg]

private lemma vecV_refl_neg {A0 B0 C0 : Plane} (hneg : cross (B0 - A0) (C0 - A0) < 0)
    (α β γ : ℝ) :
    vecV (refl A0) (refl B0) (refl C0) α β γ = refl (vecV A0 B0 C0 α β γ) := by
  have hpos : 0 < cross (refl B0 - refl A0) (refl C0 - refl A0) := by
    rw [← refl_sub, ← refl_sub, cross_refl]; linarith
  dsimp [vecV]
  simp only [hpos, ↓reduceIte, not_lt.mpr hneg.le]
  rw [refl_add, refl_add, refl_smul, refl_smul,
    refl_smul, rot_refl, rot_refl, show -(γ - Real.pi) = Real.pi - γ by ring,
    show -(Real.pi - β) = β - Real.pi by ring]

private lemma maxAreaFor_refl_neg {A0 B0 C0 A1 B1 C1 : Plane}
    (hneg : cross (B0 - A0) (C0 - A0) < 0) :
    maxAreaFor (refl A0) (refl B0) (refl C0) A1 B1 C1 =
      maxAreaFor A0 B0 C0 A1 B1 C1 := by
  dsimp [maxAreaFor, maxArea]
  rw [vecV_refl_neg hneg, norm_refl]

public theorem imo_1967_p4 : statement := by
  intro A0 B0 C0 A1 B1 C1 h0 h1
  by_cases hpos0 : 0 < cross (B0 - A0) (C0 - A0)
  · exact statement_ccw h0 h1 hpos0
  · have hneg0 : cross (B0 - A0) (C0 - A0) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos0) h0.1
    have hpos_r : 0 < cross (refl B0 - refl A0) (refl C0 - refl A0) := by
      rw [← refl_sub, ← refl_sub, cross_refl]; linarith
    obtain ⟨hbound, ⟨Ar, Br, Cr, hM⟩, huniq⟩ :=
      statement_ccw (acuteTriangle_refl.mpr h0) h1 hpos_r
    refine ⟨?_, ?_, ?_⟩
    · intro A B C hA hsim hcirc
      have hr := hbound (refl A) (refl B) (refl C)
        (acuteTriangle_refl.mpr hA) (similarWith_refl.mpr hsim) (circumscribed_refl.mpr hcirc)
      rw [area_refl, maxAreaFor_refl_neg hneg0, isPedal_refl] at hr
      exact hr
    · refine ⟨refl Ar, refl Br, refl Cr, ?_⟩
      rcases hM with ⟨hAr, hsimr, hcircr, harear⟩
      refine ⟨acuteTriangle_refl.mpr hAr, similarWith_refl.mpr hsimr,
        circumscribed_refl.mp (by simpa [refl_refl] using hcircr), ?_⟩
      rw [area_refl, ← maxAreaFor_refl_neg hneg0]; exact harear
    · intro A B C A' B' C' hM1 hM2
      have hM1r : IsMaximizer (refl A0) (refl B0) (refl C0) A1 B1 C1 (refl A) (refl B) (refl C) := by
        rcases hM1 with ⟨hA, hsim, hcirc, harea⟩
        exact ⟨acuteTriangle_refl.mpr hA, similarWith_refl.mpr hsim,
          circumscribed_refl.mpr hcirc, by rw [area_refl, maxAreaFor_refl_neg hneg0]; exact harea⟩
      have hM2r : IsMaximizer (refl A0) (refl B0) (refl C0) A1 B1 C1 (refl A') (refl B') (refl C') := by
        rcases hM2 with ⟨hA, hsim, hcirc, harea⟩
        exact ⟨acuteTriangle_refl.mpr hA, similarWith_refl.mpr hsim,
          circumscribed_refl.mpr hcirc, by rw [area_refl, maxAreaFor_refl_neg hneg0]; exact harea⟩
      obtain ⟨hAeq, hBeq, hCeq⟩ := huniq _ _ _ _ _ _ hM1r hM2r
      exact ⟨by simpa [refl_refl] using congrArg refl hAeq,
        by simpa [refl_refl] using congrArg refl hBeq,
        by simpa [refl_refl] using congrArg refl hCeq⟩

end Imo1967P4
