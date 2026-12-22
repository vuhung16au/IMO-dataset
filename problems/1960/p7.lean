/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1960/P7.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1960P7` -> `Imo1960P7`; `public theorem main`
-> `public theorem imo_1960_p7`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

namespace Imo1960P7

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The point `(x, y)` in the plane. -/
@[expose] public def pt (x y : ℝ) : Plane := !₂[x, y]

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument: `angleAt V X Y = ∠XVY`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The lower-left vertex `A = (-a/2, 0)` of the trapezoid. -/
@[expose] public noncomputable def lowerLeft (a : ℝ) : Plane := pt (-(a / 2)) 0

/-- The lower-right vertex `B = (a/2, 0)`. -/
@[expose] public noncomputable def lowerRight (a : ℝ) : Plane := pt (a / 2) 0

/-- The upper-left vertex `D = (-c/2, h)`. -/
@[expose] public noncomputable def upperLeft (c h : ℝ) : Plane :=
  pt (-(c / 2)) h

/-- The upper-right vertex `C = (c/2, h)`. -/
@[expose] public noncomputable def upperRight (c h : ℝ) : Plane :=
  pt (c / 2) h

/-- The point `P = (0, p)` on the axis of symmetry. -/
@[expose] public def axisPoint (p : ℝ) : Plane := pt 0 p

/-- Both legs `AD` and `BC` subtend right angles at `P = (0, p)`: the angle
`∠APD` at `P` equals `π/2`, and the angle `∠BPC` at `P` equals `π/2`. The
`angleAt` helper is vertex-first, so `angleAt P A D` is `∠APD` and
`angleAt P B C` is `∠BPC`. -/
@[expose] public noncomputable def rightAnglesAt (a c h p : ℝ) : Prop :=
  angleAt (axisPoint p) (lowerLeft a) (upperLeft c h) = Real.pi / 2 ∧
    angleAt (axisPoint p) (lowerRight a) (upperRight c h) = Real.pi / 2

/-- Complete statement of IMO 1960 Problem 7, all three parts.

The isosceles trapezoid has lower base `a`, upper base `c`, altitude `h > 0`,
and axis of symmetry `x = 0`; in coordinates
`A = (-a/2, 0)`, `B = (a/2, 0)`, `D = (-c/2, h)`, `C = (c/2, h)`.
A point on the axis is `P = (0, p)`.

(a) `rightAnglesAt a c h p` holds if and only if `h^2 ≥ a c` and
`p = (h ± √(h^2 - a c)) / 2`.

(b) When `rightAnglesAt a c h p` holds, the distances of `P` from the two
bases (the lines `y = 0` and `y = h`) are `|p|` and `|h - p|`; these are
`(h - √(h^2 - a c)) / 2` and `(h + √(h^2 - a c)) / 2` in either order.

(c) A suitable point `P` exists if and only if `h^2 ≥ a c`. Moreover:
if `a c < h^2` there are two distinct such points; if `a c = h^2` there is
exactly one, namely `p = h / 2` (distance `h / 2` from each base); if
`h^2 < a c` there is none. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ a c h : ℝ,
    0 < a → 0 < c → 0 < h →
      (∀ p : ℝ,
        rightAnglesAt a c h p ↔
          h ^ 2 ≥ a * c ∧
            (p = (h - Real.sqrt (h ^ 2 - a * c)) / 2 ∨
              p = (h + Real.sqrt (h ^ 2 - a * c)) / 2)) ∧
        (∀ p : ℝ, rightAnglesAt a c h p →
          ((|p| = (h - Real.sqrt (h ^ 2 - a * c)) / 2 ∧
              |h - p| = (h + Real.sqrt (h ^ 2 - a * c)) / 2) ∨
            (|p| = (h + Real.sqrt (h ^ 2 - a * c)) / 2 ∧
              |h - p| = (h - Real.sqrt (h ^ 2 - a * c)) / 2))) ∧
          ((∃ p : ℝ, rightAnglesAt a c h p) ↔ a * c ≤ h ^ 2) ∧
            (a * c < h ^ 2 →
              ∃ p1 p2 : ℝ,
                p1 ≠ p2 ∧ rightAnglesAt a c h p1 ∧
                  rightAnglesAt a c h p2) ∧
              (a * c = h ^ 2 → ∃! p : ℝ, rightAnglesAt a c h p) ∧
                (a * c = h ^ 2 →
                  ∀ p : ℝ, rightAnglesAt a c h p → p = h / 2) ∧
                  (h ^ 2 < a * c → ¬∃ p : ℝ, rightAnglesAt a c h p)

private lemma pt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    pt x₁ y₁ - pt x₂ y₂ = pt (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma inner_pt (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (pt x₁ y₁) (pt x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pt, mul_comm]

private lemma rightAnglesAt_iff (a c h p : ℝ) :
    rightAnglesAt a c h p ↔ p ^ 2 - h * p + a * c / 4 = 0 := by
  unfold rightAnglesAt angleAt axisPoint lowerLeft upperLeft lowerRight upperRight
  rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp only [pt_sub, inner_pt]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro hp
    constructor <;> linarith

private lemma quad_iff (a c h p : ℝ) :
    p ^ 2 - h * p + a * c / 4 = 0 ↔
      h ^ 2 ≥ a * c ∧
        (p = (h - Real.sqrt (h ^ 2 - a * c)) / 2 ∨
          p = (h + Real.sqrt (h ^ 2 - a * c)) / 2) := by
  constructor
  · intro hp
    have hsq : (p - h / 2) ^ 2 = (h ^ 2 - a * c) / 4 := by
      calc (p - h / 2) ^ 2 = (p ^ 2 - h * p + a * c / 4) + (h ^ 2 - a * c) / 4 := by ring
        _ = (h ^ 2 - a * c) / 4 := by rw [hp, zero_add]
    have hge : h ^ 2 ≥ a * c := by
      have hnn := sq_nonneg (p - h / 2)
      linarith
    have hs : Real.sqrt (h ^ 2 - a * c) ^ 2 = h ^ 2 - a * c :=
      Real.sq_sqrt (by linarith)
    have hsq2 : (p - h / 2) ^ 2 = (Real.sqrt (h ^ 2 - a * c) / 2) ^ 2 := by
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with hpos | hneg
    · exact ⟨hge, Or.inr (by linarith)⟩
    · exact ⟨hge, Or.inl (by linarith)⟩
  · rintro ⟨hge, hp | hp⟩
    · have hs : Real.sqrt (h ^ 2 - a * c) ^ 2 = h ^ 2 - a * c :=
        Real.sq_sqrt (by linarith)
      rw [hp]
      nlinarith
    · have hs : Real.sqrt (h ^ 2 - a * c) ^ 2 = h ^ 2 - a * c :=
        Real.sq_sqrt (by linarith)
      rw [hp]
      nlinarith

public theorem imo_1960_p7 : statement := by
  intro a c h ha hc hh
  have hiff : ∀ p : ℝ,
      rightAnglesAt a c h p ↔
        h ^ 2 ≥ a * c ∧
          (p = (h - Real.sqrt (h ^ 2 - a * c)) / 2 ∨
            p = (h + Real.sqrt (h ^ 2 - a * c)) / 2) := fun p =>
    (rightAnglesAt_iff a c h p).trans (quad_iff a c h p)
  refine ⟨hiff, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases (hiff p).mp hp with ⟨hge, hp1 | hp2⟩
    · have hs_nn : 0 ≤ Real.sqrt (h ^ 2 - a * c) := Real.sqrt_nonneg _
      have hs_sq : Real.sqrt (h ^ 2 - a * c) ^ 2 = h ^ 2 - a * c :=
        Real.sq_sqrt (by linarith)
      have hac : 0 < a * c := mul_pos ha hc
      have hs_lt : Real.sqrt (h ^ 2 - a * c) < h := by nlinarith
      have hp_pos : 0 < p := by linarith
      have hhp_pos : 0 < h - p := by linarith
      left
      rw [abs_of_pos hp_pos, abs_of_pos hhp_pos]
      constructor <;> linarith
    · have hs_nn : 0 ≤ Real.sqrt (h ^ 2 - a * c) := Real.sqrt_nonneg _
      have hs_sq : Real.sqrt (h ^ 2 - a * c) ^ 2 = h ^ 2 - a * c :=
        Real.sq_sqrt (by linarith)
      have hac : 0 < a * c := mul_pos ha hc
      have hs_lt : Real.sqrt (h ^ 2 - a * c) < h := by nlinarith
      have hp_pos : 0 < p := by linarith
      have hhp_pos : 0 < h - p := by linarith
      right
      rw [abs_of_pos hp_pos, abs_of_pos hhp_pos]
      constructor <;> linarith
  · constructor
    · rintro ⟨p, hp⟩
      exact ((hiff p).mp hp).1
    · intro hle
      exact ⟨(h - Real.sqrt (h ^ 2 - a * c)) / 2, (hiff _).mpr ⟨hle, Or.inl rfl⟩⟩
  · intro hlt
    refine ⟨(h - Real.sqrt (h ^ 2 - a * c)) / 2,
      (h + Real.sqrt (h ^ 2 - a * c)) / 2, ?_, ?_, ?_⟩
    · have hs_pos : 0 < Real.sqrt (h ^ 2 - a * c) :=
        Real.sqrt_pos.mpr (by linarith)
      linarith
    · exact (hiff _).mpr ⟨by linarith, Or.inl rfl⟩
    · exact (hiff _).mpr ⟨by linarith, Or.inr rfl⟩
  · intro heq
    refine ⟨h / 2, ?_, ?_⟩
    · have h0 : h ^ 2 - a * c = 0 := by linarith
      refine (hiff (h / 2)).mpr ⟨by linarith, Or.inl ?_⟩
      rw [h0, Real.sqrt_zero]
      ring
    · intro p hp
      have h0 : h ^ 2 - a * c = 0 := by linarith
      rcases (hiff p).mp hp with ⟨_, hp1 | hp2⟩
      · rw [h0, Real.sqrt_zero] at hp1
        linarith
      · rw [h0, Real.sqrt_zero] at hp2
        linarith
  · intro heq p hp
    have h0 : h ^ 2 - a * c = 0 := by linarith
    rcases (hiff p).mp hp with ⟨_, hp1 | hp2⟩
    · rw [h0, Real.sqrt_zero] at hp1
      linarith
    · rw [h0, Real.sqrt_zero] at hp2
      linarith
  · intro hlt ⟨p, hp⟩
    have hge := ((hiff p).mp hp).1
    linarith

end Imo1960P7
