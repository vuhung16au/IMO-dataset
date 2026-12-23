/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1960/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1960P6` -> `Imo1960P6`; `public theorem main`
-> `public theorem imo_1960_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

namespace Imo1960P6

/-- Three-dimensional Euclidean space, in Cartesian coordinates. -/
public abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The point `(x, y, z)` in space. -/
@[expose] public def pt (x y z : ℝ) : Space3 := !₂[x, y, z]

/-- The radius `r` of the sphere inscribed in a cone of revolution with base
radius `R` and height `H`. In the axial cross-section, the sphere becomes the
incircle of an isosceles triangle with base `2R`, height `H`, and equal sides
`√(R² + H²)`; its inradius is
`r = (R H) / (R + √(R² + H²))`. -/
@[expose] public noncomputable def insphereRadius (R H : ℝ) : ℝ :=
  R * H / (R + Real.sqrt (R ^ 2 + H ^ 2))

/-- The volume `V₁ = π R² H / 3` of the cone of revolution. -/
@[expose] public noncomputable def coneVolume (R H : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.pi * R ^ 2 * H

/-- The volume `V₂ = 2 π r³` of the right circular cylinder circumscribed about
the insphere of radius `r`, with one base in the base plane of the cone. The
cylinder has radius `r` and height `2r`. -/
@[expose] public noncomputable def cylinderVolume (R H : ℝ) : ℝ :=
  2 * Real.pi * (insphereRadius R H) ^ 3

/-- The angle subtended at the vertex of the cone by a diameter of its base.
In coordinates, put the vertex at the origin; the two endpoints of a diameter
give vectors `(R, 0, -H)` and `(-R, 0, -H)` from the vertex, and the angle
between them is `2 * arctan (R / H)`. -/
@[expose] public noncomputable def apexAngle (R H : ℝ) : ℝ :=
  InnerProductGeometry.angle (pt R 0 (-H)) (pt (-R) 0 (-H))

/-- Complete statement of IMO 1960 Problem 6, both parts.

For every cone of revolution with base radius `R > 0` and height `H > 0`, let
`V₁ = coneVolume R H` be the cone volume and `V₂ = cylinderVolume R H` be the
volume of the right circular cylinder circumscribed about the insphere with
one base in the base plane of the cone.

(a) `V₁ ≠ V₂` for every such cone.

(b) Over all admissible cones, the smallest value of the ratio `k = V₁ / V₂`
is `4/3`: every `k` occurring as `V₁ = k V₂` satisfies `k ≥ 4/3`, and
`k = 4/3` is attained. Moreover, in every minimizing configuration the angle
subtended at the vertex by a diameter of the base equals `arccos (7/9)`,
equivalently `2 * arctan (1 / (2√2))`. The straightedge-and-compass
construction of this angle (from `cos α = 7/9`) is given in
`years/1960/solutions/p6.tex`; the Lean statement records the exact value of
the angle. -/
@[expose] public noncomputable def statement : Prop :=
  (∀ R H : ℝ, 0 < R → 0 < H → coneVolume R H ≠ cylinderVolume R H) ∧
    (∀ k : ℝ,
      (∃ R H : ℝ,
        0 < R ∧ 0 < H ∧ coneVolume R H = k * cylinderVolume R H) →
        (4 / 3 : ℝ) ≤ k) ∧
      (∃ R H : ℝ,
        0 < R ∧ 0 < H ∧
          coneVolume R H = (4 / 3 : ℝ) * cylinderVolume R H) ∧
        (∀ R H : ℝ, 0 < R → 0 < H →
          coneVolume R H = (4 / 3 : ℝ) * cylinderVolume R H →
            apexAngle R H = Real.arccos (7 / 9))

private lemma cylinderVolume_pos {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    0 < cylinderVolume R H := by
  have hden : 0 < R + Real.sqrt (R ^ 2 + H ^ 2) := by positivity
  have hr : 0 < insphereRadius R H := by
    unfold insphereRadius
    positivity
  unfold cylinderVolume
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma cone_cylinder_rel {R H : ℝ} (hR : 0 < R) (hH : 0 < H) :
    let u := (R + Real.sqrt (R ^ 2 + H ^ 2)) / H
    1 < u ∧
      3 * (u ^ 2 - 1) * coneVolume R H = u ^ 4 * cylinderVolume R H ∧
      2 * u * R = (u ^ 2 - 1) * H := by
  intro u
  set s := Real.sqrt (R ^ 2 + H ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = R ^ 2 + H ^ 2 := Real.sq_sqrt (by positivity)
  have hs_gt : H < s := by nlinarith
  have hu_gt : 1 < u := by
    dsimp [u]
    rw [one_lt_div hH]
    linarith
  have hu_ne : u ≠ 0 := by linarith
  have hH_ne : H ≠ 0 := ne_of_gt hH
  have hden_ne : R + s ≠ 0 := by linarith
  have hu_eq : 2 * u * R = (u ^ 2 - 1) * H := by
    dsimp [u]
    field_simp [hH_ne]
    nlinarith [hs_sq]
  have hvol : 3 * (u ^ 2 - 1) * coneVolume R H = u ^ 4 * cylinderVolume R H := by
    unfold coneVolume cylinderVolume insphereRadius
    have hRs : R + Real.sqrt (R ^ 2 + H ^ 2) = u * H := by
      dsimp [u]
      field_simp [hH_ne]
    rw [hRs]
    field_simp [hu_ne, hH_ne]
    nlinarith [hu_eq]
  exact ⟨hu_gt, hvol, hu_eq⟩

private lemma apexAngle_minimizing {R H : ℝ} (hR : 0 < R)
    (hsq : H ^ 2 = 8 * R ^ 2) :
    apexAngle R H = Real.arccos (7 / 9) := by
  unfold apexAngle InnerProductGeometry.angle
  have hinner :
      inner ℝ (pt R 0 (-H)) (pt (-R) 0 (-H)) = 7 * R ^ 2 := by
    have h1 : inner ℝ (pt R 0 (-H)) (pt (-R) 0 (-H)) = H ^ 2 - R ^ 2 := by
      simp [pt, EuclideanSpace.inner_eq_star_dotProduct]
      ring
    linarith
  have hnorm1 : ‖pt R 0 (-H)‖ = 3 * R := by
    have h1 : ‖pt R 0 (-H)‖ ^ 2 = (3 * R) ^ 2 := by
      have hsq1 : ‖pt R 0 (-H)‖ ^ 2 = R ^ 2 + H ^ 2 := by
        simp [pt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      linarith
    have hn : 0 ≤ ‖pt R 0 (-H)‖ := norm_nonneg _
    nlinarith
  have hnorm2 : ‖pt (-R) 0 (-H)‖ = 3 * R := by
    have h1 : ‖pt (-R) 0 (-H)‖ ^ 2 = (3 * R) ^ 2 := by
      have hsq1 : ‖pt (-R) 0 (-H)‖ ^ 2 = R ^ 2 + H ^ 2 := by
        simp [pt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      linarith
    have hn : 0 ≤ ‖pt (-R) 0 (-H)‖ := norm_nonneg _
    nlinarith
  rw [hinner, hnorm1, hnorm2]
  have hR_ne : R ≠ 0 := ne_of_gt hR
  congr 1
  field_simp [hR_ne]
  ring

public theorem imo_1960_p6 : statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R H hR hH hEq
    set u := (R + Real.sqrt (R ^ 2 + H ^ 2)) / H
    rcases cone_cylinder_rel hR hH with ⟨hu_gt, hvol, -⟩
    have hV2 : 0 < cylinderVolume R H := cylinderVolume_pos hR hH
    rw [hEq] at hvol
    have hquad : (3 * (u ^ 2 - 1) - u ^ 4) * cylinderVolume R H = 0 := by linarith
    rcases mul_eq_zero.mp hquad with h0 | h0
    · nlinarith [sq_nonneg (u ^ 2 - 3 / 2 : ℝ)]
    · linarith
  · rintro k ⟨R, H, hR, hH, hEq⟩
    set u := (R + Real.sqrt (R ^ 2 + H ^ 2)) / H
    rcases cone_cylinder_rel hR hH with ⟨hu_gt, hvol, -⟩
    have hV2 : 0 < cylinderVolume R H := cylinderVolume_pos hR hH
    rw [hEq] at hvol
    have hquad : (3 * (u ^ 2 - 1) * k - u ^ 4) * cylinderVolume R H = 0 := by linarith
    have hk_eq : 3 * (u ^ 2 - 1) * k = u ^ 4 := by
      rcases mul_eq_zero.mp hquad with h0 | h0
      · linarith
      · linarith
    have hpos : 0 < 3 * (u ^ 2 - 1) := by nlinarith
    have hdiff : 0 ≤ 3 * (u ^ 2 - 1) * (k - 4 / 3) := by
      nlinarith [hk_eq, sq_nonneg (u ^ 2 - 2 : ℝ)]
    nlinarith
  · refine ⟨1, 2 * Real.sqrt 2, by norm_num, by positivity, ?_⟩
    have hs : Real.sqrt (1 ^ 2 + (2 * Real.sqrt 2) ^ 2) = 3 := by
      have h9 : 1 ^ 2 + (2 * Real.sqrt 2) ^ 2 = (3 : ℝ) ^ 2 := by
        have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      rw [h9, Real.sqrt_sq (by norm_num)]
    unfold coneVolume cylinderVolume insphereRadius
    rw [hs]
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
      rw [pow_succ, h2]
    ring_nf
    rw [h3]
    ring
  · intro R H hR hH hEq
    rcases cone_cylinder_rel hR hH with ⟨hu_gt, hvol, hu_eq⟩
    have hV2 : 0 < cylinderVolume R H := cylinderVolume_pos hR hH
    rw [hEq] at hvol
    have hquad :
        (4 * (((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) ^ 2 - 1) -
          ((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) ^ 4) * cylinderVolume R H = 0 := by
      linarith
    have hw : ((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) ^ 2 = 2 := by
      rcases mul_eq_zero.mp hquad with h0 | h0
      · nlinarith [sq_nonneg (((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) ^ 2 - 2)]
      · linarith
    have hsq : H ^ 2 = 8 * R ^ 2 := by
      have h2u : 2 * ((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) * R = H := by
        nlinarith [hu_eq, hw]
      have h4 : (2 * ((R + Real.sqrt (R ^ 2 + H ^ 2)) / H) * R) ^ 2 = H ^ 2 := by
        rw [h2u]
      nlinarith [hw, h4]
    exact apexAngle_minimizing hR hsq

end Imo1960P6
