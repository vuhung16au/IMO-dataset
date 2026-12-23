/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1981/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1981P5` -> `Imo1981P5`; `public theorem main`
-> `public theorem imo_1981_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace Imo1981P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from `X` to the line through `P` and `Q`, expressed with the
planar cross product. For `P ≠ Q` this is the usual distance to the line. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- `P` lies strictly inside the triangle `ABC`: `P = α•A + β•B + γ•C` with
`α, β, γ > 0` and `α + β + γ = 1`. -/
@[expose] public def strictlyInsideTriangle (A B C P : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `I` is the incenter of the non-degenerate triangle `ABC`: it lies strictly
inside the triangle and is equidistant from the three side lines. -/
@[expose] public noncomputable def isIncenter (I A B C : Plane) : Prop :=
  noncollinear A B C ∧
    strictlyInsideTriangle A B C I ∧
    0 < lineDist A B I ∧
    lineDist A B I = lineDist A C I ∧
    lineDist A C I = lineDist B C I

/-- `U` is the circumcenter of the non-degenerate triangle `ABC`: it is
equidistant from `A`, `B`, and `C`. -/
@[expose] public noncomputable def isCircumcenter (U A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist U A = dist U B ∧ dist U B = dist U C

/-- The closed disk with center `X` and radius `r` lies inside the triangle:
the center is strictly interior and its distance from each side line is at
least `r`. For `r > 0` this says exactly that the disk is contained in the
triangle. -/
@[expose] public noncomputable def diskInsideTriangle
    (A B C X : Plane) (r : ℝ) : Prop :=
  strictlyInsideTriangle A B C X ∧
    r ≤ lineDist A B X ∧
    r ≤ lineDist A C X ∧
    r ≤ lineDist B C X

/-- The circle with center `X` and radius `r` touches at least one pair of the
three sides of the triangle. Combined with `diskInsideTriangle`, this means
the disk is tangent to those sides. -/
@[expose] public noncomputable def touchesPair
    (A B C X : Plane) (r : ℝ) : Prop :=
  (lineDist A B X = r ∧ lineDist A C X = r) ∨
    (lineDist A B X = r ∧ lineDist B C X = r) ∨
      (lineDist A C X = r ∧ lineDist B C X = r)

/-- Three points are collinear. This convention includes coincident points;
it is the standard reading of the statement. -/
@[expose] public def collinear (X Y Z : Plane) : Prop :=
  cross (Y - X) (Z - X) = 0

/-- Complete statement of IMO 1981 Problem 5.

`A,B,C` form a non-degenerate triangle with incenter `I` and circumcenter `U`.
The points `X,Y,Z` are the centers of three congruent circles of common radius
`r > 0`. The three circles are distinct (pairwise distinct centers), pass
through the common point `O`, lie inside the triangle, and each touches a pair
of its sides. The conclusion is that `I`, `U`, and `O` are collinear.

The circles are interpreted as closed disks inside the triangle, so
`diskInsideTriangle` requires the center to be interior and the distance from
each side line to be at least the radius. The phrase "three congruent circles"
is read as three distinct circles; without distinctness the three circles
could all be the incircle and the conclusion would fail for a general point
of the incircle. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ (A B C I U O X Y Z : Plane) (r : ℝ),
    0 < r →
      noncollinear A B C →
        isIncenter I A B C →
          isCircumcenter U A B C →
            (X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X) →
              diskInsideTriangle A B C X r →
                diskInsideTriangle A B C Y r →
                  diskInsideTriangle A B C Z r →
                    touchesPair A B C X r →
                      touchesPair A B C Y r →
                        touchesPair A B C Z r →
                          dist O X = r →
                            dist O Y = r →
                              dist O Z = r →
                                collinear I U O

private lemma cross_swap (P Q X : Plane) :
    cross (Q - P) (X - P) = -cross (P - Q) (X - Q) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma lineDist_comm (P Q X : Plane) : lineDist P Q X = lineDist Q P X := by
  unfold lineDist
  rw [cross_swap, abs_neg, dist_comm P Q]

private lemma lineDist_bary {A B C X : Plane} {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ = 1)
    (hX : X = α • A + β • B + γ • C) :
    lineDist B C X = α * |cross (B - A) (C - A)| / dist B C ∧
    lineDist C A X = β * |cross (B - A) (C - A)| / dist C A ∧
    lineDist A B X = γ * |cross (B - A) (C - A)| / dist A B := by
  have hBC : cross (C - B) (X - B) = α * cross (B - A) (C - A) := by
    have hγ' : γ = 1 - α - β := by linarith
    rw [hγ'] at hX
    rw [hX]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hCA : cross (A - C) (X - C) = β * cross (B - A) (C - A) := by
    have hβ' : β = 1 - α - γ := by linarith
    rw [hβ'] at hX ⊢
    rw [hX]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hAB : cross (B - A) (X - A) = γ * cross (B - A) (C - A) := by
    have hα' : α = 1 - β - γ := by linarith
    rw [hα'] at hX
    rw [hX]
    simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold lineDist
    rw [hBC, abs_mul, abs_of_nonneg hα]
  · unfold lineDist
    rw [hCA, abs_mul, abs_of_nonneg hβ]
  · unfold lineDist
    rw [hAB, abs_mul, abs_of_nonneg hγ]

private lemma ray_A {A B C I X : Plane} {α β γ a b c s ρ r : ℝ}
    (hX : X = α • A + β • B + γ • C)
    (hI : I = (a / s) • A + (b / s) • B + (c / s) • C)
    (hβ : β = (r / ρ) * (b / s)) (hγ : γ = (r / ρ) * (c / s))
    (hα : α = (1 - r / ρ) + (r / ρ) * (a / s)) :
    X - I = (1 - r / ρ) • (A - I) := by
  have hX' : X = (1 - r / ρ) • A + (r / ρ) • I := by
    rw [hX, hI, hα, hβ, hγ]
    module
  rw [hX']
  have hcoef : r / ρ = 1 - (1 - r / ρ) := by ring
  rw [hcoef]
  module

private lemma ray_B {A B C I X : Plane} {α β γ a b c s ρ r : ℝ}
    (hX : X = α • A + β • B + γ • C)
    (hI : I = (a / s) • A + (b / s) • B + (c / s) • C)
    (hα : α = (r / ρ) * (a / s)) (hγ : γ = (r / ρ) * (c / s))
    (hβ : β = (1 - r / ρ) + (r / ρ) * (b / s)) :
    X - I = (1 - r / ρ) • (B - I) := by
  have hX' : X = (1 - r / ρ) • B + (r / ρ) • I := by
    rw [hX, hI, hα, hβ, hγ]
    module
  rw [hX']
  have hcoef : r / ρ = 1 - (1 - r / ρ) := by ring
  rw [hcoef]
  module

private lemma ray_C {A B C I X : Plane} {α β γ a b c s ρ r : ℝ}
    (hX : X = α • A + β • B + γ • C)
    (hI : I = (a / s) • A + (b / s) • B + (c / s) • C)
    (hα : α = (r / ρ) * (a / s)) (hβ : β = (r / ρ) * (b / s))
    (hγ : γ = (1 - r / ρ) + (r / ρ) * (c / s)) :
    X - I = (1 - r / ρ) • (C - I) := by
  have hX' : X = (1 - r / ρ) • C + (r / ρ) • I := by
    rw [hX, hI, hα, hβ, hγ]
    module
  rw [hX']
  have hcoef : r / ρ = 1 - (1 - r / ρ) := by ring
  rw [hcoef]
  module

private lemma ray_bound {a b c Δ s ρ r w : ℝ}
    (ha0 : 0 < a) (_hb0 : 0 < b) (_hc0 : 0 < c) (hΔ0 : 0 < Δ)
    (hs0 : 0 < s) (hs : s = a + b + c) (hρ : ρ = Δ / s)
    (hw : w = 1 - r * b / Δ - r * c / Δ) (h : r ≤ w * Δ / a) : r ≤ ρ := by
  have h1 : r * a ≤ w * Δ := (le_div_iff₀ ha0).mp h
  have h2 : w * Δ = Δ - r * b - r * c := by
    rw [hw]
    field_simp [hΔ0.ne']
  have h3' : r * a + r * b + r * c ≤ Δ := by linarith [h1, h2]
  have h3 : r * (a + b + c) ≤ Δ := by
    calc
      r * (a + b + c) = r * a + r * b + r * c := by ring
      _ ≤ Δ := h3'
  rw [hρ, le_div_iff₀ hs0]
  rwa [hs]

private lemma center_ray {A B C I X : Plane} {r a b c Δ s ρ : ℝ}
    (ha : a = dist B C) (hb : b = dist C A) (hc : c = dist A B)
    (hΔ : Δ = |cross (B - A) (C - A)|) (hs : s = a + b + c) (hρ : ρ = Δ / s)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) (hΔ0 : 0 < Δ) (hs0 : 0 < s)
    (hr : 0 < r)
    (hI_repr : I = (a / s) • A + (b / s) • B + (c / s) • C)
    (hdisk : diskInsideTriangle A B C X r)
    (htouch : touchesPair A B C X r) :
    r ≤ ρ ∧ ∃ V : Plane, (V = A ∨ V = B ∨ V = C) ∧
      X - I = (1 - r / ρ) • (V - I) := by
  obtain ⟨hX_in, hdAB, hdAC, hdBC⟩ := hdisk
  obtain ⟨α, β, γ, hα0, hβ0, hγ0, hsum, hXeq⟩ := hX_in
  have hlineX := lineDist_bary hα0.le hβ0.le hγ0.le hsum hXeq
  have hX_BC : lineDist B C X = α * Δ / a := by rw [hlineX.1, ← hΔ, ← ha]
  have hX_CA : lineDist C A X = β * Δ / b := by rw [hlineX.2.1, ← hΔ, ← hb]
  have hX_AB : lineDist A B X = γ * Δ / c := by rw [hlineX.2.2, ← hΔ, ← hc]
  have hX_AC : lineDist A C X = β * Δ / b := by rw [lineDist_comm A C X]; exact hX_CA
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρs : ρ * s = Δ := by
    rw [hρ]
    field_simp [hs0.ne']
  rcases htouch with ⟨hABt, hACt⟩ | ⟨hABt, hBCt⟩ | ⟨hACt, hBCt⟩
  · -- circle touches AB and AC: associated with vertex A
    have hγ : γ = r * c / Δ := by
      have h := hABt
      rw [hX_AB] at h
      field_simp [hΔ0.ne', hc0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hβ : β = r * b / Δ := by
      have h := hACt
      rw [hX_AC] at h
      field_simp [hΔ0.ne', hb0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hβ' : β = (r / ρ) * (b / s) := by
      rw [hβ, hρ]
      field_simp [hΔ0.ne', hb0.ne', hs0.ne']
    have hγ' : γ = (r / ρ) * (c / s) := by
      rw [hγ, hρ]
      field_simp [hΔ0.ne', hc0.ne', hs0.ne']
    have hαk : α = (1 - r / ρ) + (r / ρ) * (a / s) := by
      have hαeq : α = 1 - β - γ := by linarith [hsum]
      rw [hαeq, hβ', hγ']
      field_simp [hρ0.ne', hs0.ne']
      rw [hs]
      ring
    have hray : X - I = (1 - r / ρ) • (A - I) := ray_A hXeq hI_repr hβ' hγ' hαk
    have hw : α = 1 - r * b / Δ - r * c / Δ := by linarith [hsum, hβ, hγ]
    have hle : r ≤ ρ := by
      refine ray_bound (a := a) (b := b) (c := c) (Δ := Δ) (s := s) (ρ := ρ)
        (r := r) (w := α) ha0 hb0 hc0 hΔ0 hs0 hs hρ hw ?_
      rwa [hX_BC] at hdBC
    exact ⟨hle, A, Or.inl rfl, hray⟩
  · -- circle touches AB and BC: associated with vertex B
    have hγ : γ = r * c / Δ := by
      have h := hABt
      rw [hX_AB] at h
      field_simp [hΔ0.ne', hc0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hα : α = r * a / Δ := by
      have h := hBCt
      rw [hX_BC] at h
      field_simp [hΔ0.ne', ha0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hα' : α = (r / ρ) * (a / s) := by
      rw [hα, hρ]
      field_simp [hΔ0.ne', ha0.ne', hs0.ne']
    have hγ' : γ = (r / ρ) * (c / s) := by
      rw [hγ, hρ]
      field_simp [hΔ0.ne', hc0.ne', hs0.ne']
    have hβk : β = (1 - r / ρ) + (r / ρ) * (b / s) := by
      have hβeq : β = 1 - α - γ := by linarith [hsum]
      rw [hβeq, hα', hγ']
      field_simp [hρ0.ne', hs0.ne']
      rw [hs]
      ring
    have hray : X - I = (1 - r / ρ) • (B - I) := ray_B hXeq hI_repr hα' hγ' hβk
    have hw : β = 1 - r * a / Δ - r * c / Δ := by linarith [hsum, hα, hγ]
    have hle : r ≤ ρ := by
      refine ray_bound (a := b) (b := a) (c := c) (Δ := Δ) (s := s) (ρ := ρ)
        (r := r) (w := β) hb0 ha0 hc0 hΔ0 hs0 ?_ hρ hw ?_
      · rw [hs]; ring
      · rwa [hX_AC] at hdAC
    exact ⟨hle, B, Or.inr (Or.inl rfl), hray⟩
  · -- circle touches AC and BC: associated with vertex C
    have hβ : β = r * b / Δ := by
      have h := hACt
      rw [hX_AC] at h
      field_simp [hΔ0.ne', hb0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hα : α = r * a / Δ := by
      have h := hBCt
      rw [hX_BC] at h
      field_simp [hΔ0.ne', ha0.ne'] at h
      rw [eq_div_iff hΔ0.ne']
      linarith
    have hα' : α = (r / ρ) * (a / s) := by
      rw [hα, hρ]
      field_simp [hΔ0.ne', ha0.ne', hs0.ne']
    have hβ' : β = (r / ρ) * (b / s) := by
      rw [hβ, hρ]
      field_simp [hΔ0.ne', hb0.ne', hs0.ne']
    have hγk : γ = (1 - r / ρ) + (r / ρ) * (c / s) := by
      have hγeq : γ = 1 - α - β := by linarith [hsum]
      rw [hγeq, hα', hβ']
      field_simp [hρ0.ne', hs0.ne']
      rw [hs]
      ring
    have hray : X - I = (1 - r / ρ) • (C - I) := ray_C hXeq hI_repr hα' hβ' hγk
    have hw : γ = 1 - r * a / Δ - r * b / Δ := by linarith [hsum, hα, hβ]
    have hle : r ≤ ρ := by
      refine ray_bound (a := c) (b := a) (c := b) (Δ := Δ) (s := s) (ρ := ρ)
        (r := r) (w := γ) hc0 ha0 hb0 hΔ0 hs0 ?_ hρ hw ?_
      · rw [hs]; ring
      · rwa [hX_AB] at hdAB
    exact ⟨hle, C, Or.inr (Or.inr rfl), hray⟩

/-- The dot product of two vectors in the plane, in coordinates. -/
private def dot (x y : Plane) : ℝ := x 0 * y 0 + x 1 * y 1

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]; ring

private lemma dist_sq_eq_coord (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma dist_sq_dot (x y : Plane) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_sq_eq_coord]
  simp only [dot, PiLp.sub_apply]
  ring

private lemma dot_sub_right (x y z : Plane) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_sub_left (x y z : Plane) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_smul_left (x y : Plane) (c : ℝ) : dot (c • x) y = c * dot x y := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_sub_self (x y : Plane) :
    dot (x - y) (x - y) = dot x x - 2 * dot x y + dot y y := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_sub_smul_self (o v : Plane) (k : ℝ) :
    dot (o - k • v) (o - k • v) = dot o o - 2 * k * dot o v + k ^ 2 * dot v v := by
  simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma eq_zero_of_dot_eq_zero {v w z : Plane}
    (hw : dot v w = 0) (hz : dot v z = 0) (hc : cross w z ≠ 0) : v = 0 := by
  have hw' : v 0 * w 0 + v 1 * w 1 = 0 := by simpa [dot] using hw
  have hz' : v 0 * z 0 + v 1 * z 1 = 0 := by simpa [dot] using hz
  have hv0 : v 0 = 0 := by
    have h : v 0 * cross w z = 0 := by
      simp only [cross]
      linear_combination z 1 * hw' - w 1 * hz'
    exact (mul_eq_zero.mp h).resolve_right hc
  have hv1 : v 1 = 0 := by
    have h : v 1 * cross w z = 0 := by
      simp only [cross]
      linear_combination w 0 * hz' - z 0 * hw'
    exact (mul_eq_zero.mp h).resolve_right hc
  ext i
  fin_cases i
  · simpa using hv0
  · simpa using hv1

private lemma cross_ne_zero_of_mem_three {A B C V1 V2 V3 : Plane}
    (hV1 : V1 = A ∨ V1 = B ∨ V1 = C)
    (hV2 : V2 = A ∨ V2 = B ∨ V2 = C)
    (hV3 : V3 = A ∨ V3 = B ∨ V3 = C)
    (h12 : V1 ≠ V2) (h13 : V1 ≠ V3) (h23 : V2 ≠ V3)
    (hnc : cross (B - A) (C - A) ≠ 0) :
    cross (V1 - V2) (V1 - V3) ≠ 0 := by
  rcases hV1 with rfl | rfl | rfl <;>
    rcases hV2 with rfl | rfl | rfl <;>
      rcases hV3 with rfl | rfl | rfl <;>
        first
        | exact absurd rfl h12
        | exact absurd rfl h13
        | exact absurd rfl h23
        | (intro hzero
           apply hnc
           simp only [cross, PiLp.sub_apply] at hzero ⊢
           linarith)

private lemma key_collinear {I U O V1 V2 V3 W1 W2 W3 : Plane} {r k : ℝ}
    (hcross : cross (V1 - V2) (V1 - V3) ≠ 0)
    (hUV12 : dist U V1 = dist U V2) (hUV13 : dist U V1 = dist U V3)
    (hW1 : W1 - I = k • (V1 - I)) (hW2 : W2 - I = k • (V2 - I))
    (hW3 : W3 - I = k • (V3 - I))
    (hO1 : dist O W1 = r) (hO2 : dist O W2 = r) (hO3 : dist O W3 = r)
    (hk : k ≠ 0) :
    collinear I U O := by
  let u : Plane := U - I
  let o : Plane := O - I
  let v1 : Plane := V1 - I
  let v2 : Plane := V2 - I
  let v3 : Plane := V3 - I
  have hU1 : dot (u - v1) (u - v1) = dot (u - v2) (u - v2) := by
    have h := congrArg (fun t : ℝ => t ^ 2) hUV12
    have e1 : U - V1 = u - v1 := by dsimp [u, v1]; module
    have e2 : U - V2 = u - v2 := by dsimp [u, v2]; module
    rw [dist_sq_dot, dist_sq_dot, e1, e2] at h
    exact h
  have hU2 : dot (u - v1) (u - v1) = dot (u - v3) (u - v3) := by
    have h := congrArg (fun t : ℝ => t ^ 2) hUV13
    have e1 : U - V1 = u - v1 := by dsimp [u, v1]; module
    have e3 : U - V3 = u - v3 := by dsimp [u, v3]; module
    rw [dist_sq_dot, dist_sq_dot, e1, e3] at h
    exact h
  have hC12 : dot v1 v1 - 2 * dot u v1 = dot v2 v2 - 2 * dot u v2 := by
    have h := hU1
    have e1 : dot (u - v1) (u - v1) = dot u u - 2 * dot u v1 + dot v1 v1 := dot_sub_self u v1
    have e2 : dot (u - v2) (u - v2) = dot u u - 2 * dot u v2 + dot v2 v2 := dot_sub_self u v2
    rw [e1, e2] at h
    linarith
  have hC13 : dot v1 v1 - 2 * dot u v1 = dot v3 v3 - 2 * dot u v3 := by
    have h := hU2
    have e1 : dot (u - v1) (u - v1) = dot u u - 2 * dot u v1 + dot v1 v1 := dot_sub_self u v1
    have e3 : dot (u - v3) (u - v3) = dot u u - 2 * dot u v3 + dot v3 v3 := dot_sub_self u v3
    rw [e1, e3] at h
    linarith
  let C : ℝ := dot v1 v1 - 2 * dot u v1
  have hv1 : dot v1 v1 = 2 * dot u v1 + C := by dsimp [C]; ring
  have hv2 : dot v2 v2 = 2 * dot u v2 + C := by dsimp [C]; linarith
  have hv3 : dot v3 v3 = 2 * dot u v3 + C := by dsimp [C]; linarith
  have hE1 : dot o o - 2 * k * dot o v1 + k ^ 2 * dot v1 v1 = r ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hO1
    have e1 : O - W1 = o - k • v1 := by
      rw [show O - W1 = (O - I) - (W1 - I) by module, hW1]
    rw [dist_sq_dot, e1, dot_sub_smul_self] at h
    exact h
  have hE2 : dot o o - 2 * k * dot o v2 + k ^ 2 * dot v2 v2 = r ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hO2
    have e2 : O - W2 = o - k • v2 := by
      rw [show O - W2 = (O - I) - (W2 - I) by module, hW2]
    rw [dist_sq_dot, e2, dot_sub_smul_self] at h
    exact h
  have hE3 : dot o o - 2 * k * dot o v3 + k ^ 2 * dot v3 v3 = r ^ 2 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hO3
    have e3 : O - W3 = o - k • v3 := by
      rw [show O - W3 = (O - I) - (W3 - I) by module, hW3]
    rw [dist_sq_dot, e3, dot_sub_smul_self] at h
    exact h
  have hdiff12 : 2 * k * (k * dot u (v1 - v2) - dot o (v1 - v2)) = 0 := by
    rw [dot_sub_right u v1 v2, dot_sub_right o v1 v2]
    have h1 := hE1
    have h2 := hE2
    rw [hv1] at h1
    rw [hv2] at h2
    linear_combination h1 - h2
  have hdiff13 : 2 * k * (k * dot u (v1 - v3) - dot o (v1 - v3)) = 0 := by
    rw [dot_sub_right u v1 v3, dot_sub_right o v1 v3]
    have h1 := hE1
    have h3 := hE3
    rw [hv1] at h1
    rw [hv3] at h3
    linear_combination h1 - h3
  have hdot12 : dot (k • u - o) (v1 - v2) = 0 := by
    have h2k : (2 * k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hk
    have hinner : k * dot u (v1 - v2) - dot o (v1 - v2) = 0 := by
      rcases mul_eq_zero.mp hdiff12 with h0 | h0
      · exact absurd h0 h2k
      · exact h0
    rw [dot_sub_left, dot_smul_left]
    exact hinner
  have hdot13 : dot (k • u - o) (v1 - v3) = 0 := by
    have h2k : (2 * k : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hk
    have hinner : k * dot u (v1 - v3) - dot o (v1 - v3) = 0 := by
      rcases mul_eq_zero.mp hdiff13 with h0 | h0
      · exact absurd h0 h2k
      · exact h0
    rw [dot_sub_left, dot_smul_left]
    exact hinner
  have hcrossv : cross (v1 - v2) (v1 - v3) ≠ 0 := by
    have e1 : v1 - v2 = V1 - V2 := by dsimp [v1, v2]; module
    have e2 : v1 - v3 = V1 - V3 := by dsimp [v1, v3]; module
    rwa [e1, e2]
  have hvzero : k • u - o = 0 := eq_zero_of_dot_eq_zero hdot12 hdot13 hcrossv
  have hkuo : o = k • u := by
    have := hvzero
    rw [sub_eq_zero] at this
    exact this.symm
  have hcoll : cross u o = 0 := by
    rw [hkuo]
    have hsmul : cross u (k • u) = k * cross u u := by
      simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsmul, cross_self u, mul_zero]
  dsimp [collinear, u, o]
  exact hcoll

public theorem imo_1981_p5 : statement := by
  intro A B C I U O X Y Z r hr hnc hI hU hXY
    hdiskX hdiskY hdiskZ htouchX htouchY htouchZ hOX hOY hOZ
  obtain ⟨hXYne, hYZne, hZXne⟩ := hXY
  obtain ⟨_, hI_in, hI_pos, hI_eq1, hI_eq2⟩ := hI
  obtain ⟨_, hUA_B, hUB_C⟩ := hU
  obtain ⟨αI, βI, γI, hαI, hβI, hγI, hsumI, hI_eq⟩ := hI_in
  have hAB : A ≠ B := by
    intro h
    apply hnc
    rw [← h]
    simp [cross]
  have hBC : B ≠ C := by
    intro h
    apply hnc
    rw [h, cross_self]
  have hCA : C ≠ A := by
    intro h
    apply hnc
    rw [h]
    simp [cross]
  set a : ℝ := dist B C with ha_def
  set b : ℝ := dist C A with hb_def
  set c : ℝ := dist A B with hc_def
  set Δ : ℝ := |cross (B - A) (C - A)| with hΔ_def
  set s : ℝ := a + b + c with hs_def
  set ρ : ℝ := Δ / s with hρ_def
  have ha : 0 < a := by rw [ha_def]; exact dist_pos.mpr hBC
  have hb : 0 < b := by rw [hb_def]; exact dist_pos.mpr hCA
  have hc : 0 < c := by rw [hc_def]; exact dist_pos.mpr hAB
  have hΔ : 0 < Δ := by rw [hΔ_def]; exact abs_pos.mpr hnc
  have hs : 0 < s := by rw [hs_def]; positivity
  have hρ : 0 < ρ := by rw [hρ_def]; positivity
  -- Barycentric coordinates of the incenter.
  have hlineI := lineDist_bary hαI.le hβI.le hγI.le hsumI hI_eq
  have hI_BC : lineDist B C I = αI * Δ / a := by rw [hlineI.1, ← hΔ_def, ← ha_def]
  have hI_CA : lineDist C A I = βI * Δ / b := by rw [hlineI.2.1, ← hΔ_def, ← hb_def]
  have hI_AB : lineDist A B I = γI * Δ / c := by rw [hlineI.2.2, ← hΔ_def, ← hc_def]
  have hI_AC : lineDist A C I = βI * Δ / b := by
    rw [lineDist_comm A C I]
    exact hI_CA
  have hACI : lineDist A B I = βI * Δ / b := by rw [hI_eq1, hI_AC]
  have hBCI : lineDist A B I = αI * Δ / a := by rw [hI_eq1, hI_eq2, hI_BC]
  have hαI_rho : αI = lineDist A B I * a / Δ := by
    rw [eq_div_iff hΔ.ne']
    have h := hBCI
    field_simp [ha.ne'] at h
    linarith
  have hβI_rho : βI = lineDist A B I * b / Δ := by
    rw [eq_div_iff hΔ.ne']
    have h := hACI
    field_simp [hb.ne'] at h
    linarith
  have hγI_rho : γI = lineDist A B I * c / Δ := by
    rw [eq_div_iff hΔ.ne']
    have h := hI_AB
    field_simp [hc.ne'] at h
    linarith
  have hsumρ : lineDist A B I * a / Δ + lineDist A B I * b / Δ +
      lineDist A B I * c / Δ = 1 := by
    rw [← hαI_rho, ← hβI_rho, ← hγI_rho]
    exact hsumI
  have h1 : lineDist A B I * a / Δ + lineDist A B I * b / Δ +
      lineDist A B I * c / Δ = lineDist A B I * s / Δ := by
    rw [hs_def]
    field_simp [hΔ.ne']
  rw [h1] at hsumρ
  field_simp [hΔ.ne'] at hsumρ
  have hLAB_eq : lineDist A B I = Δ / s := by
    rw [eq_div_iff hs.ne']
    exact hsumρ
  have hαI_eq : αI = a / s := by
    rw [hαI_rho, hLAB_eq]
    field_simp [hΔ.ne', hs.ne']
  have hβI_eq : βI = b / s := by
    rw [hβI_rho, hLAB_eq]
    field_simp [hΔ.ne', hs.ne']
  have hγI_eq : γI = c / s := by
    rw [hγI_rho, hLAB_eq]
    field_simp [hΔ.ne', hs.ne']
  have hI_repr : I = (a / s) • A + (b / s) • B + (c / s) • C := by
    rw [hI_eq, hαI_eq, hβI_eq, hγI_eq]
  -- Each circle centre lies on a ray from the incenter through a vertex.
  obtain ⟨hleX, VX, hVX, hrayX⟩ :=
    center_ray (A := A) (B := B) (C := C) (I := I) (X := X) (r := r)
      ha_def hb_def hc_def hΔ_def hs_def hρ_def ha hb hc hΔ hs hr hI_repr hdiskX htouchX
  obtain ⟨hleY, VY, hVY, hrayY⟩ :=
    center_ray (A := A) (B := B) (C := C) (I := I) (X := Y) (r := r)
      ha_def hb_def hc_def hΔ_def hs_def hρ_def ha hb hc hΔ hs hr hI_repr hdiskY htouchY
  obtain ⟨hleZ, VZ, hVZ, hrayZ⟩ :=
    center_ray (A := A) (B := B) (C := C) (I := I) (X := Z) (r := r)
      ha_def hb_def hc_def hΔ_def hs_def hρ_def ha hb hc hΔ hs hr hI_repr hdiskZ htouchZ
  -- Distinct centres force distinct vertices.
  have hVXY : VX ≠ VY := by
    intro h
    apply hXYne
    have hsub : X - I = Y - I := by
      have hx := hrayX
      rw [h] at hx
      exact hx.trans hrayY.symm
    have hXYeq : X = Y := by
      have := congrArg (fun z : Plane => z + I) hsub
      simpa [sub_add_cancel] using this
    exact hXYeq
  have hVYZ : VY ≠ VZ := by
    intro h
    apply hYZne
    have hsub : Y - I = Z - I := by
      have hy := hrayY
      rw [h] at hy
      exact hy.trans hrayZ.symm
    have hYZeq : Y = Z := by
      have := congrArg (fun z : Plane => z + I) hsub
      simpa [sub_add_cancel] using this
    exact hYZeq
  have hVZX : VZ ≠ VX := by
    intro h
    apply hZXne
    have hsub : Z - I = X - I := by
      have hz := hrayZ
      rw [h] at hz
      exact hz.trans hrayX.symm
    have hZXeq : Z = X := by
      have := congrArg (fun z : Plane => z + I) hsub
      simpa [sub_add_cancel] using this
    exact hZXeq
  -- The three vertices are pairwise distinct and non-collinear.
  have hcross : cross (VX - VY) (VX - VZ) ≠ 0 :=
    cross_ne_zero_of_mem_three hVX hVY hVZ hVXY (Ne.symm hVZX) hVYZ hnc
  -- Circumcenter distances to the three vertices.
  have hUVX : dist U VX = dist U A := by
    rcases hVX with rfl | rfl | rfl
    · rfl
    · exact hUA_B.symm
    · exact (hUA_B.trans hUB_C).symm
  have hUVY : dist U VY = dist U A := by
    rcases hVY with rfl | rfl | rfl
    · rfl
    · exact hUA_B.symm
    · exact (hUA_B.trans hUB_C).symm
  have hUVZ : dist U VZ = dist U A := by
    rcases hVZ with rfl | rfl | rfl
    · rfl
    · exact hUA_B.symm
    · exact (hUA_B.trans hUB_C).symm
  have hUV12 : dist U VX = dist U VY := hUVX.trans hUVY.symm
  have hUV13 : dist U VX = dist U VZ := hUVX.trans hUVZ.symm
  -- `r < ρ`, so `k = 1 - r/ρ` is nonzero.
  have hrne : r ≠ ρ := by
    intro h
    apply hXYne
    have hk0 : 1 - r / ρ = 0 := by
      rw [h]
      field_simp [hρ.ne']
      ring
    have hX : X = I := by
      have hx := hrayX
      rw [hk0, zero_smul] at hx
      exact sub_eq_zero.mp hx
    have hY : Y = I := by
      have hy := hrayY
      rw [hk0, zero_smul] at hy
      exact sub_eq_zero.mp hy
    exact hX.trans hY.symm
  have hrlt : r < ρ := lt_of_le_of_ne hleX hrne
  have hkpos : 0 < 1 - r / ρ := by
    rw [sub_pos, div_lt_one hρ]
    exact hrlt
  exact key_collinear hcross hUV12 hUV13 hrayX hrayY hrayZ hOX hOY hOZ (ne_of_gt hkpos)

end Imo1981P5
