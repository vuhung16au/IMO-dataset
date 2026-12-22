/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2019/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2019P6` -> `Imo2019P6`; `public theorem main`
-> `public theorem imo_2019_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Imo2019P6

/-- Points of the Euclidean plane in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Non-collinearity of three points, expressed with the planar cross product
of two side vectors. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 ≠ 0

/-- `Y` lies strictly between `X` and `Z`. -/
@[expose] public def strictlyBetween (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Y = (1 - t) • X + t • Z

/-- `Z` lies on the line through `X` and `Y`. -/
@[expose] public def onLine (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, Z = (1 - t) • X + t • Y

/-- Strict membership in the triangle with vertices `A`, `B`, `C`, expressed
as positive barycentric coordinates summing to `1`. -/
@[expose] public def strictlyInside (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- The angle at `X` in the triangle `XYZ` is acute, expressed by a positive
dot product of the two side vectors at `X`. -/
@[expose] public def acuteAt (X Y Z : Plane) : Prop :=
  0 < inner ℝ (Y - X) (Z - X)

/-- All three angles of `ABC` are acute. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  acuteAt A B C ∧ acuteAt B C A ∧ acuteAt C A B

/-- The incircle data: `I` is strictly inside the nondegenerate triangle `ABC`;
`D`, `E`, `F` are the points where the perpendiculars from `I` meet the sides
`BC`, `CA`, `AB` in their interiors; and the three distances from `I` are
equal and positive. This says exactly that the circle centred at `I` is the
incircle of `ABC`, tangent to the three sides at `D`, `E`, `F`. -/
@[expose] public def incircleData (A B C I D E F : Plane) : Prop :=
  noncollinear A B C ∧
  strictlyInside I A B C ∧
  strictlyBetween B D C ∧
  strictlyBetween C E A ∧
  strictlyBetween A F B ∧
  inner ℝ (D - I) (C - B) = 0 ∧
  inner ℝ (E - I) (A - C) = 0 ∧
  inner ℝ (F - I) (B - A) = 0 ∧
  0 < dist I D ∧
  dist I D = dist I E ∧
  dist I E = dist I F

/-- Four points are concyclic when some circle of positive radius passes
through all four. -/
@[expose] public def concyclic (A B C D : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r ∧ dist O D = r

/-- Complete statement of IMO 2019 Problem 6.

The plane is `ℝ²`. `acuteTriangle A B C` and `dist A B ≠ dist A C` encode the
hypotheses that `ABC` is acute and `AB ≠ AC`. `incircleData` says that `I` is
the incentre and `D,E,F` are the tangency points on `BC,CA,AB`; the incircle is
the circle of radius `dist I D` around `I`. Then:
* `dist I R = dist I D`, `R ≠ D`, and `(R - D) ⟂ (F - E)` say that the line
  through `D` perpendicular to `EF` meets the incircle again at `R`.
* `dist I P = dist I D`, `P ≠ R`, and `A,R,P` collinear say that line `AR`
  meets the incircle again at `P`.
* `Q ≠ P` together with `concyclic P C E Q` and `concyclic P B F Q` says that
  `Q` is the second intersection of the circumcircles of `PCE` and `PBF`.

The conclusion asserts the existence of a point `X` lying on line `DI`, on
line `PQ`, and on the line through `A` perpendicular to `AI`; i.e. lines `DI`
and `PQ` meet on the latter line. -/
@[expose] public def statement : Prop :=
  ∀ A B C I D E F R P Q : Plane,
    acuteTriangle A B C →
    dist A B ≠ dist A C →
    incircleData A B C I D E F →
    (dist I R = dist I D ∧
      R ≠ D ∧
      inner ℝ (R - D) (F - E) = 0) →
    (dist I P = dist I D ∧
      P ≠ R ∧
      onLine A R P) →
    (Q ≠ P ∧
      concyclic P C E Q ∧
      concyclic P B F Q) →
    ∃ X : Plane,
      onLine D I X ∧
      onLine P Q X ∧
      inner ℝ (X - A) (I - A) = 0

private def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private def dot (u v : Plane) : ℝ := u 0 * v 0 + u 1 * v 1

private lemma dot_eq_inner (u v : Plane) : dot u v = inner ℝ u v := by
  simp only [dot, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [← real_inner_self_eq_norm_sq u, ← dot_eq_inner]

private lemma dist_sq_eq_dot (u v : Plane) : dist u v ^ 2 = dot (u - v) (u - v) := by
  rw [dist_eq_norm, norm_sq_eq_dot]

private lemma sq_dot_add_sq_cross (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  simp only [dot, cross]
  ring

private lemma dot_self_pos_of_ne_zero {u : Plane} (hu : u ≠ 0) : 0 < dot u u := by
  rw [← norm_sq_eq_dot]
  positivity

private lemma cross_smul_left (c : ℝ) (u v : Plane) :
    cross (c • u) v = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) :
    cross u (c • v) = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_swap (u v : Plane) : cross u v = -cross v u := by
  simp only [cross]
  ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]
  ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) :
    dot (c • u) v = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) :
    dot u (c • v) = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp only [dot]
  ring

private lemma onLine_iff_cross {X Y Z : Plane} (hXY : X ≠ Y) :
    onLine X Y Z ↔ cross (Y - X) (Z - X) = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    have : (1 - t) • X + t • Y - X = t • (Y - X) := by module
    rw [this, cross_smul_right, cross_self, mul_zero]
  · intro hc
    have hne : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
    have h01 : (Y - X) 0 ≠ 0 ∨ (Y - X) 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases h01 with h0 | h1
    · refine ⟨(Z - X) 0 / (Y - X) 0, ?_⟩
      ext i
      fin_cases i
      · change Z 0 = (1 - (Z 0 - X 0) / (Y 0 - X 0)) * X 0 + ((Z 0 - X 0) / (Y 0 - X 0)) * Y 0
        have h0' : Y 0 - X 0 ≠ 0 := h0
        field_simp [h0']
        ring
      · change Z 1 = (1 - (Z 0 - X 0) / (Y 0 - X 0)) * X 1 + ((Z 0 - X 0) / (Y 0 - X 0)) * Y 1
        have h0' : Y 0 - X 0 ≠ 0 := h0
        have hc' : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := hc
        field_simp [h0']
        linarith
    · refine ⟨(Z - X) 1 / (Y - X) 1, ?_⟩
      ext i
      fin_cases i
      · change Z 0 = (1 - (Z 1 - X 1) / (Y 1 - X 1)) * X 0 + ((Z 1 - X 1) / (Y 1 - X 1)) * Y 0
        have h1' : Y 1 - X 1 ≠ 0 := h1
        have hc' : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := hc
        field_simp [h1']
        linarith
      · change Z 1 = (1 - (Z 1 - X 1) / (Y 1 - X 1)) * X 1 + ((Z 1 - X 1) / (Y 1 - X 1)) * Y 1
        have h1' : Y 1 - X 1 ≠ 0 := h1
        field_simp [h1']
        ring

private def sameDirAngle (u₁ v₁ u₂ v₂ : Plane) : Prop :=
  cross u₁ v₁ * dot u₂ v₂ = dot u₁ v₁ * cross u₂ v₂

private lemma sameDirAngle_symm {u₁ v₁ u₂ v₂ : Plane}
    (h : sameDirAngle u₁ v₁ u₂ v₂) : sameDirAngle u₂ v₂ u₁ v₁ := by
  unfold sameDirAngle at *
  linarith

private lemma sameDirAngle_trans {u₁ v₁ u₂ v₂ u₃ v₃ : Plane}
    (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h₁₂ : sameDirAngle u₁ v₁ u₂ v₂) (h₂₃ : sameDirAngle u₂ v₂ u₃ v₃) :
    sameDirAngle u₁ v₁ u₃ v₃ := by
  unfold sameDirAngle at *
  have hpos : 0 < dot u₂ v₂ ^ 2 + cross u₂ v₂ ^ 2 := by
    rw [sq_dot_add_sq_cross]
    exact mul_pos (dot_self_pos_of_ne_zero hu₂) (dot_self_pos_of_ne_zero hv₂)
  by_cases hc : cross u₂ v₂ = 0
  · rw [hc] at hpos
    have hd : dot u₂ v₂ ≠ 0 := by
      intro h0
      rw [h0] at hpos
      norm_num at hpos
    apply mul_left_cancel₀ hd
    calc
      dot u₂ v₂ * (cross u₁ v₁ * dot u₃ v₃)
          = (cross u₁ v₁ * dot u₂ v₂) * dot u₃ v₃ := by ring
      _ = (dot u₁ v₁ * cross u₂ v₂) * dot u₃ v₃ := by rw [h₁₂]
      _ = dot u₁ v₁ * (cross u₂ v₂ * dot u₃ v₃) := by ring
      _ = dot u₁ v₁ * (dot u₂ v₂ * cross u₃ v₃) := by rw [h₂₃]
      _ = dot u₂ v₂ * (dot u₁ v₁ * cross u₃ v₃) := by ring
  · apply mul_left_cancel₀ hc
    calc
      cross u₂ v₂ * (cross u₁ v₁ * dot u₃ v₃)
          = cross u₁ v₁ * (cross u₂ v₂ * dot u₃ v₃) := by ring
      _ = cross u₁ v₁ * (dot u₂ v₂ * cross u₃ v₃) := by rw [h₂₃]
      _ = (cross u₁ v₁ * dot u₂ v₂) * cross u₃ v₃ := by ring
      _ = (dot u₁ v₁ * cross u₂ v₂) * cross u₃ v₃ := by rw [h₁₂]
      _ = cross u₂ v₂ * (dot u₁ v₁ * cross u₃ v₃) := by ring

private lemma sameDirAngle_add {u₁ v₁ w₁ u₂ v₂ w₂ : Plane}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h1 : sameDirAngle u₁ v₁ u₂ v₂) (h2 : sameDirAngle v₁ w₁ v₂ w₂) :
    sameDirAngle u₁ w₁ u₂ w₂ := by
  have h1d : dot v₁ v₁ * dot u₁ w₁ = dot u₁ v₁ * dot v₁ w₁ - cross u₁ v₁ * cross v₁ w₁ := by
    simp only [dot, cross]; ring
  have h1c : dot v₁ v₁ * cross u₁ w₁ = dot u₁ v₁ * cross v₁ w₁ + cross u₁ v₁ * dot v₁ w₁ := by
    simp only [dot, cross]; ring
  have h2d : dot v₂ v₂ * dot u₂ w₂ = dot u₂ v₂ * dot v₂ w₂ - cross u₂ v₂ * cross v₂ w₂ := by
    simp only [dot, cross]; ring
  have h2c : dot v₂ v₂ * cross u₂ w₂ = dot u₂ v₂ * cross v₂ w₂ + cross u₂ v₂ * dot v₂ w₂ := by
    simp only [dot, cross]; ring
  have hd1 : dot v₁ v₁ ≠ 0 := (dot_self_pos_of_ne_zero hv₁).ne'
  have hd2 : dot v₂ v₂ ≠ 0 := (dot_self_pos_of_ne_zero hv₂).ne'
  apply mul_left_cancel₀ hd1
  apply mul_left_cancel₀ hd2
  unfold sameDirAngle at h1 h2
  calc
    dot v₂ v₂ * (dot v₁ v₁ * (cross u₁ w₁ * dot u₂ w₂))
        = (dot v₁ v₁ * cross u₁ w₁) * (dot v₂ v₂ * dot u₂ w₂) := by ring
    _ = (dot u₁ v₁ * cross v₁ w₁ + cross u₁ v₁ * dot v₁ w₁) *
          (dot u₂ v₂ * dot v₂ w₂ - cross u₂ v₂ * cross v₂ w₂) := by rw [h1c, h2d]
    _ = (dot u₁ v₁ * dot v₁ w₁ - cross u₁ v₁ * cross v₁ w₁) *
          (dot u₂ v₂ * cross v₂ w₂ + cross u₂ v₂ * dot v₂ w₂) := by
          -- use h1 and h2
          have := h1
          have := h2
          linear_combination
            (dot v₁ w₁ * dot v₂ w₂ + cross v₁ w₁ * cross v₂ w₂) * h1 +
            (dot u₁ v₁ * dot u₂ v₂ + cross u₁ v₁ * cross u₂ v₂) * h2
    _ = (dot v₁ v₁ * dot u₁ w₁) * (dot v₂ v₂ * cross u₂ w₂) := by rw [h1d, h2c]
    _ = dot v₂ v₂ * (dot v₁ v₁ * (dot u₁ w₁ * cross u₂ w₂)) := by ring

private lemma sameDirAngle_smul_left {c : ℝ} (hc : c ≠ 0) {u₁ v₁ u₂ v₂ : Plane} :
    sameDirAngle (c • u₁) v₁ u₂ v₂ ↔ sameDirAngle u₁ v₁ u₂ v₂ := by
  unfold sameDirAngle
  rw [cross_smul_left, dot_smul_left]
  constructor
  · intro h; apply mul_left_cancel₀ hc; linarith
  · intro h
    calc
      c * cross u₁ v₁ * dot u₂ v₂ = c * (cross u₁ v₁ * dot u₂ v₂) := by ring
      _ = c * (dot u₁ v₁ * cross u₂ v₂) := by rw [h]
      _ = c * dot u₁ v₁ * cross u₂ v₂ := by ring

private lemma sameDirAngle_smul_right {c : ℝ} (hc : c ≠ 0) {u₁ v₁ u₂ v₂ : Plane} :
    sameDirAngle u₁ (c • v₁) u₂ v₂ ↔ sameDirAngle u₁ v₁ u₂ v₂ := by
  unfold sameDirAngle
  rw [cross_smul_right, dot_smul_right]
  constructor
  · intro h; apply mul_left_cancel₀ hc; linarith
  · intro h
    calc
      c * cross u₁ v₁ * dot u₂ v₂ = c * (cross u₁ v₁ * dot u₂ v₂) := by ring
      _ = c * (dot u₁ v₁ * cross u₂ v₂) := by rw [h]
      _ = c * dot u₁ v₁ * cross u₂ v₂ := by ring

private lemma sameDirAngle_of_perp {u₁ v₁ u₂ v₂ : Plane}
    (h1 : dot u₁ u₂ = 0) (h2 : dot v₁ v₂ = 0) :
    sameDirAngle u₁ v₁ u₂ v₂ := by
  unfold sameDirAngle
  have hid :
      cross u₁ v₁ * dot u₂ v₂ - dot u₁ v₁ * cross u₂ v₂ =
        dot u₁ u₂ * cross v₂ v₁ + cross u₁ u₂ * dot v₁ v₂ := by
    simp only [dot, cross]; ring
  rw [h1, h2, zero_mul, mul_zero, add_zero] at hid
  linarith

private lemma cross_of_cross_eq_zero {u v w : Plane} (hw : w ≠ 0)
    (h1 : cross u w = 0) (h2 : cross v w = 0) : cross u v = 0 := by
  have hid : cross u v * dot w w = cross u w * dot v w - dot u w * cross v w := by
    simp only [dot, cross]; ring
  rw [h1, h2, zero_mul, mul_zero, sub_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hw).ne'

private lemma dot_of_perp_and_cross {u v w : Plane} (hw : w ≠ 0)
    (h1 : dot u w = 0) (h2 : cross v w = 0) : dot u v = 0 := by
  have hid : dot u v * dot w w = dot u w * dot v w + cross u w * cross v w := by
    simp only [dot, cross]; ring
  rw [h1, h2, zero_mul, mul_zero, add_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hw).ne'

private lemma cross_of_perp_and_cross_aux {u v w : Plane} (hw : w ≠ 0)
    (h1 : dot u w = 0) (h2 : dot v w = 0) : cross u v = 0 := by
  have hid : cross u v * dot w w = cross u w * dot v w - dot u w * cross v w := by
    simp only [dot, cross]; ring
  rw [h1, h2, zero_mul, mul_zero, sub_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hw).ne'

private lemma cross_of_sameDirAngle {u v w : Plane} (hu : u ≠ 0)
    (h : sameDirAngle u v u w) : cross v w = 0 := by
  unfold sameDirAngle at h
  have hid : cross v w * dot u u = dot u v * cross u w - cross u v * dot u w := by
    simp only [dot, cross]; ring
  rw [h, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hu).ne'

private noncomputable def mkPlane (x y : ℝ) : Plane := !₂[x, y]

private lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := by simp [mkPlane]

private lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := by simp [mkPlane]

private noncomputable def circumcenter (X Y Z : Plane) : Plane :=
  let u := Y - X
  let v := Z - X
  let d := 2 * cross u v
  let uu := dot u u
  let vv := dot v v
  X + mkPlane ((uu * v 1 - vv * u 1) / d) ((vv * u 0 - uu * v 0) / d)

private lemma circumcenter_zero (X Y Z : Plane) :
    circumcenter X Y Z 0 =
      X 0 + (dot (Y - X) (Y - X) * (Z - X) 1 - dot (Z - X) (Z - X) * (Y - X) 1) /
        (2 * cross (Y - X) (Z - X)) := by
  simp [circumcenter, mkPlane_zero]

private lemma circumcenter_one (X Y Z : Plane) :
    circumcenter X Y Z 1 =
      X 1 + (dot (Z - X) (Z - X) * (Y - X) 0 - dot (Y - X) (Y - X) * (Z - X) 0) /
        (2 * cross (Y - X) (Z - X)) := by
  simp [circumcenter, mkPlane_one]

private lemma circumcenter_spec {X Y Z : Plane} (hnc : cross (Y - X) (Z - X) ≠ 0) :
    0 < dist (circumcenter X Y Z) X ∧
      dist (circumcenter X Y Z) Y = dist (circumcenter X Y Z) X ∧
      dist (circumcenter X Y Z) Z = dist (circumcenter X Y Z) X := by
  set O := circumcenter X Y Z
  have hnc' : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) ≠ 0 := by
    simpa only [cross, PiLp.sub_apply] using hnc
  have hXY_sq : dist O Y ^ 2 = dist O X ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    dsimp only [O]
    simp only [dot, PiLp.sub_apply]
    rw [circumcenter_zero, circumcenter_one]
    simp only [dot, cross, PiLp.sub_apply]
    field_simp [hnc']
    ring
  have hXZ_sq : dist O Z ^ 2 = dist O X ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    dsimp only [O]
    simp only [dot, PiLp.sub_apply]
    rw [circumcenter_zero, circumcenter_one]
    simp only [dot, cross, PiLp.sub_apply]
    field_simp [hnc']
    ring
  have hXY : dist O Y = dist O X :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hXY_sq
  have hXZ : dist O Z = dist O X :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hXZ_sq
  have hpos : 0 < dist O X := by
    by_contra hle
    have h0 : dist O X = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have hOX : O = X := dist_eq_zero.mp h0
    have hOY : O = Y := dist_eq_zero.mp (hXY.trans h0)
    have hYX : Y - X = 0 := by rw [← hOX, ← hOY, sub_self]
    apply hnc
    rw [hYX]
    simp [cross]
  exact ⟨hpos, hXY, hXZ⟩

private lemma dist_circumcenter_eq_iff {X Y Z : Plane}
    (hnc : cross (Y - X) (Z - X) ≠ 0) (W : Plane) :
    dist (circumcenter X Y Z) W = dist (circumcenter X Y Z) X ↔
      sameDirAngle (W - X) (W - Y) (Z - X) (Z - Y) := by
  set O := circumcenter X Y Z
  have hnc' : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) ≠ 0 := by
    simpa only [cross, PiLp.sub_apply] using hnc
  have h_id :
      cross (W - X) (W - Y) * dot (Z - X) (Z - Y) -
          dot (W - X) (W - Y) * cross (Z - X) (Z - Y) =
        -cross (Y - X) (Z - X) * (dist O W ^ 2 - dist O X ^ 2) := by
    have h1 : 2 * dot (Y - X) (O - X) = dot (Y - X) (Y - X) := by
      simp only [O, dot, cross, PiLp.sub_apply, circumcenter_zero, circumcenter_one]
      have hsub0 : X 0 + (dot (Y - X) (Y - X) * (Z - X) 1 - dot (Z - X) (Z - X) * (Y - X) 1) /
          (2 * cross (Y - X) (Z - X)) - X 0 =
          (dot (Y - X) (Y - X) * (Z - X) 1 - dot (Z - X) (Z - X) * (Y - X) 1) /
            (2 * cross (Y - X) (Z - X)) := by ring
      have hsub1 : X 1 + (dot (Z - X) (Z - X) * (Y - X) 0 - dot (Y - X) (Y - X) * (Z - X) 0) /
          (2 * cross (Y - X) (Z - X)) - X 1 =
          (dot (Z - X) (Z - X) * (Y - X) 0 - dot (Y - X) (Y - X) * (Z - X) 0) /
            (2 * cross (Y - X) (Z - X)) := by ring
      simp only [dot, cross, PiLp.sub_apply] at hsub0 hsub1
      rw [hsub0, hsub1, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_div_assoc',
        div_eq_iff (mul_ne_zero (by norm_num) hnc')]
      ring
    have h2 : 2 * dot (Z - X) (O - X) = dot (Z - X) (Z - X) := by
      simp only [O, dot, cross, PiLp.sub_apply, circumcenter_zero, circumcenter_one]
      have hsub0 : X 0 + (dot (Y - X) (Y - X) * (Z - X) 1 - dot (Z - X) (Z - X) * (Y - X) 1) /
          (2 * cross (Y - X) (Z - X)) - X 0 =
          (dot (Y - X) (Y - X) * (Z - X) 1 - dot (Z - X) (Z - X) * (Y - X) 1) /
            (2 * cross (Y - X) (Z - X)) := by ring
      have hsub1 : X 1 + (dot (Z - X) (Z - X) * (Y - X) 0 - dot (Y - X) (Y - X) * (Z - X) 0) /
          (2 * cross (Y - X) (Z - X)) - X 1 =
          (dot (Z - X) (Z - X) * (Y - X) 0 - dot (Y - X) (Y - X) * (Z - X) 0) /
            (2 * cross (Y - X) (Z - X)) := by ring
      simp only [dot, cross, PiLp.sub_apply] at hsub0 hsub1
      rw [hsub0, hsub1, ← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_div_assoc',
        div_eq_iff (mul_ne_zero (by norm_num) hnc')]
      ring
    have hcramer :
        2 * cross (Y - X) (Z - X) * dot (W - X) (O - X) =
          cross (W - X) (Z - X) * (2 * dot (Y - X) (O - X)) +
            cross (Y - X) (W - X) * (2 * dot (Z - X) (O - X)) := by
      simp only [dot, cross, PiLp.sub_apply]
      ring
    rw [h1, h2] at hcramer
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    have hexpand :
        dot (O - W) (O - W) - dot (O - X) (O - X) =
          dot (W - X) (W - X) - 2 * dot (W - X) (O - X) := by
      simp only [dot, PiLp.sub_apply]
      ring
    have hpoly :
        cross (W - X) (W - Y) * dot (Z - X) (Z - Y) -
            dot (W - X) (W - Y) * cross (Z - X) (Z - Y) =
          -cross (Y - X) (Z - X) * dot (W - X) (W - X) +
            cross (W - X) (Z - X) * dot (Y - X) (Y - X) +
            cross (Y - X) (W - X) * dot (Z - X) (Z - X) := by
      simp only [dot, cross, PiLp.sub_apply]
      ring
    rw [hexpand, hpoly]
    calc
      -cross (Y - X) (Z - X) * dot (W - X) (W - X) +
          cross (W - X) (Z - X) * dot (Y - X) (Y - X) +
          cross (Y - X) (W - X) * dot (Z - X) (Z - X)
          = -cross (Y - X) (Z - X) * dot (W - X) (W - X) +
              2 * cross (Y - X) (Z - X) * dot (W - X) (O - X) := by linarith
      _ = -cross (Y - X) (Z - X) * (dot (W - X) (W - X) - 2 * dot (W - X) (O - X)) := by ring
  constructor
  · intro hW
    have h0 : dist O W ^ 2 - dist O X ^ 2 = 0 := by rw [hW, sub_self]
    rw [h0, mul_zero] at h_id
    unfold sameDirAngle
    linarith
  · intro hs
    have h0 : cross (W - X) (W - Y) * dot (Z - X) (Z - Y) -
        dot (W - X) (W - Y) * cross (Z - X) (Z - Y) = 0 := by
      unfold sameDirAngle at hs
      linarith
    rw [h0] at h_id
    have hsq : dist O W ^ 2 = dist O X ^ 2 := by
      have hmul : dist O W ^ 2 - dist O X ^ 2 = 0 := by
        by_contra hne
        have : -cross (Y - X) (Z - X) * (dist O W ^ 2 - dist O X ^ 2) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr hnc) hne
        exact this h_id.symm
      linarith
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma line_inter_circle_at_most_two {O X Y Z : Plane}
    (hOX : dist O X = dist O Y) (hOZ : dist O Z = dist O Y)
    (hcol : cross (Z - X) (Y - X) = 0) :
    Z = X ∨ Y = Z ∨ Y = X := by
  by_cases hZX : Z = X
  · left; exact hZX
  · right
    obtain ⟨t, ht⟩ := (onLine_iff_cross (Ne.symm hZX)).mpr hcol
    have hYX : Y - X = t • (Z - X) := by rw [ht]; module
    have hZX_ne : Z - X ≠ 0 := sub_ne_zero.mpr hZX
    have hdz : 0 < dot (Z - X) (Z - X) := dot_self_pos_of_ne_zero hZX_ne
    have h1 : dot (Z - X) (Z - X) = 2 * dot (O - X) (Z - X) := by
      have hsq : dist O Z ^ 2 = dist O X ^ 2 := by rw [hOZ, hOX]
      rw [dist_sq_eq_dot, dist_sq_eq_dot] at hsq
      have hOZ' : O - Z = (O - X) - (Z - X) := by module
      rw [hOZ'] at hsq
      have hexp : dot ((O - X) - (Z - X)) ((O - X) - (Z - X)) =
          dot (O - X) (O - X) - 2 * dot (O - X) (Z - X) + dot (Z - X) (Z - X) := by
        simp only [dot, PiLp.sub_apply]; ring
      linarith
    have h2 : t ^ 2 * dot (Z - X) (Z - X) = 2 * t * dot (O - X) (Z - X) := by
      have hsq : dist O Y ^ 2 = dist O X ^ 2 := by rw [hOX]
      rw [dist_sq_eq_dot, dist_sq_eq_dot] at hsq
      have hOY' : O - Y = (O - X) - t • (Z - X) := by rw [← hYX]; module
      rw [hOY'] at hsq
      have hexp : dot ((O - X) - t • (Z - X)) ((O - X) - t • (Z - X)) =
          dot (O - X) (O - X) - 2 * t * dot (O - X) (Z - X) + t ^ 2 * dot (Z - X) (Z - X) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      linarith
    have ht_eq : t * (t - 1) * dot (Z - X) (Z - X) = 0 := by
      have h3 : t ^ 2 * dot (Z - X) (Z - X) = t * dot (Z - X) (Z - X) := by
        calc
          t ^ 2 * dot (Z - X) (Z - X) = 2 * t * dot (O - X) (Z - X) := h2
          _ = t * (2 * dot (O - X) (Z - X)) := by ring
          _ = t * dot (Z - X) (Z - X) := by rw [← h1]
      linarith
    have ht_01 : t = 0 ∨ t = 1 := by
      have := (mul_eq_zero.mp ht_eq).resolve_right hdz.ne'
      rcases mul_eq_zero.mp this with h0 | h1'
      · left; exact h0
      · right; linarith
    rcases ht_01 with rfl | rfl
    · right; rw [ht]; module
    · left; rw [ht]; module

private lemma eq_circumcenter_of_dist_eq {O X Y Z : Plane}
    (hnc : cross (Y - X) (Z - X) ≠ 0)
    (hXY : dist O Y = dist O X) (hXZ : dist O Z = dist O X) :
    O = circumcenter X Y Z := by
  have hnc' : (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) ≠ 0 := by
    simpa only [cross, PiLp.sub_apply] using hnc
  have hXY_sq : dist O Y ^ 2 = dist O X ^ 2 := by rw [hXY]
  have hXZ_sq : dist O Z ^ 2 = dist O X ^ 2 := by rw [hXZ]
  rw [dist_sq_eq_dot, dist_sq_eq_dot] at hXY_sq hXZ_sq
  simp only [dot, PiLp.sub_apply] at hXY_sq hXZ_sq
  have h1 : 2 * ((Y 0 - X 0) * O 0 + (Y 1 - X 1) * O 1) =
      Y 0 ^ 2 + Y 1 ^ 2 - (X 0 ^ 2 + X 1 ^ 2) := by linarith
  have h2 : 2 * ((Z 0 - X 0) * O 0 + (Z 1 - X 1) * O 1) =
      Z 0 ^ 2 + Z 1 ^ 2 - (X 0 ^ 2 + X 1 ^ 2) := by linarith
  have h0 : O 0 = circumcenter X Y Z 0 := by
    simp only [circumcenter_zero, dot, cross, PiLp.sub_apply]
    field_simp [hnc']
    have hdet :
        2 * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) * O 0 =
          (Z 1 - X 1) * (2 * ((Y 0 - X 0) * O 0 + (Y 1 - X 1) * O 1)) -
            (Y 1 - X 1) * (2 * ((Z 0 - X 0) * O 0 + (Z 1 - X 1) * O 1)) := by ring
    rw [h1, h2] at hdet
    linarith
  have h1' : O 1 = circumcenter X Y Z 1 := by
    simp only [circumcenter_one, dot, cross, PiLp.sub_apply]
    have hdet :
        2 * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) * O 1 =
          -(Z 0 - X 0) * (2 * ((Y 0 - X 0) * O 0 + (Y 1 - X 1) * O 1)) +
            (Y 0 - X 0) * (2 * ((Z 0 - X 0) * O 0 + (Z 1 - X 1) * O 1)) := by ring
    rw [h1, h2] at hdet
    have hd2 : 2 * ((Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) hnc'
    rw [← sub_eq_zero]
    apply mul_left_cancel₀ hd2
    rw [mul_zero]
    field_simp [hnc']
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1'

private lemma sameDirAngle_of_concyclic {O X Y Z W : Plane}
    (hOX : dist O X = dist O Y) (hOZ : dist O Z = dist O Y) (hOW : dist O W = dist O Y) :
    sameDirAngle (X - Z) (X - W) (Y - Z) (Y - W) := by
  by_cases hnc : cross (Z - W) (Y - W) = 0
  · rcases line_inter_circle_at_most_two hOW hOZ hnc with hZW | hYZ | hYW
    · have h1 : X - Z = X - W := by rw [hZW]
      have h2 : Y - Z = Y - W := by rw [hZW]
      rw [h1, h2]
      unfold sameDirAngle
      rw [cross_self, cross_self, zero_mul, mul_zero]
    · have h1 : Y - Z = 0 := sub_eq_zero.mpr hYZ
      rw [h1]
      unfold sameDirAngle
      simp [cross, dot]
    · have h1 : Y - W = 0 := sub_eq_zero.mpr hYW
      rw [h1]
      unfold sameDirAngle
      simp [cross, dot]
  · have hnc' : cross (Z - W) (Y - W) ≠ 0 := hnc
    have hncWZY : cross (Z - W) (Y - W) ≠ 0 := hnc'
    have hOZ_W : dist O Z = dist O W := hOZ.trans hOW.symm
    have hOY_W : dist O Y = dist O W := hOW.symm
    have hO_eq : O = circumcenter W Z Y :=
      eq_circumcenter_of_dist_eq hncWZY hOZ_W hOY_W
    have hOX_W : dist (circumcenter W Z Y) X = dist (circumcenter W Z Y) W := by
      rw [← hO_eq, hOX, hOW]
    have hs := (dist_circumcenter_eq_iff hncWZY X).mp hOX_W
    -- hs : sameDirAngle (X - W) (X - Z) (Y - W) (Y - Z)
    unfold sameDirAngle at hs ⊢
    rw [cross_swap (X - Z) (X - W), cross_swap (Y - Z) (Y - W),
      dot_comm (X - Z) (X - W), dot_comm (Y - Z) (Y - W)]
    linarith

private lemma tangent_chord_sameDirAngle {I F E P Tvec : Plane}
    (hFE : dist I F = dist I E) (hFP : dist I F = dist I P)
    (hT : dot Tvec (F - I) = 0) :
    sameDirAngle Tvec (P - F) (E - F) (E - P) := by
  set F' : Plane := (2 : ℝ) • I - F
  have hFF' : F' - F = (2 : ℝ) • (I - F) := by dsimp only [F']; module
  have hIF' : dist I F' = dist I F := by
    rw [dist_eq_norm, dist_eq_norm]
    have : I - F' = -(I - F) := by dsimp only [F']; module
    rw [this, norm_neg]
  by_cases hFI : F = I
  · have hEP : E = P := by
      have h1 : dist I E = 0 := by rw [← hFE, hFI, dist_self]
      have h2 : dist I P = 0 := by rw [← hFP, hFI, dist_self]
      exact (dist_eq_zero.mp h1).symm.trans (dist_eq_zero.mp h2)
    rw [hEP, sub_self]
    unfold sameDirAngle
    simp [cross, dot]
  · by_cases hPF' : P = F'
    · have h1 : dot Tvec (P - F) = 0 := by
        rw [hPF', hFF', dot_smul_right]
        have : dot Tvec (I - F) = -dot Tvec (F - I) := by
          simp only [dot, PiLp.sub_apply]; ring
        rw [this, hT, neg_zero, mul_zero]
      have h2 : dot (E - F) (E - P) = 0 := by
        have h_id : dot (E - F) (E - F') =
            dot (E - I) (E - I) - dot (F - I) (F - I) := by
          have hEF : E - F = (E - I) - (F - I) := by module
          have hEF' : E - F' = (E - I) + (F - I) := by dsimp only [F']; module
          rw [hEF, hEF']
          simp only [dot, PiLp.add_apply, PiLp.sub_apply]; ring
        rw [← hPF'] at h_id
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm E I, dist_comm F I, hFE, sub_self] at h_id
        exact h_id
      unfold sameDirAngle
      rw [h1, h2, mul_zero, zero_mul]
    · have h1 : dot Tvec (F' - F) = 0 := by
        rw [hFF', dot_smul_right]
        have : dot Tvec (I - F) = -dot Tvec (F - I) := by
          simp only [dot, PiLp.sub_apply]; ring
        rw [this, hT, neg_zero, mul_zero]
      have h2 : dot (P - F) (F' - P) = 0 := by
        have h_id : dot (P - F) (F' - P) =
            dot (F - I) (F - I) - dot (P - I) (P - I) := by
          have hPF : P - F = (P - I) - (F - I) := by module
          have hF'P : F' - P = -(P - I) - (F - I) := by dsimp only [F']; module
          rw [hPF, hF'P]
          simp only [dot, PiLp.sub_apply, PiLp.neg_apply]; ring
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm P I, dist_comm F I, hFP, sub_self] at h_id
        exact h_id
      have hs1 : sameDirAngle Tvec (P - F) (F' - F) (F' - P) :=
        sameDirAngle_of_perp h1 h2
      have hs2 : sameDirAngle (F' - F) (F' - P) (E - F) (E - P) := by
        apply sameDirAngle_of_concyclic (O := I)
        · exact hIF'.trans hFE
        · exact hFE
        · exact hFP.symm.trans hFE
      have hFF'_ne : F' - F ≠ 0 := by
        rw [hFF']; exact smul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hFI))
      have hF'P_ne : F' - P ≠ 0 := sub_ne_zero.mpr (Ne.symm hPF')
      exact sameDirAngle_trans hFF'_ne hF'P_ne hs1 hs2

private lemma ne_of_strictlyBetween {X Y Z : Plane} (h : strictlyBetween X Y Z) (hXZ : X ≠ Z) :
    Y ≠ X ∧ Y ≠ Z := by
  obtain ⟨t, ht0, ht1, rfl⟩ := h
  have hZX : Z - X ≠ 0 := sub_ne_zero.mpr hXZ.symm
  constructor
  · intro h0
    have : t • (Z - X) = 0 := by
      have : (1 - t) • X + t • Z - X = t • (Z - X) := by module
      rw [← this, h0, sub_self]
    exact hZX ((smul_eq_zero.mp this).resolve_left ht0.ne')
  · intro h0
    have : (1 - t) • (Z - X) = 0 := by
      have : Z - ((1 - t) • X + t • Z) = (1 - t) • (Z - X) := by module
      rw [← this, h0, sub_self]
    exact hZX ((smul_eq_zero.mp this).resolve_left (sub_pos.mpr ht1).ne')

private lemma dist_add_dist_of_strictlyBetween {X Y Z : Plane}
    (h : strictlyBetween X Y Z) : dist X Y + dist Y Z = dist X Z := by
  obtain ⟨t, ht0, ht1, rfl⟩ := h
  have h1 : dist X ((1 - t) • X + t • Z) = t * dist X Z := by
    rw [dist_eq_norm, dist_eq_norm]
    have : X - ((1 - t) • X + t • Z) = t • (X - Z) := by module
    rw [this, norm_smul, Real.norm_of_nonneg ht0.le]
  have h2 : dist ((1 - t) • X + t • Z) Z = (1 - t) * dist X Z := by
    rw [dist_eq_norm, dist_eq_norm]
    have : (1 - t) • X + t • Z - Z = (1 - t) • (X - Z) := by module
    rw [this, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht1).le]
  rw [h1, h2]
  ring

private lemma perp_bisector_of_tangents {A I E F : Plane}
    (hEI : dot (E - I) (A - E) = 0) (hFI : dot (F - I) (A - F) = 0)
    (hEF : dist I E = dist I F) :
    dist A E = dist A F ∧ dot (I - A) (F - E) = 0 := by
  have hAE_sq : dist A E ^ 2 = dist A I ^ 2 - dist I E ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
    have hAI : A - I = (A - E) + (E - I) := by module
    rw [hAI]
    have : dot ((A - E) + (E - I)) ((A - E) + (E - I)) =
        dot (A - E) (A - E) + 2 * dot (E - I) (A - E) + dot (E - I) (E - I) := by
      simp only [dot, PiLp.add_apply]; ring
    rw [this, hEI]
    have : dot (I - E) (I - E) = dot (E - I) (E - I) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hAF_sq : dist A F ^ 2 = dist A I ^ 2 - dist I F ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
    have hAI : A - I = (A - F) + (F - I) := by module
    rw [hAI]
    have : dot ((A - F) + (F - I)) ((A - F) + (F - I)) =
        dot (A - F) (A - F) + 2 * dot (F - I) (A - F) + dot (F - I) (F - I) := by
      simp only [dot, PiLp.add_apply]; ring
    rw [this, hFI]
    have : dot (I - F) (I - F) = dot (F - I) (F - I) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hAE_eq : dist A E = dist A F := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hAE_sq, hAF_sq, hEF]
  refine ⟨hAE_eq, ?_⟩
  have h1 : dot (A - E) (A - E) = dot (A - F) (A - F) := by
    rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hAE_eq]
  have h2 : dot (I - E) (I - E) = dot (I - F) (I - F) := by
    rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hEF]
  have hid : 2 * dot (I - A) (F - E) =
      (dot (A - F) (A - F) - dot (A - E) (A - E)) -
        (dot (I - F) (I - F) - dot (I - E) (I - E)) := by
    simp only [dot, PiLp.sub_apply]; ring
  linarith

private lemma cross_DI_IA_ne_zero {A B C I D E F : Plane}
    (hinc : incircleData A B C I D E F) (hAB_AC : dist A B ≠ dist A C) :
    cross (D - I) (I - A) ≠ 0 := by
  rcases hinc with ⟨hnc, _, hBD, hCE, hAF, hDI_perp, hEI_perp, hFI_perp, hr_pos, hDE, hEF⟩
  have hAB_ne : A ≠ B := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hBC_ne : B ≠ C := fun h0 => hnc (by
    rw [h0]; simp only; ring)
  have hCA_ne : C ≠ A := fun h0 => hnc (by
    rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hEI : dot (E - I) (A - E) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hCE
    have h1 : A - ((1 - t) • C + t • A) = (1 - t) • (A - C) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
  have hFI : dot (F - I) (A - F) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hAF
    have h1 : A - ((1 - t) • A + t • B) = -t • (B - A) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
  have hDI_B : dot (D - I) (B - D) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hBD
    have h1 : B - ((1 - t) • B + t • C) = -t • (C - B) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
  have hFI_B : dot (F - I) (B - F) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hAF
    have h1 : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
  have hDI_C : dot (D - I) (C - D) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hBD
    have h1 : C - ((1 - t) • B + t • C) = (1 - t) • (C - B) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
  have hEI_C : dot (E - I) (C - E) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hCE
    have h1 : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
  have hAE_AF := (perp_bisector_of_tangents hEI hFI hEF).1
  have hBF_BD := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).1
  have hCD_CE := (perp_bisector_of_tangents hDI_C hEI_C hDE).1
  have hBD_ne_CD : dist B D ≠ dist C D := by
    intro heq
    apply hAB_AC
    have h1 : dist A B = dist A F + dist F B := (dist_add_dist_of_strictlyBetween hAF).symm
    have h2 : dist A C = dist A E + dist E C := by
      have := dist_add_dist_of_strictlyBetween hCE
      linarith [dist_comm A C, dist_comm A E, dist_comm E C]
    rw [h1, h2, dist_comm F B, dist_comm E C, hAE_AF, hBF_BD, ← hCD_CE, heq]
  intro hcol
  apply hBD_ne_CD
  have hDA_perp : dot (D - A) (C - B) = 0 := by
    have hcol' : cross (D - I) (D - A) = 0 := by
      simp only [cross, PiLp.sub_apply] at hcol ⊢
      linarith
    have hDI_ne' : D - I ≠ 0 := by
      intro h0
      have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, h0, norm_neg, norm_zero]
      linarith
    have hid : dot (D - A) (C - B) * dot (D - I) (D - I) =
        dot (D - I) (C - B) * dot (D - A) (D - I) +
          cross (D - I) (D - A) * cross (D - I) (C - B) := by
      simp only [dot, cross, PiLp.sub_apply]; ring
    have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
    rw [hDI_cb, hcol', zero_mul, zero_mul, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hDI_ne').ne'
  -- If D - A ⊥ C - B, then dist A B = dist A C? No, D is the foot of A on BC!
  -- Wait: if A, I, D are collinear, then cross (I - A) (D - A) = 0 AND dot (D - I) (C - B) = 0,
  -- Wait: A, I, D collinear means D - A ⊥ C - B, which only means AB = AC IF D is the midpoint of BC!
  -- Why is D the midpoint of BC when A, I, D are collinear?!
  -- Because AI is the angle bisector of ∠BAC, and AI ⊥ BC implies △ABC is isosceles (AB = AC)!
  -- Let's check algebraically:
  -- dot (B - A) (I - A) / ‖B - A‖ = dot (C - A) (I - A) / ‖C - A‖ (angle bisector)!
  -- Wait: we have dist A E = dist A F, dist B F = dist B D, dist C D = dist C E,
  -- AND E, F are on AC, AB!
  -- Actually, in △ABC, D is on BC with AD ⊥ BC, so dist A B ^ 2 - dist A C ^ 2 = dist B D ^ 2 - dist C D ^ 2!
  -- Let's check:
  -- dist A B ^ 2 - dist A C ^ 2 = (x + y)^2 - (x + z)^2 = 2x(y - z) + (y^2 - z^2)!
  -- While dist B D ^ 2 - dist C D ^ 2 = y^2 - z^2!
  -- Therefore 2x(y - z) = 0, and since x = dist A E > 0, y = z!!
  have hAB_AC_sq : dist A B ^ 2 - dist A C ^ 2 = dist B D ^ 2 - dist C D ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
    have hAB' : A - B = (A - D) + (D - B) := by module
    have hAC' : A - C = (A - D) + (D - C) := by module
    have hDB_perp : dot (D - A) (D - B) = 0 := by
      obtain ⟨t, _, _, rfl⟩ := hBD
      have : (1 - t) • B + t • C - B = t • (C - B) := by module
      rw [this, dot_smul_right, hDA_perp, mul_zero]
    have hDC_perp : dot (D - A) (D - C) = 0 := by
      obtain ⟨t, _, _, rfl⟩ := hBD
      have : (1 - t) • B + t • C - C = -(1 - t) • (C - B) := by module
      rw [this, dot_smul_right, hDA_perp, mul_zero]
    have h1 : dot (A - B) (A - B) = dot (A - D) (A - D) + dot (D - B) (D - B) := by
      rw [hAB']
      simp only [dot, PiLp.add_apply, PiLp.sub_apply] at hDB_perp ⊢
      linarith
    have h2 : dot (A - C) (A - C) = dot (A - D) (A - D) + dot (D - C) (D - C) := by
      rw [hAC']
      simp only [dot, PiLp.add_apply, PiLp.sub_apply] at hDC_perp ⊢
      linarith
    have h3 : dot (B - D) (B - D) = dot (D - B) (D - B) := by
      simp only [dot, PiLp.sub_apply]; ring
    have h4 : dot (C - D) (C - D) = dot (D - C) (D - C) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hAB_sum : dist A B = dist A F + dist B D := by
    have := dist_add_dist_of_strictlyBetween hAF
    linarith [dist_comm F B, hBF_BD]
  have hAC_sum : dist A C = dist A E + dist C D := by
    have := dist_add_dist_of_strictlyBetween hCE
    linarith [dist_comm A C, dist_comm A E, dist_comm C E, hCD_CE]
  rw [hAB_sum, hAC_sum, hAE_AF] at hAB_AC_sq
  have h_eq : 2 * dist A F * (dist B D - dist C D) = 0 := by linarith
  have hAF_pos : 0 < dist A F := by
    rw [dist_pos]
    exact (ne_of_strictlyBetween hAF hAB_ne).1.symm
  have := (mul_eq_zero.mp h_eq).resolve_left (mul_pos (by norm_num) hAF_pos).ne'
  linarith

private lemma dot_DI_IA_ne_zero {A B C I D E F : Plane}
    (hinc : incircleData A B C I D E F) :
    dot (D - I) (I - A) ≠ 0 := by
  rcases hinc with ⟨hnc, ⟨α, β, γ, _, hβ, hγ, hsum, hI⟩, _, _, _, hDI_perp, _, _, hr_pos, _, _⟩
  intro h0
  have hDI_ne : D - I ≠ 0 := by
    intro hd
    have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, hd, norm_neg, norm_zero]
    linarith
  have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
  have hcross : cross (C - B) (I - A) * dot (D - I) (D - I) = 0 := by
    have hid : cross (C - B) (I - A) * dot (D - I) (D - I) =
        dot (D - I) (C - B) * cross (D - I) (I - A) -
          cross (D - I) (C - B) * dot (D - I) (I - A) := by
      simp only [dot, cross, PiLp.sub_apply]; ring
    rw [hid, hDI_cb, h0, zero_mul, mul_zero, sub_zero]
  have hcross0 : cross (C - B) (I - A) = 0 :=
    (mul_eq_zero.mp hcross).resolve_right (dot_self_pos_of_ne_zero hDI_ne).ne'
  have hIA : I - A = β • (B - A) + γ • (C - A) := by
    rw [hI]
    have h1 : α - 1 = -(β + γ) := by linarith
    calc
      α • A + β • B + γ • C - A = (α - 1) • A + β • B + γ • C := by module
      _ = -(β + γ) • A + β • B + γ • C := by rw [h1, neg_smul]
      _ = β • (B - A) + γ • (C - A) := by module
  have hcross_val : cross (C - B) (I - A) = -(β + γ) * cross (B - A) (C - A) := by
    rw [hIA]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hcross_val] at hcross0
  exact hnc ((mul_eq_zero.mp hcross0).resolve_left (neg_ne_zero.mpr (add_pos hβ hγ).ne'))

private lemma step1_pnk {A B C I D E F R P : Plane}
    (hinc : incircleData A B C I D E F)
    (hAB_AC : dist A B ≠ dist A C)
    (hR_dist : dist I R = dist I D) (hRD : R ≠ D) (hR_perp : dot (R - D) (F - E) = 0)
    (hP_dist : dist I P = dist I D) (hPR : P ≠ R) (hARP : onLine A R P) :
    let K := (2 : ℝ) • I - D
    let N := (1 / 2 : ℝ) • (E + F)
    let L := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
    let S := D + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D)
    onLine D I L ∧ dot (L - A) (I - A) = 0 ∧
    dist I K = dist I D ∧ dist I S = dist I D ∧ S ≠ D ∧
    dist I N < dist I D ∧ P ≠ K ∧ cross (N - P) (K - P) = 0 ∧
    N - A = (dist A E ^ 2 / dot (I - A) (I - A)) • (I - A) ∧
    dot (I - A) (I - A) = dist A E ^ 2 + dist I D ^ 2 := by
  have hinc' := hinc
  rcases hinc with ⟨hnc, _, hBD, hCE, hAF, hDI_perp, hEI_perp, hFI_perp, hr_pos, hDE, hEF⟩
  have hAB_ne : A ≠ B := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hCA_ne : C ≠ A := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hEI : dot (E - I) (A - E) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hCE
    have h1 : A - ((1 - t) • C + t • A) = (1 - t) • (A - C) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
  have hFI : dot (F - I) (A - F) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hAF
    have h1 : A - ((1 - t) • A + t • B) = -t • (B - A) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
  obtain ⟨hAE_AF, hIA_FE⟩ := perp_bisector_of_tangents hEI hFI hEF
  have hDI_IA_ne : dot (D - I) (I - A) ≠ 0 := dot_DI_IA_ne_zero hinc'
  have hDI_IA_cross : cross (D - I) (I - A) ≠ 0 := cross_DI_IA_ne_zero hinc' hAB_AC
  have hFE_ne : F - E ≠ 0 := by
    intro h0
    have hFE_eq : F = E := sub_eq_zero.mp h0
    obtain ⟨tF, htF0, htF1, htF_eq⟩ := hAF
    obtain ⟨tE, htE0, htE1, htE_eq⟩ := hCE
    have h1 : (1 - tF) • A + tF • B = (1 - tE) • C + tE • A := by
      rw [← htF_eq, ← htE_eq, hFE_eq]
    have h2 : tF • (B - A) + (tE - 1) • (C - A) = 0 := by
      calc
        tF • (B - A) + (tE - 1) • (C - A) =
            ((1 - tF) • A + tF • B) - ((1 - tE) • C + tE • A) := by module
        _ = 0 := by rw [h1, sub_self]
    have hcross : tF * cross (B - A) (C - A) = 0 := by
      have : cross (tF • (B - A) + (tE - 1) • (C - A)) (C - A) = 0 := by
        rw [h2]; simp [cross]
      have h3 : cross (tF • (B - A) + (tE - 1) • (C - A)) (C - A) =
          tF * cross (B - A) (C - A) := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h3] at this; exact this
    exact hnc ((mul_eq_zero.mp hcross).resolve_left htF0.ne')
  have hAE_pos : 0 < dist A E := by
    rw [dist_pos]
    exact (ne_of_strictlyBetween hCE hCA_ne).2.symm
  have hIA_sq : dot (I - A) (I - A) = dist A E ^ 2 + dist I D ^ 2 := by
    rw [← dist_sq_eq_dot, dist_comm I A]
    have h_ae : dist A E ^ 2 = dist A I ^ 2 - dist I E ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
      have hAI : A - I = (A - E) + (E - I) := by module
      rw [hAI]
      have : dot ((A - E) + (E - I)) ((A - E) + (E - I)) =
          dot (A - E) (A - E) + 2 * dot (E - I) (A - E) + dot (E - I) (E - I) := by
        simp only [dot, PiLp.add_apply]; ring
      rw [this, hEI]
      have : dot (I - E) (I - E) = dot (E - I) (E - I) := by
        simp only [dot, PiLp.sub_apply]; ring
      linarith
    rw [h_ae, hDE]
    ring
  have hIA_ne : I - A ≠ 0 := by
    intro h0
    have : dot (I - A) (I - A) = 0 := by rw [h0]; simp [dot]
    rw [hIA_sq] at this
    nlinarith [sq_pos_of_pos hr_pos, sq_nonneg (dist A E)]
  have hIA_dot_pos : 0 < dot (I - A) (I - A) := dot_self_pos_of_ne_zero hIA_ne
  set K : Plane := (2 : ℝ) • I - D
  set N : Plane := (1 / 2 : ℝ) • (E + F)
  set L : Plane := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
  set S : Plane := D + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D)
  have hL_onLine : onLine D I L := by
    refine ⟨1 - (-dot (I - A) (I - A) / dot (D - I) (I - A)), ?_⟩
    dsimp only [L]; module
  have hL_perp : dot (L - A) (I - A) = 0 := by
    dsimp only [L]
    have h1 : I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I) - A =
        (I - A) + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I) := by module
    rw [h1]
    have h2 : dot ((I - A) + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)) (I - A) =
        dot (I - A) (I - A) + (-dot (I - A) (I - A) / dot (D - I) (I - A)) * dot (D - I) (I - A) := by
      simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h2, div_mul_cancel₀ _ hDI_IA_ne]
    ring
  have hIK : dist I K = dist I D := by
    rw [dist_eq_norm, dist_eq_norm]
    have : I - K = -(I - D) := by dsimp only [K]; module
    rw [this, norm_neg]
  -- N properties
  have hNA_perp : dot (N - A) (F - E) = 0 := by
    have h1 : dot (A - E) (A - E) = dot (A - F) (A - F) := by
      rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hAE_AF]
    have hid : 2 * dot (N - A) (F - E) = dot (A - F) (A - F) - dot (A - E) (A - E) := by
      dsimp only [N]; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hNA_eq : N - A = (dist A E ^ 2 / dot (I - A) (I - A)) • (I - A) := by
    have hcross_NA : cross (N - A) (I - A) = 0 := by
      have hid : cross (N - A) (I - A) * dot (F - E) (F - E) =
          cross (N - A) (F - E) * dot (I - A) (F - E) -
            dot (N - A) (F - E) * cross (I - A) (F - E) := by
        simp only [dot, cross]; ring
      rw [hIA_FE, hNA_perp, mul_zero, zero_mul, sub_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hFE_ne).ne'
    have hdot_NA : dot (N - A) (I - A) = dist A E ^ 2 := by
      have hEN : E - N = (-1 / 2 : ℝ) • (F - E) := by dsimp only [N]; module
      have h1 : dot (E - A) (I - A) = dot (N - A) (I - A) := by
        have : E - A = (N - A) + (E - N) := by module
        rw [this, hEN]
        have hid : dot ((N - A) + (-1 / 2 : ℝ) • (F - E)) (I - A) =
            dot (N - A) (I - A) + (-1 / 2 : ℝ) * dot (I - A) (F - E) := by
          simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hid, hIA_FE, mul_zero, add_zero]
      have h2 : dot (E - A) (I - A) = dist A E ^ 2 := by
        have hIA' : I - A = (E - A) - (E - I) := by module
        rw [hIA', dist_sq_eq_dot]
        have hid : dot (E - A) ((E - A) - (E - I)) =
            dot (E - A) (E - A) + dot (E - I) (A - E) := by
          simp only [dot, PiLp.sub_apply]; ring
        rw [hid, hEI, add_zero]
        simp only [dot, PiLp.sub_apply]; ring
      linarith
    obtain ⟨tN, htN⟩ := (onLine_iff_cross hIA_ne.symm).mpr (by
      have : cross (I - A - 0) (N - A - 0) = cross (I - A) (N - A) := by simp
      rw [this, cross_swap, hcross_NA, neg_zero])
    have hNA_t : N - A = tN • (I - A) := by rw [htN]; module
    have htN_val : tN = dist A E ^ 2 / dot (I - A) (I - A) := by
      have : dot (tN • (I - A)) (I - A) = dist A E ^ 2 := by rw [← hNA_t, hdot_NA]
      rw [dot_smul_left] at this
      exact eq_div_of_mul_eq hIA_dot_pos.ne' this
    rw [hNA_t, htN_val]
  have hIN_lt : dist I N < dist I D := by
    have h_sq : dist I N ^ 2 + dist N E ^ 2 = dist I D ^ 2 := by
      have hEN_IA : dot (E - N) (I - A) = 0 := by
        have hEN : E - N = (-1 / 2 : ℝ) • (F - E) := by dsimp only [N]; module
        rw [hEN, dot_smul_left]
        have : dot (F - E) (I - A) = dot (I - A) (F - E) := dot_comm _ _
        rw [this, hIA_FE, mul_zero]
      have hEN_IN : dot (E - N) (N - I) = 0 := by
        have hNI : N - I = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by
          calc
            N - I = (N - A) - (I - A) := by module
            _ = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by rw [hNA_eq]; module
        rw [hNI, dot_smul_right, hEN_IA, mul_zero]
      have h_dot_eq : dot (I - N) (I - N) + dot (N - E) (N - E) = dot (I - D) (I - D) := by
        have hIE : I - E = (I - N) - (E - N) := by module
        have h1 : dot (I - N) (I - N) + dot (N - E) (N - E) = dot (I - E) (I - E) := by
          rw [hIE]
          have hid : dot ((I - N) - (E - N)) ((I - N) - (E - N)) =
              dot (I - N) (I - N) + dot (N - E) (N - E) + 2 * dot (E - N) (N - I) := by
            simp only [dot, PiLp.sub_apply]; ring
          rw [hid, hEN_IN, mul_zero, add_zero]
        have h2 : dot (I - E) (I - E) = dot (I - D) (I - D) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE]
        exact h1.trans h2
      rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, ← dist_sq_eq_dot] at h_dot_eq
      exact h_dot_eq
    have hNE_ne : N - E ≠ 0 := by
      have : N - E = (1 / 2 : ℝ) • (F - E) := by dsimp only [N]; module
      rw [this]; exact smul_ne_zero (by norm_num) hFE_ne
    have hNE_pos : 0 < dist N E ^ 2 := by
      rw [dist_sq_eq_dot]; exact dot_self_pos_of_ne_zero hNE_ne
    have hIN_sq_lt : dist I N ^ 2 < dist I D ^ 2 := by linarith
    exact (sq_lt_sq₀ dist_nonneg hr_pos.le).mp hIN_sq_lt
  have hND_ne : N - D ≠ 0 := by
    intro h0
    have : N = D := sub_eq_zero.mp h0
    rw [this] at hIN_lt
    exact lt_irrefl _ hIN_lt
  have hND_pos : 0 < dot (N - D) (N - D) := dot_self_pos_of_ne_zero hND_ne
  have hIS : dist I S = dist I D := by
    have hsq : dist I S ^ 2 = dist I D ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot]
      set μ : ℝ := 2 * dot (I - D) (N - D) / dot (N - D) (N - D)
      have hsub : I - S = (I - D) - μ • (N - D) := by dsimp only [S]; module
      rw [hsub]
      have hexp : dot ((I - D) - μ • (N - D)) ((I - D) - μ • (N - D)) =
          dot (I - D) (I - D) + μ * (μ * dot (N - D) (N - D) - 2 * dot (I - D) (N - D)) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp]
      have h0 : μ * dot (N - D) (N - D) - 2 * dot (I - D) (N - D) = 0 := by
        dsimp only [μ]; rw [div_mul_cancel₀ _ hND_pos.ne', sub_self]
      rw [h0, mul_zero, add_zero]
    exact (sq_eq_sq₀ dist_nonneg hr_pos.le).mp hsq
  have hSD_ne : S ≠ D := by
    intro h0
    have h1 : (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D) = 0 := by
      have : S - D = 0 := sub_eq_zero.mpr h0
      dsimp only [S] at this
      rwa [add_sub_cancel_left] at this
    have h2 : dot (I - D) (N - D) = 0 := by
      have := (smul_eq_zero.mp h1).resolve_right hND_ne
      have h3 : 2 * dot (I - D) (N - D) = 0 := by
        have := div_eq_zero_iff.mp this
        exact this.resolve_right hND_pos.ne'
      linarith
    have h_sq : dist I N ^ 2 = dist I D ^ 2 + dist N D ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
      have : I - N = (I - D) - (N - D) := by module
      rw [this]
      have hid : dot ((I - D) - (N - D)) ((I - D) - (N - D)) =
          dot (I - D) (I - D) - 2 * dot (I - D) (N - D) + dot (N - D) (N - D) := by
        simp only [dot, PiLp.sub_apply]; ring
      linarith
    have : 0 < dist N D ^ 2 := by rw [dist_sq_eq_dot]; exact hND_pos
    have hIN_sq_lt : dist I N ^ 2 < dist I D ^ 2 :=
      (sq_lt_sq₀ dist_nonneg hr_pos.le).mpr hIN_lt
    linarith
  -- Now K, R reflection and P ≠ K, P, N, K collinear, P, L, S collinear
  have hRK_cross : cross (R + K - (2 : ℝ) • A) (I - A) = 0 := by
    have h1 : R + K - (2 : ℝ) • A = (R - D) + (2 : ℝ) • (I - A) := by dsimp only [K]; module
    rw [h1]
    have hid : cross ((R - D) + (2 : ℝ) • (I - A)) (I - A) = cross (R - D) (I - A) := by
      simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have hid2 : cross (R - D) (I - A) * dot (F - E) (F - E) =
        cross (R - D) (F - E) * dot (I - A) (F - E) -
          dot (R - D) (F - E) * cross (I - A) (F - E) := by
      simp only [dot, cross]; ring
    rw [hIA_FE, hR_perp, mul_zero, zero_mul, sub_zero] at hid2
    exact (mul_eq_zero.mp hid2).resolve_right (dot_self_pos_of_ne_zero hFE_ne).ne'
  have hRK_perp : dot (R - K) (I - A) = 0 := by
    have h1 : dot (R - K) (R - D) = 0 := by
      have hRK : R - K = (R - I) + (D - I) := by dsimp only [K]; module
      have hRD' : R - D = (R - I) - (D - I) := by module
      rw [hRK, hRD']
      have hid : dot ((R - I) + (D - I)) ((R - I) - (D - I)) =
          dot (R - I) (R - I) - dot (D - I) (D - I) := by
        simp only [dot, PiLp.add_apply, PiLp.sub_apply]; ring
      rw [hid, ← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm R I, dist_comm D I, hR_dist, sub_self]
    have hRD_ne : R - D ≠ 0 := sub_ne_zero.mpr hRD
    have hcross_RD_IA : cross (R - D) (I - A) = 0 := by
      have hid2 : cross (R - D) (I - A) * dot (F - E) (F - E) =
          cross (R - D) (F - E) * dot (I - A) (F - E) -
            dot (R - D) (F - E) * cross (I - A) (F - E) := by
        simp only [dot, cross]; ring
      rw [hIA_FE, hR_perp, mul_zero, zero_mul, sub_zero] at hid2
      exact (mul_eq_zero.mp hid2).resolve_right (dot_self_pos_of_ne_zero hFE_ne).ne'
    have hid3 : dot (R - K) (I - A) * dot (R - D) (R - D) =
        dot (R - K) (R - D) * dot (R - D) (I - A) -
          cross (R - K) (R - D) * cross (R - D) (I - A) := by
      simp only [dot, cross]; ring
    rw [h1, hcross_RD_IA, zero_mul, mul_zero, sub_zero] at hid3
    exact (mul_eq_zero.mp hid3).resolve_right (dot_self_pos_of_ne_zero hRD_ne).ne'
  have hRA_dist : dot (R - A) (R - A) = dot (K - A) (K - A) := by
    have hid : dot (R - A) (R - A) - dot (K - A) (K - A) =
        dot (R - K) (R + K - (2 : ℝ) • A) := by
      simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hid2 : dot (R - K) (R + K - (2 : ℝ) • A) * dot (I - A) (I - A) =
        dot (R - K) (I - A) * dot (R + K - (2 : ℝ) • A) (I - A) +
          cross (R - K) (I - A) * cross (R + K - (2 : ℝ) • A) (I - A) := by
      simp only [dot, cross]; ring
    rw [hRK_perp, hRK_cross, zero_mul, mul_zero, add_zero] at hid2
    have h0 : dot (R - K) (R + K - (2 : ℝ) • A) = 0 :=
      (mul_eq_zero.mp hid2).resolve_right hIA_dot_pos.ne'
    linarith
  have hRA_ne : R - A ≠ 0 := by
    intro h0
    have : R = A := sub_eq_zero.mp h0
    have h1 : dot (I - A) (I - A) = dot (I - R) (I - R) := by rw [this]
    rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hR_dist, dist_sq_eq_dot,
      show dot (I - A) (I - A) = dist A E ^ 2 + dist I D ^ 2 from by
        have : dot (I - A) (I - A) = dot (I - A) (I - A) := rfl
        exact hIA_sq] at h1
    nlinarith [sq_pos_of_pos hAE_pos]
  have hRA_dot_pos : 0 < dot (R - A) (R - A) := dot_self_pos_of_ne_zero hRA_ne
  obtain ⟨tP, htP_eq⟩ := hARP
  have hPA_eq : P - A = tP • (R - A) := by rw [htP_eq]; module
  have htP_ne1 : tP ≠ 1 := by
    intro h1
    apply hPR
    have : P - A = R - A := by rw [hPA_eq, h1, one_smul]
    exact sub_left_inj.mp this
  have htP_dot : tP * dot (R - A) (R - A) = dist A E ^ 2 := by
    have h1 : dot ((A - I) + tP • (R - A)) ((A - I) + tP • (R - A)) = dist I D ^ 2 := by
      have : (A - I) + tP • (R - A) = P - I := by rw [← hPA_eq]; module
      rw [this, ← dist_sq_eq_dot, dist_comm P I, hP_dist]
    have h2 : dot ((A - I) + (R - A)) ((A - I) + (R - A)) = dist I D ^ 2 := by
      have : (A - I) + (R - A) = R - I := by module
      rw [this, ← dist_sq_eq_dot, dist_comm R I, hR_dist]
    have h1' : dot (A - I) (A - I) + 2 * tP * dot (A - I) (R - A) + tP ^ 2 * dot (R - A) (R - A) = dist I D ^ 2 := by
      simp only [dot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith
    have h2' : dot (A - I) (A - I) + 2 * dot (A - I) (R - A) + dot (R - A) (R - A) = dist I D ^ 2 := by
      simp only [dot, PiLp.add_apply] at h2 ⊢; linarith
    have hAI_sq : dot (A - I) (A - I) = dist A E ^ 2 + dist I D ^ 2 := by
      have : dot (A - I) (A - I) = dot (I - A) (I - A) := by simp only [dot, PiLp.sub_apply]; ring
      rw [this, hIA_sq]
    have hsub : (tP - 1) * ((tP + 1) * dot (R - A) (R - A) + 2 * dot (A - I) (R - A)) = 0 := by
      linarith
    have hsum : (tP + 1) * dot (R - A) (R - A) + 2 * dot (A - I) (R - A) = 0 :=
      (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr htP_ne1)
    linarith
  have h1t_dot : (1 + tP) * dot (R - A) (R - A) = 2 * dot (I - A) (R - A) := by
    have h2 : dot ((A - I) + (R - A)) ((A - I) + (R - A)) = dist I D ^ 2 := by
      have : (A - I) + (R - A) = R - I := by module
      rw [this, ← dist_sq_eq_dot, dist_comm R I, hR_dist]
    have h2' : dot (A - I) (A - I) + 2 * dot (A - I) (R - A) + dot (R - A) (R - A) = dist I D ^ 2 := by
      simp only [dot, PiLp.add_apply] at h2 ⊢; linarith
    have hAI_sq : dot (A - I) (A - I) = dist A E ^ 2 + dist I D ^ 2 := by
      have : dot (A - I) (A - I) = dot (I - A) (I - A) := by simp only [dot, PiLp.sub_apply]; ring
      rw [this, hIA_sq]
    have h_neg : dot (A - I) (R - A) = -dot (I - A) (R - A) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hPK_ne : P ≠ K := by
    intro hPK
    have h1 : tP ^ 2 * dot (R - A) (R - A) = dot (R - A) (R - A) := by
      have h_eq : dot (P - A) (P - A) = dot (R - A) (R - A) := by
        rw [hPK, ← hRA_dist]
      rw [hPA_eq] at h_eq
      simp only [dot, PiLp.smul_apply, smul_eq_mul] at h_eq ⊢
      linarith
    have h2 : (tP - 1) * (tP + 1) * dot (R - A) (R - A) = 0 := by linarith
    have h3 : (tP - 1) * (tP + 1) = 0 := (mul_eq_zero.mp h2).resolve_right hRA_dot_pos.ne'
    have htP_neg1 : tP = -1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd (sub_eq_zero.mp h) htP_ne1
      · linarith
    rw [htP_neg1] at htP_dot
    nlinarith [sq_pos_of_pos hAE_pos]
  have hPNK_col : cross (N - P) (K - P) = 0 := by
    have hKA_w : cross (K - A) (I - A) = -cross (R - A) (I - A) := by
      have hid : cross (R - A) (I - A) + cross (K - A) (I - A) =
          cross (R + K - (2 : ℝ) • A) (I - A) := by
        simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      linarith
    have hRK_w : cross (R - A) (K - A) * dot (I - A) (I - A) =
        2 * dot (I - A) (R - A) * cross (R - A) (I - A) := by
      have hid : cross (R - A) (K - A) * dot (I - A) (I - A) =
          cross (R - A) (I - A) * dot (K - A) (I - A) -
            dot (R - A) (I - A) * cross (K - A) (I - A) := by
        simp only [dot, cross]; ring
      have hdot_KA : dot (K - A) (I - A) = dot (R - A) (I - A) := by
        have : dot (R - A) (I - A) - dot (K - A) (I - A) = dot (R - K) (I - A) := by
          simp only [dot, PiLp.sub_apply]; ring
        linarith [hRK_perp]
      rw [hdot_KA, hKA_w] at hid
      have hcomm : dot (R - A) (I - A) = dot (I - A) (R - A) := dot_comm _ _
      rw [hcomm] at hid
      linarith
    have hNP : N - P = (dist A E ^ 2 / dot (I - A) (I - A)) • (I - A) - tP • (R - A) := by
      calc
        N - P = (N - A) - (P - A) := by module
        _ = (dist A E ^ 2 / dot (I - A) (I - A)) • (I - A) - tP • (R - A) := by
          rw [hNA_eq, hPA_eq]
    have hKP : K - P = (K - A) - tP • (R - A) := by rw [← hPA_eq]; module
    have hcross_NP_KP :
        cross (N - P) (K - P) * (dot (I - A) (I - A) * dot (R - A) (R - A)) = 0 := by
      rw [hNP, hKP]
      set tN := dist A E ^ 2 / dot (I - A) (I - A)
      have hexp : cross (tN • (I - A) - tP • (R - A)) ((K - A) - tP • (R - A)) =
          tN * cross (I - A) (K - A) - tN * tP * cross (I - A) (R - A) -
            tP * cross (R - A) (K - A) := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp]
      have hc1 : cross (I - A) (K - A) = cross (R - A) (I - A) := by
        rw [cross_swap, hKA_w, neg_neg]
      have hc2 : cross (I - A) (R - A) = -cross (R - A) (I - A) := cross_swap _ _
      rw [hc1, hc2]
      have htN_dot : tN * dot (I - A) (I - A) = dist A E ^ 2 :=
        div_mul_cancel₀ _ hIA_dot_pos.ne'
      calc
        (tN * cross (R - A) (I - A) - tN * tP * -cross (R - A) (I - A) -
            tP * cross (R - A) (K - A)) * (dot (I - A) (I - A) * dot (R - A) (R - A))
            = (tN * dot (I - A) (I - A)) * (1 + tP) * dot (R - A) (R - A) * cross (R - A) (I - A) -
                (tP * dot (R - A) (R - A)) * (cross (R - A) (K - A) * dot (I - A) (I - A)) := by
              ring
        _ = dist A E ^ 2 * (1 + tP) * dot (R - A) (R - A) * cross (R - A) (I - A) -
              dist A E ^ 2 * (2 * dot (I - A) (R - A) * cross (R - A) (I - A)) := by
            rw [htN_dot, htP_dot, hRK_w]
        _ = 0 := by rw [← h1t_dot]; ring
    exact (mul_eq_zero.mp hcross_NP_KP).resolve_right (mul_pos hIA_dot_pos hRA_dot_pos).ne'
  exact ⟨hL_onLine, hL_perp, hIK, hIS, hSD_ne, hIN_lt, hPK_ne, hPNK_col, hNA_eq, hIA_sq⟩

private lemma step1_pls {A B C I D E F R P : Plane}
    (hinc : incircleData A B C I D E F)
    (hAB_AC : dist A B ≠ dist A C)
    (hR_dist : dist I R = dist I D) (hRD : R ≠ D) (hR_perp : dot (R - D) (F - E) = 0)
    (hP_dist : dist I P = dist I D) (hPR : P ≠ R) (hARP : onLine A R P) :
    let _K := (2 : ℝ) • I - D
    let N := (1 / 2 : ℝ) • (E + F)
    let L := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
    let S := D + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D)
    cross (P - L) (S - L) = 0 ∧ S ≠ P := by
  obtain ⟨_, _, hIK, hIS, hSD_ne, hIN_lt, hPK_ne, hPNK_col, hNA_eq, hIA_sq⟩ :=
    step1_pnk hinc hAB_AC hR_dist hRD hR_perp hP_dist hPR hARP
  have hr_pos : 0 < dist I D := hinc.2.2.2.2.2.2.2.2.1
  have hDI_IA_ne : dot (D - I) (I - A) ≠ 0 := dot_DI_IA_ne_zero hinc
  have hDI_IA_cross : cross (D - I) (I - A) ≠ 0 := cross_DI_IA_ne_zero hinc hAB_AC
  have hIA_ne : I - A ≠ 0 := by
    intro h0
    have : dot (I - A) (I - A) = 0 := by rw [h0]; simp [dot]
    rw [hIA_sq] at this
    nlinarith [sq_pos_of_pos hr_pos, sq_nonneg (dist A E)]
  have hIA_dot_pos : 0 < dot (I - A) (I - A) := dot_self_pos_of_ne_zero hIA_ne
  set K : Plane := (2 : ℝ) • I - D
  set N : Plane := (1 / 2 : ℝ) • (E + F)
  set L : Plane := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
  set S : Plane := D + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D)
  have hND_ne : N - D ≠ 0 := by
    intro h0
    have : N = D := sub_eq_zero.mp h0
    rw [this] at hIN_lt
    exact lt_irrefl _ hIN_lt
  set d : Plane := D - I
  set n : Plane := N - I
  have hd_sq : dot d d = dist I D ^ 2 := by
    dsimp only [d]; rw [← dist_sq_eq_dot, dist_comm D I]
  have hn_sq : dot n n = dist I N ^ 2 := by
    dsimp only [n]; rw [← dist_sq_eq_dot, dist_comm N I]
  have hd_n_lt : dot n n < dot d d := by
    rw [hn_sq, hd_sq]
    exact (sq_lt_sq₀ dist_nonneg hr_pos.le).mpr hIN_lt
  have hdn_pos : 0 < dot (d + n) (d + n) := by
    apply dot_self_pos_of_ne_zero
    intro h0
    have : n = -d := eq_neg_of_add_eq_zero_right h0
    rw [this] at hd_n_lt
    have : dot (-d) (-d) = dot d d := by simp only [dot, PiLp.neg_apply]; ring
    linarith
  have hdmn_pos : 0 < dot (d - n) (d - n) := dot_self_pos_of_ne_zero (by
    intro h0; exact hND_ne (by dsimp only [d, n] at h0; rw [sub_eq_zero] at h0; exact sub_eq_zero.mpr (by
      have : N - I = D - I := h0.symm
      exact sub_left_inj.mp this)))
  have hL_polar : dot (L - I) n = dot d d := by
    have hLI : L - I = (-dot (I - A) (I - A) / dot d (I - A)) • d := by
      dsimp only [L, d]; module
    have hn_w : n = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by
      dsimp only [n]
      calc
        N - I = (N - A) - (I - A) := by module
        _ = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by rw [hNA_eq]; module
    rw [hLI, hn_w, dot_smul_left, dot_smul_right]
    have h1 : (dist A E ^ 2 / dot (I - A) (I - A) - 1) * dot (I - A) (I - A) = -dot d d := by
      rw [sub_mul, div_mul_cancel₀ _ hIA_dot_pos.ne', one_mul, hIA_sq, hd_sq]; ring
    calc
      (-dot (I - A) (I - A) / dot d (I - A)) *
          ((dist A E ^ 2 / dot (I - A) (I - A) - 1) * dot d (I - A))
          = -((dist A E ^ 2 / dot (I - A) (I - A) - 1) * dot (I - A) (I - A)) *
              (dot d (I - A) / dot d (I - A)) := by ring
      _ = -(-dot d d) * 1 := by rw [h1, div_self hDI_IA_ne]
      _ = dot d d := by ring
  set αL : ℝ := -dot (I - A) (I - A) / dot d (I - A)
  have hαL_dn : αL * dot d n = dot d d := by
    have hLI : L - I = αL • d := by dsimp only [αL, L, d]; module
    rw [hLI, dot_smul_left] at hL_polar
    exact hL_polar
  -- Express P - I in terms of d and n: P, N, K collinear with K - I = -d, P ≠ K
  have hK_N_ne : K - N ≠ 0 := by
    intro h0
    have : K = N := sub_eq_zero.mp h0
    rw [← this] at hIN_lt
    rw [hIK] at hIN_lt
    exact lt_irrefl _ hIN_lt
  have hP_N_eq : ∃ μP : ℝ, P - I = (1 - μP) • n - μP • d ∧
      μP * dot (d + n) (d + n) = dot n n - dot d d := by
    obtain ⟨μP, hμP⟩ := (onLine_iff_cross (X := N) (Y := K) (Z := P) (sub_ne_zero.mp hK_N_ne).symm).mpr (by
      have h2 : cross (K - N) (P - N) = 0 := by
        have hPN : P - N = -(N - P) := by module
        have hKN : K - N = (K - P) - (N - P) := by module
        rw [hPN, hKN]
        simp only [cross, PiLp.sub_apply, PiLp.neg_apply] at hPNK_col ⊢; linarith
      exact h2)
    refine ⟨μP, ?_, ?_⟩
    · have hKI : K - I = -d := by dsimp only [K, d]; module
      calc
        P - I = ((1 - μP) • N + μP • K) - I := by rw [hμP]
        _ = (1 - μP) • (N - I) + μP • (K - I) := by module
        _ = (1 - μP) • n - μP • d := by rw [hKI]; module
    · have hP_sq : dot ((1 - μP) • n - μP • d) ((1 - μP) • n - μP • d) = dot d d := by
        have : (1 - μP) • n - μP • d = P - I := by
          have hKI : K - I = -d := by dsimp only [K, d]; module
          calc
            (1 - μP) • n - μP • d = (1 - μP) • (N - I) + μP • (K - I) := by rw [hKI]; module
            _ = ((1 - μP) • N + μP • K) - I := by module
            _ = P - I := by rw [hμP]
        rw [this, ← dist_sq_eq_dot, dist_comm P I, hP_dist, ← hd_sq]
      have hμP_ne1 : μP ≠ 1 := by
        intro h1
        apply hPK_ne
        rw [hμP, h1]; module
      have hexp :
          (1 - μP) * ((1 - μP) * dot n n - 2 * μP * dot d n - (1 + μP) * dot d d) = 0 := by
        have h1 : dot ((1 - μP) • n - μP • d) ((1 - μP) • n - μP • d) =
            (1 - μP) ^ 2 * dot n n - 2 * μP * (1 - μP) * dot d n + μP ^ 2 * dot d d := by
          simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have h2 := (mul_eq_zero.mp hexp).resolve_left (sub_ne_zero.mpr (Ne.symm hμP_ne1))
      have hdn_exp : dot (d + n) (d + n) = dot d d + 2 * dot d n + dot n n := by
        simp only [dot, PiLp.add_apply]; ring
      rw [hdn_exp]
      linarith
  obtain ⟨μP, hPI_eq, hμP_eq⟩ := hP_N_eq
  -- Express S - I in terms of d and n
  set μS : ℝ := (dot n n - dot d d) / dot (d - n) (d - n)
  have hμS_eq : μS * dot (d - n) (d - n) = dot n n - dot d d :=
    div_mul_cancel₀ _ hdmn_pos.ne'
  have hSI_eq : S - I = (1 - μS) • n + μS • d := by
    have h1 : (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) = 1 - μS := by
      have h_id1 : I - D = -d := by dsimp only [d]; module
      have h_id2 : N - D = n - d := by dsimp only [d, n]; module
      have h_nd : dot (N - D) (N - D) = dot (d - n) (d - n) := by
        rw [h_id2]; simp only [dot, PiLp.sub_apply]; ring
      have h_num : 2 * dot (I - D) (N - D) = 2 * dot d d - 2 * dot d n := by
        rw [h_id1, h_id2]; simp only [dot, PiLp.neg_apply, PiLp.sub_apply]; ring
      have h_dn_exp : dot (d - n) (d - n) = dot d d - 2 * dot d n + dot n n := by
        simp only [dot, PiLp.sub_apply]; ring
      dsimp only [μS]
      rw [h_nd, h_num]
      field_simp [hdmn_pos.ne']
      linarith
    calc
      S - I = (D - I) + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D) := by
        dsimp only [S]; module
      _ = d + (1 - μS) • (n - d) := by
        rw [h1]; dsimp only [d, n]; module
      _ = (1 - μS) • n + μS • d := by module
  have hPLS_col : cross (P - L) (S - L) = 0 := by
    have hLI : L - I = αL • d := by dsimp only [αL, L, d]; module
    have hPL : P - L = (1 - μP) • n - (μP + αL) • d := by
      calc
        P - L = (P - I) - (L - I) := by module
        _ = (1 - μP) • n - (μP + αL) • d := by rw [hPI_eq, hLI]; module
    have hSL : S - L = (1 - μS) • n + (μS - αL) • d := by
      calc
        S - L = (S - I) - (L - I) := by module
        _ = (1 - μS) • n + (μS - αL) • d := by rw [hSI_eq, hLI]; module
    have hcross_PL_SL :
        cross (P - L) (S - L) =
          ((1 - μP) * (μS - αL) + (1 - μS) * (μP + αL)) * cross n d := by
      rw [hPL, hSL]
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdet0 : ((1 - μP) * (μS - αL) + (1 - μS) * (μP + αL)) *
        (dot (d + n) (d + n) * dot (d - n) (d - n)) = 0 := by
      have hdn_exp : dot (d + n) (d + n) = dot d d + 2 * dot d n + dot n n := by
        simp only [dot, PiLp.add_apply]; ring
      have hdmn_exp : dot (d - n) (d - n) = dot d d - 2 * dot d n + dot n n := by
        simp only [dot, PiLp.sub_apply]; ring
      have h1 : (1 - μP) * dot (d + n) (d + n) = 2 * (dot d d + dot d n) := by linarith
      have h2 : (1 - μS) * dot (d - n) (d - n) = 2 * (dot d d - dot d n) := by linarith
      have h3 : (μS - αL) * dot (d - n) (d - n) =
          (dot n n - dot d d) - αL * (dot d d - 2 * dot d n + dot n n) := by
        rw [sub_mul, hμS_eq, hdmn_exp]
      have h4 : (μP + αL) * dot (d + n) (d + n) =
          (dot n n - dot d d) + αL * (dot d d + 2 * dot d n + dot n n) := by
        rw [add_mul, hμP_eq, hdn_exp]
      calc
        ((1 - μP) * (μS - αL) + (1 - μS) * (μP + αL)) *
            (dot (d + n) (d + n) * dot (d - n) (d - n))
            = ((1 - μP) * dot (d + n) (d + n)) * ((μS - αL) * dot (d - n) (d - n)) +
                ((1 - μS) * dot (d - n) (d - n)) * ((μP + αL) * dot (d + n) (d + n)) := by ring
        _ = 2 * (dot d d + dot d n) *
              ((dot n n - dot d d) - αL * (dot d d - 2 * dot d n + dot n n)) +
              2 * (dot d d - dot d n) *
                ((dot n n - dot d d) + αL * (dot d d + 2 * dot d n + dot n n)) := by
            rw [h1, h2, h3, h4]
        _ = 4 * (dot n n - dot d d) * (dot d d - αL * dot d n) := by ring
        _ = 0 := by rw [hαL_dn, sub_self, mul_zero]
    have hdet : (1 - μP) * (μS - αL) + (1 - μS) * (μP + αL) = 0 :=
      (mul_eq_zero.mp hdet0).resolve_right (mul_pos hdn_pos hdmn_pos).ne'
    rw [hcross_PL_SL, hdet, zero_mul]
  have hSP_ne : S ≠ P := by
    intro hSP
    have h_eq : (μS - μP) • n = (μP + μS) • d := by
      have h1 : S - I = P - I := by rw [hSP]
      rw [hSI_eq, hPI_eq] at h1
      calc
        (μS - μP) • n = ((1 - μP) • n - μP • d) - ((1 - μS) • n + μS • d) +
            (μP + μS) • d := by module
        _ = (μP + μS) • d := by rw [← h1, sub_self, zero_add]
    have hd_ne : d ≠ 0 := by
      intro h0
      have hdd : dot d d = 0 := by rw [h0]; simp [dot]
      have hr2 : 0 < dist I D ^ 2 := sq_pos_of_pos hr_pos
      linarith [hd_sq, hdd, hr2]
    by_cases hμ : μS - μP = 0
    · rw [hμ, zero_smul] at h_eq
      have hsum0 : μP + μS = 0 := by
        have := (smul_eq_zero.mp h_eq.symm).resolve_right hd_ne
        linarith
      have hμS0 : μS = 0 := by linarith
      rw [hμS0, zero_mul] at hμS_eq
      linarith
    · have hcross_dn : cross d n = 0 := by
        have h1 : (μS - μP) * cross d n = 0 := by
          rw [← cross_smul_right, h_eq, cross_smul_right, cross_self, mul_zero]
        exact (mul_eq_zero.mp h1).resolve_left hμ
      have hn_w : n = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by
        have hNI : N - I = (N - A) - (I - A) := by abel
        rw [show n = N - I from rfl, hNI, hNA_eq, sub_smul, one_smul]
      have h_ne0 : dist A E ^ 2 / dot (I - A) (I - A) - 1 ≠ 0 := by
        intro h0
        have hn0 : n = 0 := by rw [hn_w, h0, zero_smul]
        have hnn0 : dot n n = 0 := by rw [hn0]; simp [dot]
        have h1 : (dist A E ^ 2 / dot (I - A) (I - A) - 1) * dot (I - A) (I - A) = -dot d d := by
          rw [sub_mul, div_mul_cancel₀ _ hIA_dot_pos.ne', one_mul, hIA_sq, hd_sq]; ring
        rw [h0, zero_mul] at h1
        have hr2 : 0 < dist I D ^ 2 := sq_pos_of_pos hr_pos
        linarith [hd_sq, h1, hr2]
      rw [hn_w, cross_smul_right] at hcross_dn
      exact hDI_IA_cross ((mul_eq_zero.mp hcross_dn).resolve_left h_ne0)
  exact ⟨hPLS_col, hSP_ne⟩

private lemma sameDirAngle_neg_left {u₁ v₁ u₂ v₂ : Plane} :
    sameDirAngle (-u₁) v₁ u₂ v₂ ↔ sameDirAngle u₁ v₁ u₂ v₂ := by
  have h1 : (-u₁ : Plane) = (-1 : ℝ) • u₁ := by simp
  rw [h1, sameDirAngle_smul_left (by norm_num)]

private lemma sameDirAngle_neg_right {u₁ v₁ u₂ v₂ : Plane} :
    sameDirAngle u₁ (-v₁) u₂ v₂ ↔ sameDirAngle u₁ v₁ u₂ v₂ := by
  have h1 : (-v₁ : Plane) = (-1 : ℝ) • v₁ := by simp
  rw [h1, sameDirAngle_smul_right (by norm_num)]

private lemma sameDirAngle_add_swap {u₁ v₁ w₁ u₂ v₂ w₂ : Plane}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h1 : sameDirAngle u₁ v₁ v₂ w₂) (h2 : sameDirAngle v₁ w₁ u₂ v₂) :
    sameDirAngle u₁ w₁ u₂ w₂ := by
  have h1d : dot v₁ v₁ * dot u₁ w₁ = dot u₁ v₁ * dot v₁ w₁ - cross u₁ v₁ * cross v₁ w₁ := by
    simp only [dot, cross]; ring
  have h1c : dot v₁ v₁ * cross u₁ w₁ = dot u₁ v₁ * cross v₁ w₁ + cross u₁ v₁ * dot v₁ w₁ := by
    simp only [dot, cross]; ring
  have h2d : dot v₂ v₂ * dot u₂ w₂ = dot u₂ v₂ * dot v₂ w₂ - cross u₂ v₂ * cross v₂ w₂ := by
    simp only [dot, cross]; ring
  have h2c : dot v₂ v₂ * cross u₂ w₂ = dot u₂ v₂ * cross v₂ w₂ + cross u₂ v₂ * dot v₂ w₂ := by
    simp only [dot, cross]; ring
  have hd1 : dot v₁ v₁ ≠ 0 := (dot_self_pos_of_ne_zero hv₁).ne'
  have hd2 : dot v₂ v₂ ≠ 0 := (dot_self_pos_of_ne_zero hv₂).ne'
  apply mul_left_cancel₀ hd1
  apply mul_left_cancel₀ hd2
  unfold sameDirAngle at h1 h2
  calc
    dot v₂ v₂ * (dot v₁ v₁ * (cross u₁ w₁ * dot u₂ w₂))
        = (dot v₁ v₁ * cross u₁ w₁) * (dot v₂ v₂ * dot u₂ w₂) := by ring
    _ = (dot u₁ v₁ * cross v₁ w₁ + cross u₁ v₁ * dot v₁ w₁) *
          (dot u₂ v₂ * dot v₂ w₂ - cross u₂ v₂ * cross v₂ w₂) := by rw [h1c, h2d]
    _ = (dot u₁ v₁ * dot v₁ w₁ - cross u₁ v₁ * cross v₁ w₁) *
          (dot u₂ v₂ * cross v₂ w₂ + cross u₂ v₂ * dot v₂ w₂) := by
          linear_combination
            (dot v₁ w₁ * dot u₂ v₂ + cross v₁ w₁ * cross u₂ v₂) * h1 +
            (dot u₁ v₁ * dot v₂ w₂ + cross u₁ v₁ * cross v₂ w₂) * h2
    _ = (dot v₁ v₁ * dot u₁ w₁) * (dot v₂ v₂ * cross u₂ w₂) := by rw [h1d, h2c]
    _ = dot v₂ v₂ * (dot v₁ v₁ * (dot u₁ w₁ * cross u₂ w₂)) := by ring

private lemma cross_IBC_ne_zero {A B C I D E F : Plane}
    (hinc : incircleData A B C I D E F) :
    cross (I - B) (C - B) ≠ 0 := by
  rcases hinc with ⟨hnc, ⟨α, β, γ, hα, _, _, hsum, hI⟩, _⟩
  have hIB : I - B = α • (A - B) + γ • (C - B) := by
    rw [hI]
    have h1 : β - 1 = -(α + γ) := by linarith
    calc
      α • A + β • B + γ • C - B = α • A + (β - 1) • B + γ • C := by module
      _ = α • A - (α + γ) • B + γ • C := by rw [h1, neg_smul]; module
      _ = α • (A - B) + γ • (C - B) := by module
  have hcross : cross (I - B) (C - B) = -α * cross (B - A) (C - A) := by
    rw [hIB]
    simp only [cross, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [hcross]
  exact mul_ne_zero (neg_ne_zero.mpr hα.ne') hnc

private lemma step2_q_on_gamma {A B C I D E F R P Q : Plane}
    (hinc : incircleData A B C I D E F)
    (hR_dist : dist I R = dist I D) (hP_dist : dist I P = dist I D)
    (hPR : P ≠ R) (hARP : onLine A R P)
    (hQP : Q ≠ P) (hPCEQ : concyclic P C E Q) (hPBFQ : concyclic P B F Q) :
    dist (circumcenter B C I) Q = dist (circumcenter B C I) B ∧
    P ≠ E ∧ P ≠ F ∧ E ≠ F ∧ F ≠ D ∧ E ≠ D ∧
    dot (B - I) (F - D) = 0 ∧ dot (C - I) (E - D) = 0 := by
  have hinc' := hinc
  rcases hinc with ⟨hnc, _, hBD, hCE, hAF, hDI_perp, hEI_perp, hFI_perp, hr_pos, hDE, hEF⟩
  have hAB_ne : A ≠ B := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hBC_ne : B ≠ C := fun h0 => hnc (by rw [h0]; simp only; ring)
  have hCA_ne : C ≠ A := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hFE_ne : F ≠ E := by
    intro h0
    obtain ⟨tF, htF0, _, htF_eq⟩ := hAF
    obtain ⟨tE, _, _, htE_eq⟩ := hCE
    have h1 : (1 - tF) • A + tF • B = (1 - tE) • C + tE • A := by
      rw [← htF_eq, ← htE_eq, h0]
    have h2 : tF • (B - A) + (tE - 1) • (C - A) = 0 := by
      calc
        tF • (B - A) + (tE - 1) • (C - A) =
            ((1 - tF) • A + tF • B) - ((1 - tE) • C + tE • A) := by module
        _ = 0 := by rw [h1, sub_self]
    have hcross : tF * cross (B - A) (C - A) = 0 := by
      have : cross (tF • (B - A) + (tE - 1) • (C - A)) (C - A) = 0 := by
        rw [h2]; simp [cross]
      have h3 : cross (tF • (B - A) + (tE - 1) • (C - A)) (C - A) =
          tF * cross (B - A) (C - A) := by
        simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h3] at this; exact this
    exact hnc ((mul_eq_zero.mp hcross).resolve_left htF0.ne')
  have hFD_ne : F ≠ D := by
    intro h0
    obtain ⟨tF, htF0, htF1, htF_eq⟩ := hAF
    obtain ⟨tD, htD0, htD1, htD_eq⟩ := hBD
    have h1 : (1 - tF) • A + tF • B = (1 - tD) • B + tD • C := by
      rw [← htF_eq, ← htD_eq, h0]
    have h2 : (1 - tF) • (A - B) - tD • (C - B) = 0 := by
      calc
        (1 - tF) • (A - B) - tD • (C - B) =
            ((1 - tF) • A + tF • B) - ((1 - tD) • B + tD • C) := by module
        _ = 0 := by rw [h1, sub_self]
    have hcross : (1 - tF) * cross (A - B) (C - B) = 0 := by
      have : cross ((1 - tF) • (A - B) - tD • (C - B)) (C - B) = 0 := by
        rw [h2]; simp [cross]
      have h3 : cross ((1 - tF) • (A - B) - tD • (C - B)) (C - B) =
          (1 - tF) * cross (A - B) (C - B) := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h3] at this; exact this
    have hncBAC : cross (A - B) (C - B) ≠ 0 := by
      have : cross (A - B) (C - B) = -cross (B - A) (C - A) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [this]; exact neg_ne_zero.mpr hnc
    exact hncBAC ((mul_eq_zero.mp hcross).resolve_left (sub_pos.mpr htF1).ne')
  have hED_ne : E ≠ D := by
    intro h0
    obtain ⟨tE, htE0, htE1, htE_eq⟩ := hCE
    obtain ⟨tD, htD0, htD1, htD_eq⟩ := hBD
    have h1 : (1 - tE) • C + tE • A = (1 - tD) • B + tD • C := by
      rw [← htE_eq, ← htD_eq, h0]
    have h2 : tE • (A - C) - (1 - tD) • (B - C) = 0 := by
      calc
        tE • (A - C) - (1 - tD) • (B - C) =
            ((1 - tE) • C + tE • A) - ((1 - tD) • B + tD • C) := by module
        _ = 0 := by rw [h1, sub_self]
    have hcross : tE * cross (A - C) (B - C) = 0 := by
      have : cross (tE • (A - C) - (1 - tD) • (B - C)) (B - C) = 0 := by
        rw [h2]; simp [cross]
      have h3 : cross (tE • (A - C) - (1 - tD) • (B - C)) (B - C) =
          tE * cross (A - C) (B - C) := by
        simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h3] at this; exact this
    have hncACB : cross (A - C) (B - C) ≠ 0 := by
      have : cross (A - C) (B - C) = cross (B - A) (C - A) := by
        simp only [cross, PiLp.sub_apply]; ring
      rw [this]; exact hnc
    exact hncACB ((mul_eq_zero.mp hcross).resolve_left htE0.ne')
  have hEI : dot (E - I) (A - E) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hCE
    have h1 : A - ((1 - t) • C + t • A) = (1 - t) • (A - C) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
  have hFI : dot (F - I) (A - F) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hAF
    have h1 : A - ((1 - t) • A + t • B) = -t • (B - A) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
  have hDI_B : dot (D - I) (B - D) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hBD
    have h1 : B - ((1 - t) • B + t • C) = -t • (C - B) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
  have hFI_B : dot (F - I) (B - F) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hAF
    have h1 : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
  have hDI_C : dot (D - I) (C - D) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hBD
    have h1 : C - ((1 - t) • B + t • C) = (1 - t) • (C - B) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
  have hEI_C : dot (E - I) (C - E) = 0 := by
    obtain ⟨t, _, _, rfl⟩ := hCE
    have h1 : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
    rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
  have hBF_BD := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).1
  have hBI_FD : dot (B - I) (F - D) = 0 := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).2.symm ▸ by
    have : dot (I - B) (D - F) = 0 := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).2
    have h1 : dot (B - I) (F - D) = dot (I - B) (D - F) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hCI_ED : dot (C - I) (E - D) = 0 := by
    have : dot (I - C) (E - D) = 0 := (perp_bisector_of_tangents hDI_C hEI_C hDE).2
    have h1 : dot (C - I) (E - D) = -dot (I - C) (E - D) := by
      simp only [dot, PiLp.sub_apply]; ring
    linarith
  have hPE_ne : P ≠ E := by
    intro hPE
    obtain ⟨t, ht⟩ := hARP
    have hRE : R - E = (1 - t) • (R - A) := by
      have : E - A = t • (R - A) := by rw [← hPE, ht]; module
      calc
        R - E = (R - A) - (E - A) := by module
        _ = (1 - t) • (R - A) := by rw [this]; module
    have h_perp : dot (R - I) (R - I) = dot (E - I) (E - I) := by
      rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm R I, dist_comm E I, hR_dist, hDE]
    have h_orth : dot (E - I) (R - E) = 0 := by
      rw [hRE, dot_smul_right]
      have hEA : E - A = t • (R - A) := by rw [← hPE, ht]; module
      -- actually dot (E - I) (R - A): since E, A, R are collinear and E ≠ A, R - A is a multiple of A - E!
      have hEA_ne : E - A ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hCE hCA_ne).2
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hEA
        exact hEA_ne hEA
      have : R - A = (1 / t) • (E - A) := by
        rw [hEA, smul_smul, one_div_mul_cancel ht0, one_smul]
      rw [this, dot_smul_right, show E - A = (-1 : ℝ) • (A - E) by module,
        dot_smul_right, hEI, mul_zero, mul_zero, mul_zero]
    have h_sq : dot (R - E) (R - E) = 0 := by
      have : R - I = (E - I) + (R - E) := by module
      rw [this] at h_perp
      have hid : dot ((E - I) + (R - E)) ((E - I) + (R - E)) =
          dot (E - I) (E - I) + 2 * dot (E - I) (R - E) + dot (R - E) (R - E) := by
        simp only [dot, PiLp.add_apply]; ring
      linarith
    have hRE_eq : R = E := sub_eq_zero.mp (by
      by_contra hne
      have := dot_self_pos_of_ne_zero hne
      linarith)
    exact hPR (hPE.trans hRE_eq.symm)
  have hPF_ne : P ≠ F := by
    intro hPF
    obtain ⟨t, ht⟩ := hARP
    have hFA_ne : F - A ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hAF hAB_ne).1
    have hFA : F - A = t • (R - A) := by rw [← hPF, ht]; module
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hFA
      exact hFA_ne hFA
    have hRF : R - F = (1 - t) • (R - A) := by
      calc
        R - F = (R - A) - (F - A) := by module
        _ = (1 - t) • (R - A) := by rw [hFA]; module
    have h_perp : dot (R - I) (R - I) = dot (F - I) (F - I) := by
      rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm R I, dist_comm F I, hR_dist, hDE, hEF]
    have h_orth : dot (F - I) (R - F) = 0 := by
      have : R - A = (1 / t) • (F - A) := by
        rw [hFA, smul_smul, one_div_mul_cancel ht0, one_smul]
      rw [hRF, dot_smul_right, this, dot_smul_right, show F - A = (-1 : ℝ) • (A - F) by module,
        dot_smul_right, hFI, mul_zero, mul_zero, mul_zero]
    have h_sq : dot (R - F) (R - F) = 0 := by
      have : R - I = (F - I) + (R - F) := by module
      rw [this] at h_perp
      have hid : dot ((F - I) + (R - F)) ((F - I) + (R - F)) =
          dot (F - I) (F - I) + 2 * dot (F - I) (R - F) + dot (R - F) (R - F) := by
        simp only [dot, PiLp.add_apply]; ring
      linarith
    have hRF_eq : R = F := sub_eq_zero.mp (by
      by_contra hne
      have := dot_self_pos_of_ne_zero hne
      linarith)
    exact hPR (hPF.trans hRF_eq.symm)
  -- Now chase angles for Q on Γ = circumcenter B I C
  obtain ⟨O1, r1, _, hO1P, hO1C, hO1E, hO1Q⟩ := hPCEQ
  obtain ⟨O2, r2, _, hO2P, hO2B, hO2F, hO2Q⟩ := hPBFQ
  have hQ_BF_P : sameDirAngle (Q - B) (Q - P) (F - B) (F - P) := by
    have := sameDirAngle_of_concyclic (O := O2) (X := Q) (Y := F) (Z := B) (W := P)
      (hO2Q.trans hO2F.symm) (hO2B.trans hO2F.symm) (hO2P.trans hO2F.symm)
    exact this
  have hQ_PE_C : sameDirAngle (Q - P) (Q - C) (E - P) (E - C) := by
    have := sameDirAngle_of_concyclic (O := O1) (X := Q) (Y := E) (Z := P) (W := C)
      (hO1Q.trans hO1E.symm) (hO1P.trans hO1E.symm) (hO1C.trans hO1E.symm)
    exact this
  have hTC_F : sameDirAngle (F - B) (F - P) (E - F) (E - P) := by
    have hBF_perp : dot (B - F) (F - I) = 0 := by rw [dot_comm]; exact hFI_B
    have h0 := tangent_chord_sameDirAngle (I := I) (F := F) (E := E) (P := P) (Tvec := B - F)
      hEF.symm (hEF.symm.trans (hDE.symm.trans hP_dist.symm)) hBF_perp
    -- h0 : sameDirAngle (B - F) (P - F) (E - F) (E - P)
    rw [show F - B = -(B - F) by module, show F - P = -(P - F) by module,
      sameDirAngle_neg_left, sameDirAngle_neg_right]
    exact h0
  have hTC_E : sameDirAngle (E - P) (E - C) (F - P) (E - F) := by
    have hCE_perp : dot (C - E) (E - I) = 0 := by rw [dot_comm]; exact hEI_C
    have h0 := tangent_chord_sameDirAngle (I := I) (F := E) (E := F) (P := P) (Tvec := C - E)
      hEF (hDE.symm.trans hP_dist.symm) hCE_perp
    -- h0 : sameDirAngle (C - E) (P - E) (F - E) (F - P)
    have h0' : sameDirAngle (P - E) (C - E) (F - P) (F - E) := by
      unfold sameDirAngle at h0 ⊢
      rw [cross_swap (P - E) (C - E), cross_swap (F - P) (F - E),
        dot_comm (P - E) (C - E), dot_comm (F - P) (F - E)]
      linarith
    rw [show E - P = -(P - E) by module, show E - C = -(C - E) by module,
      sameDirAngle_neg_left, sameDirAngle_neg_right]
    have h1 := sameDirAngle_symm h0'
    have h1' : sameDirAngle (F - P) (-(F - E)) (P - E) (C - E) := sameDirAngle_neg_right.mpr h1
    rw [show -(F - E) = E - F by module] at h1'
    exact sameDirAngle_symm h1'
  have h1 : sameDirAngle (Q - B) (Q - P) (E - F) (E - P) :=
    sameDirAngle_trans (sub_ne_zero.mpr (ne_of_strictlyBetween hAF hAB_ne).2)
      (sub_ne_zero.mpr hPF_ne.symm) hQ_BF_P hTC_F
  have h2 : sameDirAngle (Q - P) (Q - C) (F - P) (E - F) :=
    sameDirAngle_trans (sub_ne_zero.mpr hPE_ne.symm)
      (sub_ne_zero.mpr (ne_of_strictlyBetween hCE hCA_ne).1) hQ_PE_C hTC_E
  have h_sum : sameDirAngle (Q - B) (Q - C) (F - P) (E - P) :=
    sameDirAngle_add_swap (sub_ne_zero.mpr hQP) (sub_ne_zero.mpr hFE_ne.symm) h1 h2
  have h_circ : sameDirAngle (F - P) (E - P) (F - D) (E - D) := by
    have h0 := sameDirAngle_of_concyclic (O := I) (X := P) (Y := D) (Z := F) (W := E)
      hP_dist (hDE.trans hEF).symm hDE.symm
    rw [show F - P = -(P - F) by module, show E - P = -(P - E) by module,
      sameDirAngle_neg_left, sameDirAngle_neg_right]
    have h0' := sameDirAngle_symm h0
    have h0'' : sameDirAngle (-(D - F)) (-(D - E)) (P - F) (P - E) :=
      sameDirAngle_neg_left.mpr (sameDirAngle_neg_right.mpr h0')
    rw [show -(D - F) = F - D by module, show -(D - E) = E - D by module] at h0''
    exact sameDirAngle_symm h0''
  have h_perp : sameDirAngle (F - D) (E - D) (I - B) (I - C) := by
    apply sameDirAngle_of_perp
    · have : dot (F - D) (I - B) = -dot (B - I) (F - D) := by
        simp only [dot, PiLp.sub_apply]; ring
      linarith
    · have : dot (E - D) (I - C) = -dot (C - I) (E - D) := by
        simp only [dot, PiLp.sub_apply]; ring
      linarith
  have h_final : sameDirAngle (Q - B) (Q - C) (I - B) (I - C) :=
    sameDirAngle_trans (sub_ne_zero.mpr hPF_ne.symm) (sub_ne_zero.mpr hPE_ne.symm) h_sum
      (sameDirAngle_trans (sub_ne_zero.mpr hFD_ne) (sub_ne_zero.mpr hED_ne) h_circ h_perp)
  have hncBCI : cross (C - B) (I - B) ≠ 0 := by
    rw [cross_swap]; exact neg_ne_zero.mpr (cross_IBC_ne_zero hinc')
  refine ⟨(dist_circumcenter_eq_iff hncBCI Q).mpr h_final, hPE_ne, hPF_ne, hFE_ne.symm,
    hFD_ne, hED_ne, hBI_FD, hCI_ED⟩

set_option maxHeartbeats 800000 in
private lemma step3_spt_col {A B C I D E F R P Q : Plane}
    (hinc : incircleData A B C I D E F)
    (hAB_AC : dist A B ≠ dist A C)
    (hR_dist : dist I R = dist I D) (hRD : R ≠ D) (hR_perp : dot (R - D) (F - E) = 0)
    (hP_dist : dist I P = dist I D) (hPR : P ≠ R) (hARP : onLine A R P)
    (hQP : Q ≠ P) (hPCEQ : concyclic P C E Q) (hPBFQ : concyclic P B F Q) :
    let L := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
    onLine P Q L := by
  obtain ⟨hL_onLine, hL_perp, hIK, hIS, hSD_ne, hIN_lt, hPK_ne, hPNK_col, hNA_eq, hIA_sq⟩ :=
    step1_pnk hinc hAB_AC hR_dist hRD hR_perp hP_dist hPR hARP
  obtain ⟨hPLS_col, hSP_ne⟩ :=
    step1_pls hinc hAB_AC hR_dist hRD hR_perp hP_dist hPR hARP
  obtain ⟨hOQ_dist, hPE_ne, hPF_ne, hFE_ne, hFD_ne, hED_ne, hBI_FD, hCI_ED⟩ :=
    step2_q_on_gamma hinc hR_dist hP_dist hPR hARP hQP hPCEQ hPBFQ
  have hinc' := hinc
  rcases hinc with ⟨hnc, _, hBD, hCE, hAF, hDI_perp, hEI_perp, hFI_perp, hr_pos, hDE, hEF⟩
  have hAB_ne : A ≠ B := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  have hCA_ne : C ≠ A := fun h0 => hnc (by rw [h0, sub_self]; simp [PiLp.zero_apply])
  set K : Plane := (2 : ℝ) • I - D
  set N : Plane := (1 / 2 : ℝ) • (E + F)
  set L : Plane := I + (-dot (I - A) (I - A) / dot (D - I) (I - A)) • (D - I)
  set S : Plane := D + (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D)
  set OΓ : Plane := circumcenter B C I
  have hncBCI : cross (C - B) (I - B) ≠ 0 := by
    rw [cross_swap]; exact neg_ne_zero.mpr (cross_IBC_ne_zero hinc')
  obtain ⟨hrΓ_pos, hOΓC, hOΓI⟩ := circumcenter_spec hncBCI
  have hPQ_ne : P - Q ≠ 0 := sub_ne_zero.mpr hQP.symm
  have hPQ_dot_pos : 0 < dot (P - Q) (P - Q) := dot_self_pos_of_ne_zero hPQ_ne
  set μT : ℝ := 2 * dot (OΓ - Q) (P - Q) / dot (P - Q) (P - Q)
  set T : Plane := Q + μT • (P - Q)
  have hOT_dist : dist OΓ T = dist OΓ B := by
    have hsq : dist OΓ T ^ 2 = dist OΓ B ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot]
      have hsub : OΓ - T = (OΓ - Q) - μT • (P - Q) := by dsimp only [T]; module
      rw [hsub]
      have hexp : dot ((OΓ - Q) - μT • (P - Q)) ((OΓ - Q) - μT • (P - Q)) =
          dot (OΓ - Q) (OΓ - Q) + μT * (μT * dot (P - Q) (P - Q) - 2 * dot (OΓ - Q) (P - Q)) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hexp]
      have h0 : μT * dot (P - Q) (P - Q) - 2 * dot (OΓ - Q) (P - Q) = 0 := by
        dsimp only [μT]; rw [div_mul_cancel₀ _ hPQ_dot_pos.ne', sub_self]
      rw [h0, mul_zero, add_zero, ← dist_sq_eq_dot, hOQ_dist, dist_sq_eq_dot]
    exact (sq_eq_sq₀ dist_nonneg hrΓ_pos.le).mp hsq
  have hKF_ne : K ≠ F := by
    intro hKF
    have h1 : F - I = -(D - I) := by
      have : K - I = -(D - I) := by dsimp only [K]; module
      rw [← hKF]; exact this
    have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
    have hFI_ba : dot (F - I) (B - A) = 0 := by rw [dot_eq_inner]; exact hFI_perp
    rw [h1, show -(D - I) = (-1 : ℝ) • (D - I) by module, dot_smul_left] at hFI_ba
    have hDI_ba : dot (D - I) (B - A) = 0 := by linarith
    have hDI_ne : D - I ≠ 0 := by
      intro h0
      have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, h0, norm_neg, norm_zero]
      linarith
    have hid : cross (B - A) (C - A) * dot (D - I) (D - I) =
        dot (D - I) (B - A) * cross (D - I) (C - B) -
          cross (D - I) (B - A) * dot (D - I) (C - B) := by
      simp only [dot, cross, PiLp.sub_apply]; ring
    rw [hDI_ba, hDI_cb, zero_mul, mul_zero, sub_zero] at hid
    exact hnc ((mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hDI_ne).ne')
  have hBI_ne : B - I ≠ 0 := by
    intro h0
    have : B = I := sub_eq_zero.mp h0
    rw [this] at hncBCI
    apply hncBCI
    simp [cross]
  have hPD_ne : P ≠ D := by
    intro hPD
    have hDI_IA_cross : cross (D - I) (I - A) ≠ 0 := cross_DI_IA_ne_zero hinc' hAB_AC
    obtain ⟨t, ht⟩ := hARP
    have hDA : D - A = t • (R - A) := by rw [← hPD, ht]; module
    have hRD_ne : R - D ≠ 0 := sub_ne_zero.mpr hRD
    have h1 : (1 - t) • (R - A) = R - D := by
      calc
        (1 - t) • (R - A) = (R - A) - t • (R - A) := by module
        _ = (R - A) - (D - A) := by rw [hDA]
        _ = R - D := by module
    have ht1 : t ≠ 1 := by
      intro h1'
      rw [h1', sub_self, zero_smul] at h1
      exact hRD_ne h1.symm
    have hRA_RD : R - A = (1 / (1 - t)) • (R - D) := by
      rw [← h1, smul_smul, one_div_mul_cancel (sub_ne_zero.mpr (Ne.symm ht1)), one_smul]
    have hDA_RD : D - A = (t / (1 - t)) • (R - D) := by
      rw [hDA, hRA_RD, smul_smul]; ring_nf
    have hIA_FE : dot (I - A) (F - E) = 0 := by
      have hEI : dot (E - I) (A - E) = 0 := by
        obtain ⟨s, _, _, rfl⟩ := hCE
        have h1 : A - ((1 - s) • C + s • A) = (1 - s) • (A - C) := by module
        rw [h1, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
      have hFI : dot (F - I) (A - F) = 0 := by
        obtain ⟨s, _, _, rfl⟩ := hAF
        have h1 : A - ((1 - s) • A + s • B) = -s • (B - A) := by module
        rw [h1, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
      exact (perp_bisector_of_tangents hEI hFI hEF).2
    have hFE_ne' : F - E ≠ 0 := sub_ne_zero.mpr hFE_ne.symm
    have hDA_FE : dot (D - A) (F - E) = 0 := by
      rw [hDA_RD, dot_smul_left, hR_perp, mul_zero]
    have hcross_DA_IA : cross (D - A) (I - A) = 0 := by
      have hid : cross (D - A) (I - A) * dot (F - E) (F - E) =
          cross (D - A) (F - E) * dot (I - A) (F - E) -
            dot (D - A) (F - E) * cross (I - A) (F - E) := by
        simp only [dot, cross]; ring
      rw [hIA_FE, hDA_FE, mul_zero, zero_mul, sub_zero] at hid
      exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hFE_ne').ne'
    apply hDI_IA_cross
    simp only [cross, PiLp.sub_apply] at hcross_DA_IA ⊢
    linarith
  have hTI_PK_cross : cross (T - I) (P - K) = 0 := by
    have hPK_ne' : K - P ≠ 0 := sub_ne_zero.mpr hPK_ne.symm
    have hBI_PK : sameDirAngle (B - I) (T - I) (B - I) (K - P) := by
      by_cases hQB : Q = B
      · have hPCEB : concyclic P C E B := hQB ▸ hPCEQ
        obtain ⟨O1, r1, _, hO1P, hO1C, hO1E, hO1B⟩ := hPCEB
        have hBC_BP : sameDirAngle (B - C) (B - P) (E - C) (E - P) := by
          have := sameDirAngle_of_concyclic (O := O1) (X := B) (Y := E) (Z := C) (W := P)
            (hO1B.trans hO1E.symm) (hO1C.trans hO1E.symm) (hO1P.trans hO1E.symm)
          exact this
        have hEC_EP : sameDirAngle (E - C) (E - P) (D - E) (D - P) := by
          have hCE_perp : dot (C - E) (E - I) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hCE
            have : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
            rw [this, dot_smul_left, dot_comm, dot_eq_inner, hEI_perp, mul_zero]
          have h0 := tangent_chord_sameDirAngle (I := I) (F := E) (E := D) (P := P) (Tvec := C - E)
            hDE.symm (hDE.symm.trans hP_dist.symm) hCE_perp
          -- h0 : sameDirAngle (C - E) (P - E) (D - E) (D - P)
          rw [show E - C = -(C - E) by module, show E - P = -(P - E) by module,
            sameDirAngle_neg_left, sameDirAngle_neg_right]
          exact h0
        have hBP_DP : sameDirAngle (B - C) (B - P) (D - E) (D - P) :=
          sameDirAngle_trans (sub_ne_zero.mpr (ne_of_strictlyBetween hCE hCA_ne).1)
            (sub_ne_zero.mpr hPE_ne.symm) hBC_BP hEC_EP
        have hBC_IT : sameDirAngle (B - C) (B - P) (I - C) (I - T) := by
          by_cases hTB : T = B
          · have h_perp : dot (P - B) (B - OΓ) = 0 := by
              have hμ0 : μT = 0 := by
                have h1 : μT • (P - Q) = 0 := by
                  have : T - Q = 0 := by rw [hTB, hQB, sub_self]
                  dsimp only [T] at this
                  simpa [add_sub_cancel_left] using this
                exact (smul_eq_zero.mp h1).resolve_right hPQ_ne
              have h2 : dot (OΓ - Q) (P - Q) = 0 := by
                dsimp only [μT] at hμ0
                have := (div_eq_zero_iff.mp hμ0).resolve_right hPQ_dot_pos.ne'
                linarith
              rw [hQB] at h2
              have : dot (P - B) (B - OΓ) = -dot (OΓ - B) (P - B) := by
                simp only [dot, PiLp.sub_apply]; ring
              linarith
            have h0 := tangent_chord_sameDirAngle (I := OΓ) (F := B) (E := I) (P := C)
              (Tvec := P - B) hOΓI.symm hOΓC.symm h_perp
            -- h0 : sameDirAngle (P - B) (C - B) (I - B) (I - C)
            have h0' : sameDirAngle (B - C) (B - P) (I - C) (I - B) := by
              unfold sameDirAngle at h0 ⊢
              rw [show B - C = -(C - B) by module, show B - P = -(P - B) by module]
              simp only [cross, dot, PiLp.neg_apply, PiLp.sub_apply] at h0 ⊢
              linarith
            rw [hTB]; exact h0'
          · have hBT_BP : T - B = μT • (P - B) := by
              have : T - Q = μT • (P - Q) := by dsimp only [T]; module
              rwa [hQB] at this
            have hμT_ne : μT ≠ 0 := by
              intro h0
              apply hTB
              rw [h0, zero_smul] at hBT_BP
              exact sub_eq_zero.mp hBT_BP
            have h0 := sameDirAngle_of_concyclic (O := OΓ) (X := B) (Y := I) (Z := C) (W := T)
              hOΓI.symm (hOΓC.trans hOΓI.symm) (hOT_dist.trans hOΓI.symm)
            -- h0 : sameDirAngle (B - C) (B - T) (I - C) (I - T)
            have hBT' : B - T = μT • (B - P) := by
              rw [← neg_sub T B, hBT_BP]; module
            rw [hBT', sameDirAngle_smul_right hμT_ne] at h0
            exact h0
        have hDP_KP : sameDirAngle (D - E) (D - P) (I - C) (K - P) := by
          apply sameDirAngle_of_perp
          · have : dot (D - E) (I - C) = dot (C - I) (E - D) := by
              simp only [dot, PiLp.sub_apply]; ring
            linarith
          · have h1 : D - P = (I - P) - (I - D) := by module
            have h2 : K - P = (I - P) + (I - D) := by dsimp only [K]; module
            rw [h1, h2]
            have hid : dot ((I - P) - (I - D)) ((I - P) + (I - D)) =
                dot (I - P) (I - P) - dot (I - D) (I - D) := by
              simp only [dot, PiLp.sub_apply, PiLp.add_apply]; ring
            have h_eq : dot (I - P) (I - P) = dot (I - D) (I - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hP_dist]
            linarith
        have hBC_ne : B - C ≠ 0 := fun h0 => hnc (by
          have : C = B := (sub_eq_zero.mp h0).symm
          rw [this]; simp only; ring)
        have hBP_ne : B - P ≠ 0 := by
          rw [← hQB]; exact sub_ne_zero.mpr hQP
        have hIC_IT : sameDirAngle (I - C) (I - T) (I - C) (K - P) :=
          sameDirAngle_trans hBC_ne hBP_ne (sameDirAngle_symm hBC_IT)
            (sameDirAngle_trans (sub_ne_zero.mpr hED_ne.symm) (sub_ne_zero.mpr hPD_ne.symm)
              hBP_DP hDP_KP)
        have hIC_ne : I - C ≠ 0 := by
          intro h0
          have : I = C := sub_eq_zero.mp h0
          rw [this] at hncBCI
          exact hncBCI (cross_self _)
        have hcross_IT_KP : cross (I - T) (K - P) = 0 :=
          cross_of_sameDirAngle hIC_ne hIC_IT
        unfold sameDirAngle
        have hid : cross (B - I) (T - I) * dot (B - I) (K - P) -
            dot (B - I) (T - I) * cross (B - I) (K - P) =
            -(cross (T - I) (K - P) * dot (B - I) (B - I)) := by
          simp only [dot, cross, PiLp.sub_apply]; ring
        have hcross_TI_KP : cross (T - I) (K - P) = 0 := by
          simp only [cross, PiLp.sub_apply] at hcross_IT_KP ⊢; linarith
        rw [hcross_TI_KP, zero_mul, neg_zero] at hid
        linarith
      · have hQB_ne : B - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hQB)
        have h1 : sameDirAngle (B - Q) (P - Q) (B - I) (T - I) := by
          by_cases hTQ : T = Q
          · have h_perp : dot (P - Q) (Q - OΓ) = 0 := by
              have hμ0 : μT = 0 := by
                have h1 : μT • (P - Q) = 0 := by
                  have : T - Q = 0 := sub_eq_zero.mpr hTQ
                  dsimp only [T] at this
                  simpa [add_sub_cancel_left] using this
                exact (smul_eq_zero.mp h1).resolve_right hPQ_ne
              dsimp only [μT] at hμ0
              have := (div_eq_zero_iff.mp hμ0).resolve_right hPQ_dot_pos.ne'
              have : dot (P - Q) (Q - OΓ) = -dot (OΓ - Q) (P - Q) := by
                simp only [dot, PiLp.sub_apply]; ring
              linarith
            have h0 := tangent_chord_sameDirAngle (I := OΓ) (F := Q) (E := I) (P := B)
              (Tvec := P - Q) (hOQ_dist.trans hOΓI.symm) hOQ_dist h_perp
            -- h0 : sameDirAngle (P - Q) (B - Q) (I - Q) (I - B)
            unfold sameDirAngle at h0 ⊢
            rw [hTQ]
            simp only [dot, cross, PiLp.sub_apply] at h0 ⊢
            linarith
          · have hTQ_eq : T - Q = μT • (P - Q) := by dsimp only [T]; module
            have hμT_ne : μT ≠ 0 := by
              intro h0
              apply hTQ
              rw [h0, zero_smul] at hTQ_eq
              exact sub_eq_zero.mp hTQ_eq
            have h0 := sameDirAngle_of_concyclic (O := OΓ) (X := Q) (Y := I) (Z := B) (W := T)
              (hOQ_dist.trans hOΓI.symm) hOΓI.symm (hOT_dist.trans hOΓI.symm)
            -- h0 : sameDirAngle (Q - B) (Q - T) (I - B) (I - T)
            have hQT' : Q - T = (-μT) • (P - Q) := by
              rw [← neg_sub T Q, hTQ_eq]; module
            rw [show Q - B = -(B - Q) by module, hQT', sameDirAngle_neg_left,
              sameDirAngle_smul_right (neg_ne_zero.mpr hμT_ne)] at h0
            unfold sameDirAngle at h0 ⊢
            simp only [dot, cross, PiLp.sub_apply] at h0 ⊢
            linarith
        obtain ⟨O2, r2, _, hO2P, hO2B, hO2F, hO2Q⟩ := hPBFQ
        have h2 : sameDirAngle (B - Q) (P - Q) (B - F) (P - F) := by
          have h0 := sameDirAngle_of_concyclic (O := O2) (X := Q) (Y := F) (Z := B) (W := P)
            (hO2Q.trans hO2F.symm) (hO2B.trans hO2F.symm) (hO2P.trans hO2F.symm)
          -- h0 : sameDirAngle (Q - B) (Q - P) (F - B) (F - P)
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢
          linarith
        have h3 : sameDirAngle (B - F) (P - F) (K - F) (K - P) := by
          have hBF_perp : dot (B - F) (F - I) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hAF
            have : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
            rw [this, dot_smul_left, dot_comm, dot_eq_inner, hFI_perp, mul_zero]
          have h0 := tangent_chord_sameDirAngle (I := I) (F := F) (E := K) (P := P) (Tvec := B - F)
            (hEF.symm.trans (hDE.symm.trans hIK.symm))
            (hEF.symm.trans (hDE.symm.trans hP_dist.symm)) hBF_perp
          -- h0 : sameDirAngle (B - F) (P - F) (K - F) (K - P)
          exact h0
        have h4 : sameDirAngle (K - F) (K - P) (B - I) (K - P) := by
          have hKF_FD : dot (K - F) (F - D) = 0 := by
            have h1 : K - F = (I - F) + (I - D) := by dsimp only [K]; module
            have h2 : F - D = (I - D) - (I - F) := by module
            rw [h1, h2]
            have hid : dot ((I - F) + (I - D)) ((I - D) - (I - F)) =
                dot (I - D) (I - D) - dot (I - F) (I - F) := by
              simp only [dot, PiLp.add_apply, PiLp.sub_apply]; ring
            rw [hid, ← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE, hEF, sub_self]
          have hcross_KF_BI : cross (K - F) (B - I) = 0 := by
            have hFD_ne : F - D ≠ 0 := sub_ne_zero.mpr hFD_ne
            have hid : cross (K - F) (B - I) * dot (F - D) (F - D) =
                cross (K - F) (F - D) * dot (B - I) (F - D) -
                  dot (K - F) (F - D) * cross (B - I) (F - D) := by
              simp only [dot, cross]; ring
            rw [hBI_FD, hKF_FD, mul_zero, zero_mul, sub_zero] at hid
            exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hFD_ne).ne'
          unfold sameDirAngle
          have hid : cross (K - F) (K - P) * dot (B - I) (K - P) -
              dot (K - F) (K - P) * cross (B - I) (K - P) =
              cross (K - F) (B - I) * dot (K - P) (K - P) := by
            simp only [dot, cross]; ring
          rw [hcross_KF_BI, zero_mul] at hid
          linarith
        have hBF_ne : B - F ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hAF hAB_ne).2.symm
        have hPF_ne' : P - F ≠ 0 := sub_ne_zero.mpr hPF_ne
        have hKF_ne' : K - F ≠ 0 := sub_ne_zero.mpr hKF_ne
        exact sameDirAngle_trans hBF_ne hPF_ne' (sameDirAngle_trans hQB_ne hPQ_ne (sameDirAngle_symm h1) h2)
          (sameDirAngle_trans hKF_ne' hPK_ne' h3 h4)
    unfold sameDirAngle at hBI_PK
    have hid : cross (T - I) (P - K) * dot (B - I) (B - I) =
        cross (B - I) (T - I) * dot (B - I) (K - P) -
          dot (B - I) (T - I) * cross (B - I) (K - P) := by
      simp only [dot, cross, PiLp.sub_apply]; ring
    rw [hBI_PK, sub_self] at hid
    exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hBI_ne).ne'
  -- Step 3: M, E', F' radical axis
  set M : Plane := (1 / 2 : ℝ) • (D + N)
  set E' : Plane := (1 / 2 : ℝ) • (D + F)
  set F' : Plane := (1 / 2 : ℝ) • (D + E)
  have hM_rad : dist I M ^ 2 - dist I D ^ 2 = dist OΓ M ^ 2 - dist OΓ B ^ 2 := by
    have hE'_rad : dist I E' ^ 2 - dist I D ^ 2 = dist OΓ E' ^ 2 - dist OΓ B ^ 2 := by
      have h1 : dist I E' ^ 2 - dist I D ^ 2 = -dist D E' ^ 2 := by
        rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
        have hIF_eq : dot (I - F) (I - F) = dot (I - D) (I - D) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE, hEF]
        have h_id : dot (I - E') (I - E') - dot (I - D) (I - D) + dot (D - E') (D - E') =
            (1 / 2 : ℝ) * (dot (I - F) (I - F) - dot (I - D) (I - D)) := by
          dsimp only [E']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have h2 : dist OΓ E' ^ 2 - dist OΓ B ^ 2 = dot (B - E') (I - E') := by
        have hBI_E' : cross (I - B) (E' - B) = 0 := by
          have hDI_B : dot (D - I) (B - D) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hBD
            have : B - ((1 - t) • B + t • C) = -t • (C - B) := by module
            rw [this, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
          have hFI_B : dot (F - I) (B - F) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hAF
            have : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
            rw [this, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
          have hBF_BD := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).1
          have h1' : dot (B - E') (F - D) = 0 := by
            have hBF_eq : dot (B - F) (B - F) = dot (B - D) (B - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hBF_BD]
            have hid : 2 * dot (B - E') (F - D) = dot (B - D) (B - D) - dot (B - F) (B - F) := by
              dsimp only [E']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have h2' : dot (I - E') (F - D) = 0 := by
            have hIF_eq : dot (I - F) (I - F) = dot (I - D) (I - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE, hEF]
            have hid : 2 * dot (I - E') (F - D) = dot (I - D) (I - D) - dot (I - F) (I - F) := by
              dsimp only [E']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have hFD_ne' : F - D ≠ 0 := sub_ne_zero.mpr hFD_ne
          have hid : cross (I - B) (E' - B) * dot (F - D) (F - D) =
              cross (I - B) (F - D) * dot (E' - B) (F - D) -
                dot (I - B) (F - D) * cross (E' - B) (F - D) := by
            simp only [dot, cross]; ring
          have hEB_FD : dot (E' - B) (F - D) = 0 := by
            simp only [dot, PiLp.sub_apply] at h1' ⊢; linarith
          have hIB_FD : dot (I - B) (F - D) = 0 := by
            simp only [dot, PiLp.sub_apply] at hBI_FD ⊢; linarith
          rw [hEB_FD, hIB_FD, zero_mul, mul_zero, sub_zero] at hid
          exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hFD_ne').ne'
        obtain ⟨t, ht⟩ := (onLine_iff_cross (X := B) (Y := I) (Z := E') (sub_ne_zero.mp hBI_ne)).mpr hBI_E'
        have hOI_OB : dot (OΓ - I) (OΓ - I) = dot (OΓ - B) (OΓ - B) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hOΓI]
        rw [dist_sq_eq_dot, dist_sq_eq_dot, ht]
        have hid : dot (OΓ - ((1 - t) • B + t • I)) (OΓ - ((1 - t) • B + t • I)) -
            dot (OΓ - B) (OΓ - B) -
            dot (B - ((1 - t) • B + t • I)) (I - ((1 - t) • B + t • I)) =
            t * (dot (OΓ - I) (OΓ - I) - dot (OΓ - B) (OΓ - B)) := by
          simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hOI_OB, sub_self, mul_zero] at hid
        linarith
      have h3 : dot (B - E') (I - E') = -dist D E' ^ 2 := by
        have hDI_B : dot (D - I) (B - D) = 0 := by
          obtain ⟨t, _, _, rfl⟩ := hBD
          have : B - ((1 - t) • B + t • C) = -t • (C - B) := by module
          rw [this, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
        have hED_BI : dot (E' - D) (B - I) = 0 := by
          have : E' - D = (1 / 2 : ℝ) • (F - D) := by dsimp only [E']; module
          rw [this, dot_smul_left, dot_comm, hBI_FD, mul_zero]
        have hBI_E' : cross (B - E') (I - E') = 0 := by
          have h1' : dot (B - E') (F - D) = 0 := by
            have hFI_B : dot (F - I) (B - F) = 0 := by
              obtain ⟨t, _, _, rfl⟩ := hAF
              have : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
              rw [this, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
            have hBF_BD := (perp_bisector_of_tangents hFI_B hDI_B (hEF.symm.trans hDE.symm)).1
            have hBF_eq : dot (B - F) (B - F) = dot (B - D) (B - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hBF_BD]
            have hid : 2 * dot (B - E') (F - D) = dot (B - D) (B - D) - dot (B - F) (B - F) := by
              dsimp only [E']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have h2' : dot (I - E') (F - D) = 0 := by
            have hIF_eq : dot (I - F) (I - F) = dot (I - D) (I - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE, hEF]
            have hid : 2 * dot (I - E') (F - D) = dot (I - D) (I - D) - dot (I - F) (I - F) := by
              dsimp only [E']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          exact cross_of_perp_and_cross_aux (sub_ne_zero.mpr hFD_ne) h1' h2'
        have hED_BE' : dot (E' - D) (B - E') = 0 := by
          have h_cross : cross (B - E') (B - I) = 0 := by
            have : B - I = (B - E') - (I - E') := by module
            rw [this]; simp only [cross, PiLp.sub_apply] at hBI_E' ⊢; linarith
          exact dot_of_perp_and_cross hBI_ne hED_BI h_cross
        have hED_IE' : dot (E' - D) (I - E') = 0 := by
          have h_cross : cross (I - E') (B - I) = 0 := by
            have : B - I = (B - E') - (I - E') := by module
            rw [this]; simp only [cross, PiLp.sub_apply] at hBI_E' ⊢; linarith
          exact dot_of_perp_and_cross hBI_ne hED_BI h_cross
        rw [dist_sq_eq_dot]
        have hid : dot (B - D) (I - D) =
            dot (B - E') (I - E') + dot (E' - D) (B - E') + dot (E' - D) (I - E') +
              dot (D - E') (D - E') := by
          simp only [dot, PiLp.sub_apply]; ring
        have hBD_ID : dot (B - D) (I - D) = 0 := by
          simp only [dot, PiLp.sub_apply] at hDI_B ⊢; linarith
        linarith
      linarith
    have hF'_rad : dist I F' ^ 2 - dist I D ^ 2 = dist OΓ F' ^ 2 - dist OΓ B ^ 2 := by
      -- exact same proof with C, E, F'
      have h1 : dist I F' ^ 2 - dist I D ^ 2 = -dist D F' ^ 2 := by
        rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
        have hIE_eq : dot (I - E) (I - E) = dot (I - D) (I - D) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE]
        have h_id : dot (I - F') (I - F') - dot (I - D) (I - D) + dot (D - F') (D - F') =
            (1 / 2 : ℝ) * (dot (I - E) (I - E) - dot (I - D) (I - D)) := by
          dsimp only [F']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have hCI_ne : C - I ≠ 0 := by
        intro h0
        have : C = I := sub_eq_zero.mp h0
        rw [this, cross_self] at hncBCI
        exact hncBCI rfl
      have h2 : dist OΓ F' ^ 2 - dist OΓ B ^ 2 = dot (C - F') (I - F') := by
        have hCI_F' : cross (I - C) (F' - C) = 0 := by
          have h1' : dot (C - F') (E - D) = 0 := by
            have hDI_C : dot (D - I) (C - D) = 0 := by
              obtain ⟨t, _, _, rfl⟩ := hBD
              have : C - ((1 - t) • B + t • C) = (1 - t) • (C - B) := by module
              rw [this, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
            have hEI_C : dot (E - I) (C - E) = 0 := by
              obtain ⟨t, _, _, rfl⟩ := hCE
              have : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
              rw [this, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
            have hCD_CE := (perp_bisector_of_tangents hDI_C hEI_C hDE).1
            have hCE_eq : dot (C - E) (C - E) = dot (C - D) (C - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hCD_CE]
            have hid : 2 * dot (C - F') (E - D) = dot (C - D) (C - D) - dot (C - E) (C - E) := by
              dsimp only [F']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have h2' : dot (I - F') (E - D) = 0 := by
            have hIE_eq : dot (I - E) (I - E) = dot (I - D) (I - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE]
            have hid : 2 * dot (I - F') (E - D) = dot (I - D) (I - D) - dot (I - E) (I - E) := by
              dsimp only [F']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have hid : cross (I - C) (F' - C) * dot (E - D) (E - D) =
              cross (I - C) (E - D) * dot (F' - C) (E - D) -
                dot (I - C) (E - D) * cross (F' - C) (E - D) := by
            simp only [dot, cross]; ring
          have hFC_ED : dot (F' - C) (E - D) = 0 := by
            simp only [dot, PiLp.sub_apply] at h1' ⊢; linarith
          have hIC_ED : dot (I - C) (E - D) = 0 := by
            simp only [dot, PiLp.sub_apply] at hCI_ED ⊢; linarith
          rw [hFC_ED, hIC_ED, zero_mul, mul_zero, sub_zero] at hid
          exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero (sub_ne_zero.mpr hED_ne)).ne'
        obtain ⟨t, ht⟩ := (onLine_iff_cross (X := C) (Y := I) (Z := F') (sub_ne_zero.mp hCI_ne)).mpr hCI_F'
        have hOI_OB : dot (OΓ - I) (OΓ - I) = dot (OΓ - B) (OΓ - B) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hOΓI]
        have hOC_OB : dot (OΓ - C) (OΓ - C) = dot (OΓ - B) (OΓ - B) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hOΓC]
        rw [dist_sq_eq_dot, dist_sq_eq_dot, ht]
        have hid : dot (OΓ - ((1 - t) • C + t • I)) (OΓ - ((1 - t) • C + t • I)) -
            dot (OΓ - B) (OΓ - B) -
            dot (C - ((1 - t) • C + t • I)) (I - ((1 - t) • C + t • I)) =
            (1 - t) * (dot (OΓ - C) (OΓ - C) - dot (OΓ - B) (OΓ - B)) +
              t * (dot (OΓ - I) (OΓ - I) - dot (OΓ - B) (OΓ - B)) := by
          simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hOC_OB, hOI_OB, sub_self, mul_zero, mul_zero, add_zero] at hid
        linarith
      have h3 : dot (C - F') (I - F') = -dist D F' ^ 2 := by
        have hDI_C : dot (D - I) (C - D) = 0 := by
          obtain ⟨t, _, _, rfl⟩ := hBD
          have : C - ((1 - t) • B + t • C) = (1 - t) • (C - B) := by module
          rw [this, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
        have hFD_CI : dot (F' - D) (C - I) = 0 := by
          have : F' - D = (1 / 2 : ℝ) • (E - D) := by dsimp only [F']; module
          rw [this, dot_smul_left, dot_comm, hCI_ED, mul_zero]
        have hCI_F' : cross (C - F') (I - F') = 0 := by
          have h1' : dot (C - F') (E - D) = 0 := by
            have hEI_C : dot (E - I) (C - E) = 0 := by
              obtain ⟨t, _, _, rfl⟩ := hCE
              have : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
              rw [this, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
            have hCD_CE := (perp_bisector_of_tangents hDI_C hEI_C hDE).1
            have hCE_eq : dot (C - E) (C - E) = dot (C - D) (C - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hCD_CE]
            have hid : 2 * dot (C - F') (E - D) = dot (C - D) (C - D) - dot (C - E) (C - E) := by
              dsimp only [F']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have h2' : dot (I - F') (E - D) = 0 := by
            have hIE_eq : dot (I - E) (I - E) = dot (I - D) (I - D) := by
              rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hDE]
            have hid : 2 * dot (I - F') (E - D) = dot (I - D) (I - D) - dot (I - E) (I - E) := by
              dsimp only [F']; simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
            linarith
          have hid : cross (C - F') (I - F') * dot (E - D) (E - D) =
              cross (C - F') (E - D) * dot (I - F') (E - D) -
                dot (C - F') (E - D) * cross (I - F') (E - D) := by
            simp only [dot, cross]; ring
          rw [h1', h2', mul_zero, zero_mul, sub_zero] at hid
          exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero (sub_ne_zero.mpr hED_ne)).ne'
        have hFD_CF' : dot (F' - D) (C - F') = 0 := by
          have h_cross : cross (C - F') (C - I) = 0 := by
            have : C - I = (C - F') - (I - F') := by module
            rw [this]; simp only [cross, PiLp.sub_apply] at hCI_F' ⊢; linarith
          exact dot_of_perp_and_cross hCI_ne hFD_CI h_cross
        have hFD_IF' : dot (F' - D) (I - F') = 0 := by
          have h_cross : cross (I - F') (C - I) = 0 := by
            have : C - I = (C - F') - (I - F') := by module
            rw [this]; simp only [cross, PiLp.sub_apply] at hCI_F' ⊢; linarith
          exact dot_of_perp_and_cross hCI_ne hFD_CI h_cross
        rw [dist_sq_eq_dot]
        have hid : dot (C - D) (I - D) =
            dot (C - F') (I - F') + dot (F' - D) (C - F') + dot (F' - D) (I - F') +
              dot (D - F') (D - F') := by
          simp only [dot, PiLp.sub_apply]; ring
        have hCD_ID : dot (C - D) (I - D) = 0 := by
          simp only [dot, PiLp.sub_apply] at hDI_C ⊢; linarith
        linarith
      linarith
    have hM_eq : M = (1 / 2 : ℝ) • (E' + F') := by
      dsimp only [M, E', F', N]; module
    rw [hM_eq]
    rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot] at hE'_rad hF'_rad ⊢
    have h_aff :
        (dot (I - (1 / 2 : ℝ) • (E' + F')) (I - (1 / 2 : ℝ) • (E' + F')) - dot (I - D) (I - D)) -
          (dot (OΓ - (1 / 2 : ℝ) • (E' + F')) (OΓ - (1 / 2 : ℝ) • (E' + F')) - dot (OΓ - B) (OΓ - B)) =
          (1 / 2 : ℝ) * ((dot (I - E') (I - E') - dot (I - D) (I - D)) -
            (dot (OΓ - E') (OΓ - E') - dot (OΓ - B) (OΓ - B))) +
          (1 / 2 : ℝ) * ((dot (I - F') (I - F') - dot (I - D) (I - D)) -
            (dot (OΓ - F') (OΓ - F') - dot (OΓ - B) (OΓ - B))) := by
      simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have hM_lt : dist I M < dist I D := by
    have h1 : I - M = (1 / 2 : ℝ) • ((I - D) + (I - N)) := by dsimp only [M]; module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖(I - D) + (I - N)‖ ≤ ‖I - D‖ + ‖I - N‖ := norm_add_le _ _
    rw [← dist_eq_norm, ← dist_eq_norm] at h2
    linarith
  have hMI_T_cross : cross (M - I) (T - I) = 0 := by
    have hMI_KN : M - I = (1 / 2 : ℝ) • (N - K) := by dsimp only [M, K]; module
    have hKN_PK : cross (N - K) (P - K) = 0 := by
      have : N - K = (N - P) - (K - P) := by module
      rw [this]
      simp only [cross, PiLp.sub_apply] at hPNK_col ⊢; linarith
    have hPK_ne' : P - K ≠ 0 := sub_ne_zero.mpr hPK_ne
    have hid : cross (N - K) (T - I) * dot (P - K) (P - K) =
        cross (N - K) (P - K) * dot (T - I) (P - K) -
          dot (N - K) (P - K) * cross (T - I) (P - K) := by
      simp only [dot, cross]; ring
    rw [hKN_PK, hTI_PK_cross, zero_mul, mul_zero, sub_zero] at hid
    have hKN_TI : cross (N - K) (T - I) = 0 :=
      (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hPK_ne').ne'
    rw [hMI_KN, cross_smul_left, hKN_TI, mul_zero]
  have hKE_ne : K ≠ E := by
    intro hKE
    have h1 : E - I = -(D - I) := by
      have : K - I = -(D - I) := by dsimp only [K]; module
      rw [← hKE]; exact this
    have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
    have hEI_ac : dot (E - I) (A - C) = 0 := by rw [dot_eq_inner]; exact hEI_perp
    rw [h1, show -(D - I) = (-1 : ℝ) • (D - I) by module, dot_smul_left] at hEI_ac
    have hDI_ac : dot (D - I) (A - C) = 0 := by linarith
    have hDI_ne : D - I ≠ 0 := by
      intro h0
      have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, h0, norm_neg, norm_zero]
      linarith
    have hid : cross (A - C) (C - B) * dot (D - I) (D - I) =
        dot (D - I) (A - C) * cross (D - I) (C - B) -
          cross (D - I) (A - C) * dot (D - I) (C - B) := by
      simp only [dot, cross, PiLp.sub_apply]; ring
    rw [hDI_ac, hDI_cb, zero_mul, mul_zero, sub_zero] at hid
    have hcross0 : cross (A - C) (C - B) = 0 :=
      (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hDI_ne).ne'
    apply hnc
    simp only [cross, PiLp.sub_apply] at hcross0 ⊢
    linarith
  have hTI_ne : T ≠ I := by
    intro hTI
    have hQI_ne : Q ≠ I := by
      intro hQI
      obtain ⟨O1, r1, _, hO1P, hO1C, hO1E, hO1Q⟩ := hPCEQ
      obtain ⟨O2, r2, _, hO2P, hO2B, hO2F, hO2Q⟩ := hPBFQ
      have hPI_ne : P - I ≠ 0 := by
        intro h0
        have : dist I P = 0 := by rw [dist_eq_norm, ← neg_sub P I, h0, norm_neg, norm_zero]
        linarith
      have hDI_B : dot (D - I) (B - D) = 0 := by
        obtain ⟨t, _, _, rfl⟩ := hBD
        have : B - ((1 - t) • B + t • C) = -t • (C - B) := by module
        rw [this, dot_smul_right, dot_eq_inner, hDI_perp, mul_zero]
      have hFI_B : dot (F - I) (B - F) = 0 := by
        obtain ⟨t, _, _, rfl⟩ := hAF
        have : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
        rw [this, dot_smul_right, dot_eq_inner, hFI_perp, mul_zero]
      have hEI_C : dot (E - I) (C - E) = 0 := by
        obtain ⟨t, _, _, rfl⟩ := hCE
        have : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
        rw [this, dot_smul_right, dot_eq_inner, hEI_perp, mul_zero]
      have hPI_B : dot (P - I) (B - P) = 0 := by
        have h1 : sameDirAngle (B - F) (I - F) (B - P) (I - P) := by
          have h0 := sameDirAngle_of_concyclic (O := O2) (X := F) (Y := P) (Z := B) (W := I)
            (hO2F.trans hO2P.symm) (hO2B.trans hO2P.symm) (hQI ▸ hO2Q.trans hO2P.symm)
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have hdot0 : dot (B - F) (I - F) = 0 := by
          simp only [dot, PiLp.sub_apply] at hFI_B ⊢; linarith
        have hcross_ne : cross (B - F) (I - F) ≠ 0 := by
          intro hc
          have h0 := sq_dot_add_sq_cross (B - F) (I - F)
          rw [hdot0, hc] at h0
          have hBF_ne : B - F ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hAF hAB_ne).2.symm
          have hIF_ne : I - F ≠ 0 := by
            intro h; have : dist I F = 0 := by rw [dist_eq_norm, h, norm_zero]
            linarith
          have : 0 < dot (B - F) (B - F) * dot (I - F) (I - F) :=
            mul_pos (dot_self_pos_of_ne_zero hBF_ne) (dot_self_pos_of_ne_zero hIF_ne)
          linarith
        unfold sameDirAngle at h1
        rw [hdot0, zero_mul] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left hcross_ne
        simp only [dot, PiLp.sub_apply] at h2 ⊢; linarith
      have hPI_C : dot (P - I) (C - P) = 0 := by
        have h1 : sameDirAngle (C - E) (I - E) (C - P) (I - P) := by
          have h0 := sameDirAngle_of_concyclic (O := O1) (X := E) (Y := P) (Z := C) (W := I)
            (hO1E.trans hO1P.symm) (hO1C.trans hO1P.symm) (hQI ▸ hO1Q.trans hO1P.symm)
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have hdot0 : dot (C - E) (I - E) = 0 := by
          simp only [dot, PiLp.sub_apply] at hEI_C ⊢; linarith
        have hcross_ne : cross (C - E) (I - E) ≠ 0 := by
          intro hc
          have h0 := sq_dot_add_sq_cross (C - E) (I - E)
          rw [hdot0, hc] at h0
          have hCE_ne : C - E ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hCE hCA_ne).1.symm
          have hIE_ne : I - E ≠ 0 := by
            intro h; have : dist I E = 0 := by rw [dist_eq_norm, h, norm_zero]
            linarith
          have : 0 < dot (C - E) (C - E) * dot (I - E) (I - E) :=
            mul_pos (dot_self_pos_of_ne_zero hCE_ne) (dot_self_pos_of_ne_zero hIE_ne)
          linarith
        unfold sameDirAngle at h1
        rw [hdot0, zero_mul] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left hcross_ne
        simp only [dot, PiLp.sub_apply] at h2 ⊢; linarith
      have hPI_cb : dot (P - I) (C - B) = 0 := by
        have : C - B = (C - P) - (B - P) := by module
        rw [this]
        simp only [dot, PiLp.sub_apply] at hPI_B hPI_C ⊢; linarith
      have hBC_ne : C - B ≠ 0 := fun h0 => hnc (by
        have : C = B := sub_eq_zero.mp h0
        rw [this]; ring)
      have hcross_PD : cross (P - I) (D - I) = 0 := by
        have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
        have hid : cross (P - I) (D - I) * dot (C - B) (C - B) =
            cross (P - I) (C - B) * dot (D - I) (C - B) -
              dot (P - I) (C - B) * cross (D - I) (C - B) := by
          simp only [dot, cross]; ring
        rw [hDI_cb, hPI_cb, mul_zero, zero_mul, sub_zero] at hid
        exact (mul_eq_zero.mp hid).resolve_right (dot_self_pos_of_ne_zero hBC_ne).ne'
      have hDI_ne : D - I ≠ 0 := by
        intro h0
        have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, h0, norm_neg, norm_zero]
        linarith
      obtain ⟨t, ht⟩ := (onLine_iff_cross (X := I) (Y := D) (Z := P) (sub_ne_zero.mp hDI_ne).symm).mpr (by
        rw [cross_swap]; exact neg_eq_zero.mpr hcross_PD)
      have hP_t : P - I = t • (D - I) := by rw [ht]; module
      have ht_sq : t ^ 2 * dot (D - I) (D - I) = dot (D - I) (D - I) := by
        have h1 : dot (P - I) (P - I) = dot (D - I) (D - I) := by
          rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm P I, dist_comm D I, hP_dist]
        rw [hP_t] at h1
        simp only [dot, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith
      have ht1 : t = 1 ∨ t = -1 := by
        have h1 : (t - 1) * (t + 1) * dot (D - I) (D - I) = 0 := by linarith
        have h2 := (mul_eq_zero.mp h1).resolve_right (dot_self_pos_of_ne_zero hDI_ne).ne'
        rcases mul_eq_zero.mp h2 with h | h
        · left; linarith
        · right; linarith
      rcases ht1 with rfl | rfl
      · apply hPD_ne; rw [ht]; module
      · apply hPK_ne; rw [ht]; dsimp only [K]; module
    have hQI_ne : Q - I ≠ 0 := sub_ne_zero.mpr hQI_ne
    have hμT_ne : μT ≠ 0 := by
      intro h0
      have h1 : I - Q = μT • (P - Q) := by rw [← hTI]; dsimp only [T]; module
      rw [h0, zero_smul] at h1
      exact hQI_ne (sub_eq_zero.mp h1 |>.symm |> fun h => by rw [h, sub_self])
    have hID_FD_ED_PD : sameDirAngle (I - D) (F - D) (E - D) (P - D) := by
      by_cases hQB : Q = B
      · have hQC : Q ≠ C := by
          intro hQC
          apply hnc
          have : B = C := hQB.symm.trans hQC
          rw [this]; ring
        obtain ⟨O1, r1, _, hO1P, hO1C, hO1E, hO1Q⟩ := hPCEQ
        have h1 : sameDirAngle (C - Q) (I - Q) (C - E) (P - E) := by
          have h0 := sameDirAngle_of_concyclic (O := O1) (X := Q) (Y := E) (Z := C) (W := P)
            (hO1Q.trans hO1E.symm) (hO1C.trans hO1E.symm) (hO1P.trans hO1E.symm)
          have hIQ' : I - Q = μT • (P - Q) := by rw [← hTI]; dsimp only [T]; module
          rw [hIQ', sameDirAngle_smul_right hμT_ne]
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have h2 : sameDirAngle (C - Q) (I - Q) (C - B) (I - B) := by
          have h0 := sameDirAngle_of_concyclic (O := OΓ) (X := Q) (Y := B) (Z := C) (W := I)
            (hOQ_dist.trans rfl) (hOΓC.trans rfl) (hOΓI.trans rfl)
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have h3 : sameDirAngle (C - B) (I - B) (I - D) (F - D) := by
          apply sameDirAngle_of_perp
          · have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
            simp only [dot, PiLp.sub_apply] at hDI_cb ⊢; linarith
          · have : dot (I - B) (F - D) = -dot (B - I) (F - D) := by
              simp only [dot, PiLp.sub_apply]; ring
            linarith
        have h4 : sameDirAngle (C - E) (P - E) (E - D) (P - D) := by
          have hCE_perp : dot (C - E) (E - I) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hCE
            have : C - ((1 - t) • C + t • A) = -t • (A - C) := by module
            rw [this, dot_smul_left, dot_comm, dot_eq_inner, hEI_perp, mul_zero]
          have h0 := tangent_chord_sameDirAngle (I := I) (F := E) (E := D) (P := P) (Tvec := C - E)
            hDE.symm (hDE.symm.trans hP_dist.symm) hCE_perp
          have h0' := sameDirAngle_symm h0
          have h0'' : sameDirAngle (-(D - E)) (-(D - P)) (C - E) (P - E) :=
            sameDirAngle_neg_left.mpr (sameDirAngle_neg_right.mpr h0')
          rw [show -(D - E) = E - D by module, show -(D - P) = P - D by module] at h0''
          exact sameDirAngle_symm h0''
        have hCQ_ne : C - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hQC)
        have hCB_ne : C - B ≠ 0 := fun h0 => hnc (by
          have : C = B := sub_eq_zero.mp h0
          rw [this]; ring)
        have hIB_ne : I - B ≠ 0 := by
          intro h0; exact hBI_ne (by rw [← neg_sub I B, h0, neg_zero])
        have hCE_ne : C - E ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hCE hCA_ne).1.symm
        have hPE_ne' : P - E ≠ 0 := sub_ne_zero.mpr hPE_ne
        have hIQ_ne : I - Q ≠ 0 := by
          intro h0; apply hQI_ne; rw [← neg_sub I Q, h0, neg_zero]
        exact sameDirAngle_trans hCB_ne hIB_ne (sameDirAngle_symm h3)
          (sameDirAngle_trans hCE_ne hPE_ne'
            (sameDirAngle_trans hCQ_ne hIQ_ne (sameDirAngle_symm h2) h1) h4)
      · obtain ⟨O2, r2, _, hO2P, hO2B, hO2F, hO2Q⟩ := hPBFQ
        have h1 : sameDirAngle (B - Q) (I - Q) (B - F) (P - F) := by
          have h0 := sameDirAngle_of_concyclic (O := O2) (X := Q) (Y := F) (Z := B) (W := P)
            (hO2Q.trans hO2F.symm) (hO2B.trans hO2F.symm) (hO2P.trans hO2F.symm)
          have hIQ' : I - Q = μT • (P - Q) := by rw [← hTI]; dsimp only [T]; module
          rw [hIQ', sameDirAngle_smul_right hμT_ne]
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have h2 : sameDirAngle (B - Q) (I - Q) (B - C) (I - C) := by
          have h0 := sameDirAngle_of_concyclic (O := OΓ) (X := Q) (Y := C) (Z := B) (W := I)
            (hOQ_dist.trans hOΓC.symm) hOΓC.symm (hOΓI.trans hOΓC.symm)
          unfold sameDirAngle at h0 ⊢
          simp only [dot, cross, PiLp.sub_apply] at h0 ⊢; linarith
        have h3 : sameDirAngle (B - C) (I - C) (I - D) (E - D) := by
          apply sameDirAngle_of_perp
          · have hDI_cb : dot (D - I) (C - B) = 0 := by rw [dot_eq_inner]; exact hDI_perp
            simp only [dot, PiLp.sub_apply] at hDI_cb ⊢; linarith
          · have : dot (I - C) (E - D) = -dot (C - I) (E - D) := by
              simp only [dot, PiLp.sub_apply]; ring
            linarith
        have h4 : sameDirAngle (B - F) (P - F) (F - D) (P - D) := by
          have hBF_perp : dot (B - F) (F - I) = 0 := by
            obtain ⟨t, _, _, rfl⟩ := hAF
            have : B - ((1 - t) • A + t • B) = (1 - t) • (B - A) := by module
            rw [this, dot_smul_left, dot_comm, dot_eq_inner, hFI_perp, mul_zero]
          have h0 := tangent_chord_sameDirAngle (I := I) (F := F) (E := D) (P := P) (Tvec := B - F)
            (hEF.symm.trans hDE.symm) (hEF.symm.trans (hDE.symm.trans hP_dist.symm)) hBF_perp
          have h0' := sameDirAngle_symm h0
          have h0'' : sameDirAngle (-(D - F)) (-(D - P)) (B - F) (P - F) :=
            sameDirAngle_neg_left.mpr (sameDirAngle_neg_right.mpr h0')
          rw [show -(D - F) = F - D by module, show -(D - P) = P - D by module] at h0''
          exact sameDirAngle_symm h0''
        have hBQ_ne : B - Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hQB)
        have hBC_ne : B - C ≠ 0 := fun h0 => hnc (by
          have : C = B := (sub_eq_zero.mp h0).symm
          rw [this]; ring)
        have hIC_ne : I - C ≠ 0 := by
          intro h0; have : I = C := sub_eq_zero.mp h0
          rw [this] at hncBCI; exact hncBCI (cross_self _)
        have hBF_ne : B - F ≠ 0 := sub_ne_zero.mpr (ne_of_strictlyBetween hAF hAB_ne).2.symm
        have hPF_ne' : P - F ≠ 0 := sub_ne_zero.mpr hPF_ne
        have hIQ_ne : I - Q ≠ 0 := by
          intro h0; apply hQI_ne; rw [← neg_sub I Q, h0, neg_zero]
        have h_eq : sameDirAngle (I - D) (E - D) (F - D) (P - D) :=
          sameDirAngle_trans hBC_ne hIC_ne (sameDirAngle_symm h3)
            (sameDirAngle_trans hBF_ne hPF_ne'
              (sameDirAngle_trans hBQ_ne hIQ_ne (sameDirAngle_symm h2) h1) h4)
        exact sameDirAngle_add_swap (sub_ne_zero.mpr hED_ne) (sub_ne_zero.mpr hFD_ne)
          h_eq (by unfold sameDirAngle; ring)
    have h1 : sameDirAngle (I - D) (F - D) (E - K) (E - F) := by
      have hID_KD : I - D = (1 / 2 : ℝ) • (K - D) := by dsimp only [K]; module
      have h0 := sameDirAngle_of_concyclic (O := I) (X := D) (Y := E) (Z := K) (W := F)
        hDE (hIK.trans hDE) hEF.symm
      rw [hID_KD, sameDirAngle_smul_left (by norm_num)]
      have h0' : sameDirAngle (-(D - K)) (-(D - F)) (E - K) (E - F) :=
        sameDirAngle_neg_left.mpr (sameDirAngle_neg_right.mpr h0)
      rw [show -(D - K) = K - D by module, show -(D - F) = F - D by module] at h0'
      exact h0'
    have h2 : sameDirAngle (E - D) (P - D) (K - E) (K - P) := by
      have h0 := sameDirAngle_of_concyclic (O := I) (X := D) (Y := K) (Z := E) (W := P)
        hIK.symm (hDE.symm.trans hIK.symm) (hP_dist.trans hIK.symm)
      have h0' : sameDirAngle (-(D - E)) (-(D - P)) (K - E) (K - P) :=
        sameDirAngle_neg_left.mpr (sameDirAngle_neg_right.mpr h0)
      rw [show -(D - E) = E - D by module, show -(D - P) = P - D by module] at h0'
      exact h0'
    have hKD_ne : K - D ≠ 0 := by
      have : K - D = (2 : ℝ) • (I - D) := by dsimp only [K]; module
      rw [this]
      exact smul_ne_zero (by norm_num) (by
        intro h0; have : dist I D = 0 := by rw [dist_eq_norm, h0, norm_zero]
        linarith [hr_pos])
    have hID_ne : I - D ≠ 0 := by
      intro h0; have : dist I D = 0 := by rw [dist_eq_norm, h0, norm_zero]
      linarith [hr_pos]
    have hKE_EF_KP : sameDirAngle (K - E) (E - F) (K - E) (K - P) := by
      have hA := sameDirAngle_trans hID_ne (sub_ne_zero.mpr hFD_ne) (sameDirAngle_symm h1) hID_FD_ED_PD
      have hB := sameDirAngle_trans (sub_ne_zero.mpr hED_ne) (sub_ne_zero.mpr hPD_ne) hA h2
      unfold sameDirAngle at hB ⊢
      rw [show E - K = -(K - E) by module] at hB
      simp only [dot, cross, PiLp.neg_apply, PiLp.sub_apply] at hB ⊢
      linarith
    have hKE_ne' : K - E ≠ 0 := sub_ne_zero.mpr hKE_ne
    have hcross_EF_KP : cross (E - F) (K - P) = 0 := by
      have h_eq : sameDirAngle (K - E) (E - F) (K - E) (K - P) := hKE_EF_KP
      exact cross_of_sameDirAngle hKE_ne' h_eq
    have hcross_FE_NE : cross (F - E) (N - E) = 0 := by
      have : N - E = (1 / 2 : ℝ) • (F - E) := by dsimp only [N]; module
      rw [this, cross_smul_right, cross_self, mul_zero]
    have hcross_FE_KN : cross (F - E) (K - N) = 0 := by
      have hKN_KP : cross (K - N) (K - P) = 0 := by
        have : K - N = (K - P) - (N - P) := by module
        rw [this]; simp only [cross, PiLp.sub_apply] at hPNK_col ⊢; linarith
      have hFE_KP : cross (F - E) (K - P) = 0 := by
        rw [show F - E = (-1 : ℝ) • (E - F) by module, cross_smul_left, hcross_EF_KP, mul_zero]
      exact cross_of_cross_eq_zero (sub_ne_zero.mpr hPK_ne.symm) hFE_KP hKN_KP
    have hcross_FE_PE : cross (F - E) (P - E) = 0 := by
      have hKN_PN : cross (P - N) (K - N) = 0 := by
        have hPN : P - N = -(N - P) := by module
        have hKN : K - N = (K - P) - (N - P) := by module
        rw [hPN, hKN]; simp only [cross, PiLp.sub_apply, PiLp.neg_apply] at hPNK_col ⊢; linarith
      have hK_N_ne : K - N ≠ 0 := by
        intro h0
        have : K = N := sub_eq_zero.mp h0
        rw [← this, hIK] at hIN_lt
        exact lt_irrefl _ hIN_lt
      have hFE_PN : cross (F - E) (P - N) = 0 :=
        cross_of_cross_eq_zero hK_N_ne hcross_FE_KN hKN_PN
      have : P - E = (P - N) + (N - E) := by module
      rw [this]
      simp only [cross, PiLp.add_apply] at hFE_PN hcross_FE_NE ⊢; linarith
    have hcross_PE_FE : cross (P - E) (F - E) = 0 := by
      rw [cross_swap, hcross_FE_PE, neg_zero]
    rcases line_inter_circle_at_most_two hEF (hP_dist.trans (hDE.trans hEF)) hcross_PE_FE with
      hPE | hFP | hFE
    · exact hPE_ne hPE
    · exact hPF_ne hFP.symm
    · exact hFE_ne hFE.symm
  -- Now T ≠ I, so finish hIT_dot_eq, O3, S, P, T collinear, onLine P Q L!
  have hIT_dot_eq : dot (I - M) (T - M) = dot (D - M) (S - M) := by
    have h1 : dot (D - M) (S - M) = dist I M ^ 2 - dist I D ^ 2 := by
      have hND_ne : N - D ≠ 0 := by
        intro h0
        have : N = D := sub_eq_zero.mp h0
        rw [this] at hIN_lt
        exact lt_irrefl _ hIN_lt
      have hND_pos : 0 < dot (N - D) (N - D) := dot_self_pos_of_ne_zero hND_ne
      set tS : ℝ := 2 * dot (I - D) (N - D) / dot (N - D) (N - D)
      have htS_eq : tS * dot (N - D) (N - D) = 2 * dot (I - D) (N - D) :=
        div_mul_cancel₀ _ hND_pos.ne'
      have hDM : D - M = (-1 / 2 : ℝ) • (N - D) := by dsimp only [M]; module
      have hSM : S - M = (tS - 1 / 2) • (N - D) := by dsimp only [S, M, tS]; module
      have hIM : I - M = (I - D) - (1 / 2 : ℝ) • (N - D) := by dsimp only [M]; module
      rw [dist_sq_eq_dot, dist_sq_eq_dot, hDM, hSM, hIM, dot_smul_left, dot_smul_right]
      have hid : dot ((I - D) - (1 / 2 : ℝ) • (N - D)) ((I - D) - (1 / 2 : ℝ) • (N - D)) =
          dot (I - D) (I - D) - dot (I - D) (N - D) + (1 / 4 : ℝ) * dot (N - D) (N - D) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid]
      linarith
    have h2 : dot (I - M) (T - M) = dist OΓ M ^ 2 - dist OΓ B ^ 2 := by
      have hMI_ne : M - I ≠ 0 := by
        intro h0
        have hMI : M = I := sub_eq_zero.mp h0
        have hKN : N = K := by
          have : M - I = (1 / 2 : ℝ) • (N - K) := by dsimp only [M, K]; module
          rw [h0] at this
          have h1' : N - K = 0 := (smul_eq_zero.mp this.symm).resolve_left (by norm_num)
          exact sub_eq_zero.mp h1'
        rw [hKN, hIK] at hIN_lt
        exact lt_irrefl _ hIN_lt
      obtain ⟨tT, htT⟩ := (onLine_iff_cross (X := I) (Y := M) (Z := T) (sub_ne_zero.mp hMI_ne).symm).mpr
        hMI_T_cross
      have hTI' : T - I = tT • (M - I) := by rw [htT]; module
      have hTM' : T - M = (tT - 1) • (M - I) := by rw [htT]; module
      have hIM' : I - M = (-1 : ℝ) • (M - I) := by module
      have hOT_OI : dot (OΓ - T) (OΓ - T) = dot (OΓ - I) (OΓ - I) := by
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hOT_dist, hOΓI]
      have hMI_pos : 0 < dot (M - I) (M - I) := dot_self_pos_of_ne_zero hMI_ne
      have htT_ne0 : tT ≠ 0 := by
        intro h0
        apply hTI_ne
        rw [htT, h0]; module
      have hOT_exp : tT ^ 2 * dot (M - I) (M - I) + 2 * tT * dot (I - OΓ) (M - I) = 0 := by
        have h_sub : OΓ - T = (OΓ - I) - tT • (M - I) := by rw [← hTI']; module
        rw [h_sub] at hOT_OI
        have hid : dot ((OΓ - I) - tT • (M - I)) ((OΓ - I) - tT • (M - I)) =
            dot (OΓ - I) (OΓ - I) + tT ^ 2 * dot (M - I) (M - I) +
              2 * tT * dot (I - OΓ) (M - I) := by
          simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith
      have h_lin : tT * dot (M - I) (M - I) + 2 * dot (I - OΓ) (M - I) = 0 := by
        have : tT * (tT * dot (M - I) (M - I) + 2 * dot (I - OΓ) (M - I)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left htT_ne0
      rw [dist_sq_eq_dot, dist_sq_eq_dot, hIM', hTM', dot_smul_left, dot_smul_right]
      have hOM_exp : dot (OΓ - M) (OΓ - M) =
          dot (OΓ - I) (OΓ - I) + dot (M - I) (M - I) + 2 * dot (I - OΓ) (M - I) := by
        have : OΓ - M = (OΓ - I) - (M - I) := by module
        rw [this]
        simp only [dot, PiLp.sub_apply]; ring
      have hOI_OB : dot (OΓ - I) (OΓ - I) = dot (OΓ - B) (OΓ - B) := by
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hOΓI]
      linarith
    linarith
  -- Now D, I, S, T concyclic via circumcenter D I S
  have hncDIS : cross (I - D) (S - D) ≠ 0 := by
    have hSD_ND : cross (N - D) (S - D) = 0 := by
      have : S - D = (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D) := by
        dsimp only [S]; module
      rw [this, cross_smul_right, cross_self, mul_zero]
    intro h0
    have hDI_ND : cross (I - D) (N - D) = 0 := by
      have hSD_ne' : S - D ≠ 0 := sub_ne_zero.mpr hSD_ne
      have hSD_ND' : cross (N - D) (S - D) = 0 := hSD_ND
      exact cross_of_cross_eq_zero hSD_ne' h0 hSD_ND'
    have hDI_IA_cross : cross (D - I) (I - A) ≠ 0 := cross_DI_IA_ne_zero hinc' hAB_AC
    have hNI_w : N - I = (dist A E ^ 2 / dot (I - A) (I - A) - 1) • (I - A) := by
      have hNI : N - I = (N - A) - (I - A) := by abel
      rw [hNI, hNA_eq, sub_smul, one_smul]
    have h_ne0 : dist A E ^ 2 / dot (I - A) (I - A) - 1 ≠ 0 := by
      intro h_z
      have hN_eq : N = I := sub_eq_zero.mp (by rw [hNI_w, h_z, zero_smul])
      have hIA_dot : dot (I - A) (I - A) ≠ 0 := by
        intro h
        have hr2 : 0 < dist I D ^ 2 := sq_pos_of_pos hr_pos
        have hae2 : 0 ≤ dist A E ^ 2 := sq_nonneg _
        linarith [hIA_sq, h, hr2, hae2]
      have h1 : (dist A E ^ 2 / dot (I - A) (I - A) - 1) * dot (I - A) (I - A) = -dot (D - I) (D - I) := by
        rw [sub_mul, div_mul_cancel₀ _ hIA_dot, one_mul, hIA_sq, ← dist_sq_eq_dot, dist_comm D I]; ring
      rw [h_z, zero_mul] at h1
      have : 0 < dist I D ^ 2 := sq_pos_of_pos hr_pos
      rw [← dist_sq_eq_dot, dist_comm D I] at h1
      linarith
    have hDI_NI : cross (D - I) (N - I) = 0 := by
      simp only [cross, PiLp.sub_apply] at hDI_ND ⊢; linarith
    rw [hNI_w, cross_smul_right] at hDI_NI
    exact hDI_IA_cross ((mul_eq_zero.mp hDI_NI).resolve_left h_ne0)
  set O3 : Plane := circumcenter D I S
  obtain ⟨hr3_pos, hO3I, hO3S⟩ := circumcenter_spec hncDIS
  have hO3T : dist O3 T = dist O3 D := by
    have hMI_ne : M - I ≠ 0 := by
      intro h0
      have hMI : M = I := sub_eq_zero.mp h0
      have hKN : N = K := by
        have : M - I = (1 / 2 : ℝ) • (N - K) := by dsimp only [M, K]; module
        rw [h0] at this
        exact sub_eq_zero.mp ((smul_eq_zero.mp this.symm).resolve_left (by norm_num))
      rw [hKN, hIK] at hIN_lt
      exact lt_irrefl _ hIN_lt
    have hMI_pos : 0 < dot (M - I) (M - I) := dot_self_pos_of_ne_zero hMI_ne
    obtain ⟨tT, htT⟩ := (onLine_iff_cross (X := I) (Y := M) (Z := T) (sub_ne_zero.mp hMI_ne).symm).mpr
      hMI_T_cross
    have hTI' : T - I = tT • (M - I) := by rw [htT]; module
    have hTM' : T - M = (tT - 1) • (M - I) := by rw [htT]; module
    have hIM' : I - M = (-1 : ℝ) • (M - I) := by module
    have hOM_dot : dot (O3 - M) (O3 - M) - dot (O3 - D) (O3 - D) = dot (D - M) (S - M) := by
      have hDS_col : cross (S - D) (M - D) = 0 := by
        have h1 : M - D = (1 / 2 : ℝ) • (N - D) := by dsimp only [M]; module
        have h2 : S - D = (2 * dot (I - D) (N - D) / dot (N - D) (N - D)) • (N - D) := by
          dsimp only [S]; module
        rw [h1, h2, cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
      obtain ⟨tM, htM⟩ := (onLine_iff_cross (X := D) (Y := S) (Z := M) hSD_ne.symm).mpr hDS_col
      have hO3S_D : dot (O3 - S) (O3 - S) = dot (O3 - D) (O3 - D) := by
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hO3S]
      rw [htM]
      have hid : dot (O3 - ((1 - tM) • D + tM • S)) (O3 - ((1 - tM) • D + tM • S)) -
          dot (O3 - D) (O3 - D) -
          dot (D - ((1 - tM) • D + tM • S)) (S - ((1 - tM) • D + tM • S)) =
          tM * (dot (O3 - S) (O3 - S) - dot (O3 - D) (O3 - D)) := by
        simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hO3S_D, sub_self, mul_zero] at hid
      linarith
    have hO3I_D : dot (O3 - I) (O3 - I) = dot (O3 - D) (O3 - D) := by
      rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, hO3I]
    have h_it : dot (I - M) (T - M) = (1 - tT) * dot (M - I) (M - I) := by
      rw [hIM', hTM', dot_smul_left, dot_smul_right]; ring
    have h_om : dot (O3 - M) (O3 - M) =
        dot (O3 - I) (O3 - I) + dot (M - I) (M - I) + 2 * dot (I - O3) (M - I) := by
      have : O3 - M = (O3 - I) - (M - I) := by module
      rw [this]
      simp only [dot, PiLp.sub_apply]; ring
    have h_lin : 2 * dot (I - O3) (M - I) = -tT * dot (M - I) (M - I) := by linarith
    have hsq : dist O3 T ^ 2 = dist O3 D ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot]
      have : O3 - T = (O3 - I) - tT • (M - I) := by rw [← hTI']; module
      rw [this]
      have hid : dot ((O3 - I) - tT • (M - I)) ((O3 - I) - tT • (M - I)) =
          dot (O3 - I) (O3 - I) + tT ^ 2 * dot (M - I) (M - I) +
            2 * tT * dot (I - O3) (M - I) := by
        simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hid, show 2 * tT * dot (I - O3) (M - I) = tT * (2 * dot (I - O3) (M - I)) by ring,
        h_lin, hO3I_D]
      ring
    exact (sq_eq_sq₀ dist_nonneg hr3_pos.le).mp hsq
  -- Finally, S, P, T collinear -> onLine P Q L!
  have hs1 : sameDirAngle (S - D) (S - T) (I - D) (I - T) :=
    sameDirAngle_of_concyclic (O := O3) (X := S) (Y := I) (Z := D) (W := T)
      (hO3S.trans hO3I.symm) hO3I.symm (hO3T.trans hO3I.symm)
  have hs2 : sameDirAngle (I - D) (I - T) (K - D) (K - P) := by
    have hID_KD : I - D = (1 / 2 : ℝ) • (K - D) := by dsimp only [K]; module
    have hcross_IT_KP : cross (I - T) (K - P) = 0 := by
      simp only [cross, PiLp.sub_apply] at hTI_PK_cross ⊢; linarith
    rw [hID_KD, sameDirAngle_smul_left (by norm_num)]
    unfold sameDirAngle
    have hid : cross (K - D) (I - T) * dot (K - D) (K - P) -
        dot (K - D) (I - T) * cross (K - D) (K - P) =
        -(cross (I - T) (K - P) * dot (K - D) (K - D)) := by
      simp only [dot, cross]; ring
    rw [hcross_IT_KP, zero_mul, neg_zero] at hid
    linarith
  have hs3 : sameDirAngle (K - D) (K - P) (S - D) (S - P) :=
    sameDirAngle_of_concyclic (O := I) (X := K) (Y := S) (Z := D) (W := P)
      (hIK.trans hIS.symm) hIS.symm (hP_dist.trans hIS.symm)
  have hKD_ne : K - D ≠ 0 := by
    have : K - D = (2 : ℝ) • (I - D) := by dsimp only [K]; module
    rw [this]; exact smul_ne_zero (by norm_num) (by
      intro h0; have : dist I D = 0 := by rw [dist_eq_norm, h0, norm_zero]
      linarith [hr_pos])
  have hKP_ne : K - P ≠ 0 := sub_ne_zero.mpr hPK_ne.symm
  have hID_ne : I - D ≠ 0 := by
    intro h0; have : dist I D = 0 := by rw [dist_eq_norm, h0, norm_zero]
    linarith [hr_pos]
  have hIT_ne : I - T ≠ 0 := sub_ne_zero.mpr hTI_ne.symm
  have hs_fin : sameDirAngle (S - D) (S - T) (S - D) (S - P) :=
    sameDirAngle_trans hKD_ne hKP_ne (sameDirAngle_trans hID_ne hIT_ne hs1 hs2) hs3
  have hcross_ST_SP : cross (S - T) (S - P) = 0 :=
    cross_of_sameDirAngle (sub_ne_zero.mpr hSD_ne) hs_fin
  have hTP_ne : T ≠ P := by
    intro hTP
    have hMI_KN : M - I = (1 / 2 : ℝ) • (N - K) := by dsimp only [M, K]; module
    have hMI_PI : cross (P - I) (M - I) = 0 := by
      rw [← hTP, cross_swap, hMI_T_cross, neg_zero]
    have hcross_KN_PI : cross (P - I) (N - K) = 0 := by
      rw [hMI_KN, cross_smul_right] at hMI_PI
      exact (mul_eq_zero.mp hMI_PI).resolve_left (by norm_num)
    have hcross_PK_PI : cross (P - K) (P - I) = 0 := by
      have h1 : cross (P - K) (N - K) = 0 := by
        have : N - K = (N - P) - (K - P) := by module
        rw [this]; simp only [cross, PiLp.sub_apply] at hPNK_col ⊢; linarith
      have hK_N_ne : N - K ≠ 0 := by
        intro h0
        have : N = K := sub_eq_zero.mp h0
        rw [this, hIK] at hIN_lt; exact lt_irrefl _ hIN_lt
      exact cross_of_cross_eq_zero hK_N_ne h1 hcross_KN_PI
    have hcross_KI_PI : cross (K - I) (P - I) = 0 := by
      have : K - I = (P - I) - (P - K) := by module
      rw [this]; simp only [cross, PiLp.sub_apply] at hcross_PK_PI ⊢; linarith
    have hcross_DI_PI : cross (D - I) (P - I) = 0 := by
      have : K - I = -(D - I) := by dsimp only [K]; module
      rw [this] at hcross_KI_PI
      simp only [cross, PiLp.neg_apply] at hcross_KI_PI ⊢; linarith
    have hDI_ne : D - I ≠ 0 := by
      intro h0; have : dist I D = 0 := by rw [dist_eq_norm, ← neg_sub D I, h0, norm_neg, norm_zero]
      linarith [hr_pos]
    obtain ⟨t, ht⟩ := (onLine_iff_cross (X := I) (Y := D) (Z := P) (sub_ne_zero.mp hDI_ne).symm).mpr hcross_DI_PI
    have hP_t : P - I = t • (D - I) := by rw [ht]; module
    have ht_sq : t ^ 2 * dot (D - I) (D - I) = dot (D - I) (D - I) := by
      have h1 : dot (P - I) (P - I) = dot (D - I) (D - I) := by
        rw [← dist_sq_eq_dot, ← dist_sq_eq_dot, dist_comm P I, dist_comm D I, hP_dist]
      rw [hP_t] at h1
      simp only [dot, PiLp.smul_apply, smul_eq_mul] at h1 ⊢; linarith
    have ht1 : t = 1 ∨ t = -1 := by
      have h1 : (t - 1) * (t + 1) * dot (D - I) (D - I) = 0 := by linarith
      have h2 := (mul_eq_zero.mp h1).resolve_right (dot_self_pos_of_ne_zero hDI_ne).ne'
      rcases mul_eq_zero.mp h2 with h | h
      · left; linarith
      · right; linarith
    rcases ht1 with rfl | rfl
    · apply hPD_ne; rw [ht]; module
    · apply hPK_ne; rw [ht]; dsimp only [K]; module
  have hcross_QP_TP : cross (Q - P) (T - P) = 0 := by
    have h1 : T - P = (μT - 1) • (P - Q) := by dsimp only [T]; module
    rw [h1, cross_smul_right]
    have h2 : cross (Q - P) (P - Q) = 0 := by
      rw [show P - Q = (-1 : ℝ) • (Q - P) by module, cross_smul_right, cross_self, mul_zero]
    rw [h2, mul_zero]
  have hcross_SP_TP : cross (S - P) (T - P) = 0 := by
    have : T - P = (S - P) - (S - T) := by module
    rw [this]; simp only [cross, PiLp.sub_apply] at hcross_ST_SP ⊢; linarith
  have hTP_ne' : T - P ≠ 0 := sub_ne_zero.mpr hTP_ne
  have hcross_QP_SP : cross (Q - P) (S - P) = 0 :=
    cross_of_cross_eq_zero hTP_ne' hcross_QP_TP hcross_SP_TP
  have hcross_SP_LP : cross (L - P) (S - P) = 0 := by
    have hLP : L - P = -(P - L) := by module
    have hSP : S - P = (S - L) - (P - L) := by module
    rw [hLP, hSP]; simp only [cross, PiLp.sub_apply, PiLp.neg_apply] at hPLS_col ⊢; linarith
  have hSP_ne' : S - P ≠ 0 := sub_ne_zero.mpr hSP_ne
  have hcross_QP_LP : cross (Q - P) (L - P) = 0 :=
    cross_of_cross_eq_zero hSP_ne' hcross_QP_SP hcross_SP_LP
  exact (onLine_iff_cross hQP.symm).mpr hcross_QP_LP

public theorem imo_2019_p6 : statement := by
  intro A B C I D E F R P Q _hacute hAB_AC hinc ⟨hR_dist, hRD, hR_perp⟩ ⟨hP_dist, hPR, hARP⟩
    ⟨hQP, hPCEQ, hPBFQ⟩
  rw [← dot_eq_inner] at hR_perp
  obtain ⟨hL_onLine, hL_perp, _⟩ :=
    step1_pnk hinc hAB_AC hR_dist hRD hR_perp hP_dist hPR hARP
  have hL_PQ := step3_spt_col hinc hAB_AC hR_dist hRD hR_perp hP_dist hPR hARP hQP hPCEQ hPBFQ
  refine ⟨_, hL_onLine, hL_PQ, ?_⟩
  rw [← dot_eq_inner]
  exact hL_perp

end Imo2019P6
