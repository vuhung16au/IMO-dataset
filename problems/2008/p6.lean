/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2008/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2008P6` -> `Imo2008P6`; `public theorem main`
-> `public theorem imo_2008_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Imo2008P6

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar dot product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Three points are non-collinear when the cross product of two side vectors
is nonzero. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from `X` to the line through `P` and `Q`, expressed with the
planar cross product. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- Strict membership in the triangle with vertices `A,B,C`, expressed by
positive barycentric coordinates summing to `1`. For a non-degenerate
triangle this is exactly strict interior membership. -/
@[expose] public def strictlyInside (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `I` is the incentre of the non-degenerate triangle `ABC` and `r` its
inradius: `I` lies strictly inside the triangle and is at distance `r > 0`
from all three sidelines. -/
@[expose] public noncomputable def isIncircle (I : Plane) (r : ℝ)
    (A B C : Plane) : Prop :=
  noncollinear A B C ∧ 0 < r ∧ strictlyInside I A B C ∧
    lineDist A B I = r ∧ lineDist B C I = r ∧ lineDist C A I = r

/-- The quadrilateral `ABCD` is convex in the cyclic order `A,B,C,D`: the
diagonals `AC` and `BD` cross, i.e. `B,D` lie on opposite sides of `AC` and
`A,C` lie on opposite sides of `BD`. -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  cross (C - A) (B - A) * cross (C - A) (D - A) < 0 ∧
    cross (D - B) (A - B) * cross (D - B) (C - B) < 0

/-- The circle with centre `O` and radius `r` is tangent to the line through
`P` and `Q` at a point of the ray from `P` through `Q` beyond `Q`. The first
condition says that the line is tangent to the circle, and the dot-product
inequality says that the perpendicular foot from `O` to the line has parameter
greater than `1`, hence lies beyond `Q`. -/
@[expose] public noncomputable def tangentBeyond (O : Plane) (r : ℝ)
    (P Q : Plane) : Prop :=
  lineDist P Q O = r ∧
    dot (O - P) (Q - P) > dot (Q - P) (Q - P)

/-- `T` is the external centre of similitude of the two circles with centres
`I₁,I₂` and radii `r₁,r₂`: the two centres and `T` are collinear and the
positive homothety with centre `T` takes `I₁` to `I₂` with ratio `r₂/r₁`.
For unequal radii this point is the intersection of the two common external
tangents. -/
@[expose] public def isExternalSimilicenter (T I₁ I₂ : Plane)
    (r₁ r₂ : ℝ) : Prop :=
  r₁ ≠ r₂ ∧ r₁ • (I₂ - T) = r₂ • (I₁ - T)

/-- Complete statement of IMO 2008 Problem 6.

`ABCD` is a convex quadrilateral with `BA ≠ BC`. The points `I₁,I₂` with
radii `r₁,r₂` are the incircles of triangles `ABC` and `ADC`. There is a
circle with centre `ω` and radius `rω` tangent to the ray `BA` beyond `A`, to
the ray `BC` beyond `C`, and to the lines `AD` and `CD`. The conclusion is
that the intersection `T` of the common external tangents of the two
incircles lies on this circle. As in the classical setting, the intersection
of the two common external tangents is encoded as the external centre of
similitude; when `r₁ = r₂` the external tangents are parallel, so the
conclusion includes `r₁ ≠ r₂`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Plane,
    convexQuadrilateral A B C D →
    dist B A ≠ dist B C →
    ∀ (I₁ : Plane) (r₁ : ℝ) (I₂ : Plane) (r₂ : ℝ),
      isIncircle I₁ r₁ A B C →
      isIncircle I₂ r₂ A D C →
      ∀ (ω : Plane) (rω : ℝ),
        0 < rω →
        tangentBeyond ω rω B A →
        tangentBeyond ω rω B C →
        lineDist A D ω = rω →
        lineDist C D ω = rω →
        ∃ T : Plane,
          dist T ω = rω ∧ isExternalSimilicenter T I₁ I₂ r₁ r₂

/-! ## Proof helpers -/

private noncomputable def mkPlane (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then x else y)

@[simp] private lemma mkPlane_zero (x y : ℝ) : (mkPlane x y) 0 = x := rfl
@[simp] private lemma mkPlane_one (x y : ℝ) : (mkPlane x y) 1 = y := rfl

private lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring
private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring
private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring
private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring
private lemma dot_smul_left (a : ℝ) (u v : Plane) : dot (a • u) v = a * dot u v := by
  simp [dot]; ring
private lemma dot_smul_right (a : ℝ) (u v : Plane) : dot u (a • v) = a * dot u v := by
  simp [dot]; ring
private lemma dot_comm (u v : Plane) : dot u v = dot v u := by simp [dot]; ring
private lemma dot_neg_left (u v : Plane) : dot (-u) v = - dot u v := by simp [dot]; ring
private lemma dot_neg_right (u v : Plane) : dot u (-v) = - dot u v := by simp [dot]; ring
private lemma dot_self_nonneg (u : Plane) : 0 ≤ dot u u := by
  simp only [dot]; nlinarith
private lemma dot_self_pos {u : Plane} (hu : u ≠ 0) : 0 < dot u u := by
  refine lt_of_le_of_ne (dot_self_nonneg u) ?_
  intro h
  apply hu
  have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := by
    simpa [dot, sq] using h.symm
  have hu0 : u 0 = 0 := by nlinarith
  have hu1 : u 1 = 0 := by nlinarith
  exact plane_ext hu0 hu1

private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring
private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring
private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring
private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring
private lemma cross_smul_left (a : ℝ) (u v : Plane) : cross (a • u) v = a * cross u v := by
  simp [cross]; ring
private lemma cross_smul_right (a : ℝ) (u v : Plane) : cross u (a • v) = a * cross u v := by
  simp [cross]; ring
private lemma cross_self (u : Plane) : cross u u = 0 := by simp [cross]; ring
private lemma cross_neg_left (u v : Plane) : cross (-u) v = - cross u v := by simp [cross]; ring
private lemma cross_neg_right (u v : Plane) : cross u (-v) = - cross u v := by simp [cross]; ring
private lemma cross_comm (u v : Plane) : cross u v = - cross v u := by simp [cross]; ring

private lemma dist_sq_eq_dot (x y : Plane) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

private lemma dist_pos_of_ne {x y : Plane} (h : x ≠ y) : 0 < dist x y :=
  dist_pos.mpr h

private lemma lagrange (u v : Plane) :
    dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := by
  simp [dot, cross]; ring

private lemma abs_cross_le (u v : Plane) :
    |cross u v| ≤ √(dot u u) * √(dot v v) := by
  have hsq : cross u v ^ 2 ≤ dot u u * dot v v := by
    rw [← lagrange]; nlinarith [sq_nonneg (dot u v)]
  have h1 : |cross u v| = √(cross u v ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (dot_self_nonneg u)]
  exact Real.sqrt_le_sqrt hsq

private lemma lineDist_symm (P Q X : Plane) : lineDist P Q X = lineDist Q P X := by
  simp only [lineDist, dist_comm P Q]
  have h : cross (P - Q) (X - Q) = - cross (Q - P) (X - P) := by
    simp [cross]; ring
  rw [h, abs_neg]

/-! ## Rigid-motion normalization -/

private noncomputable def toCoord (A e1 e2 : Plane) (s : ℝ) (X : Plane) : Plane :=
  mkPlane (dot (X - A) e1) (s * dot (X - A) e2)

private noncomputable def fromCoord (A e1 e2 : Plane) (s : ℝ) (Y : Plane) : Plane :=
  A + Y 0 • e1 + (s * Y 1) • e2

private lemma toCoord_sub (A e1 e2 : Plane) (s : ℝ) (X Y : Plane) :
    toCoord A e1 e2 s X - toCoord A e1 e2 s Y =
      mkPlane (dot (X - Y) e1) (s * dot (X - Y) e2) := by
  apply plane_ext
  · simp [toCoord, dot]; ring
  · simp [toCoord, dot]; ring

private lemma toCoord_dot (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    (X Y Z W : Plane) :
    dot (toCoord A e1 e2 s X - toCoord A e1 e2 s Y)
        (toCoord A e1 e2 s Z - toCoord A e1 e2 s W) =
      dot (X - Y) (Z - W) := by
  rw [toCoord_sub, toCoord_sub]
  subst he2
  simp only [dot, mkPlane_zero, mkPlane_one, PiLp.sub_apply] at he1 ⊢
  set x0 := X 0 - Y 0
  set x1 := X 1 - Y 1
  set z0 := Z 0 - W 0
  set z1 := Z 1 - W 1
  calc (x0 * e1 0 + x1 * e1 1) * (z0 * e1 0 + z1 * e1 1) +
        s * (x0 * -e1 1 + x1 * e1 0) * (s * (z0 * -e1 1 + z1 * e1 0))
      = (e1 0 * e1 0 + e1 1 * e1 1) * (x0 * z0 + x1 * z1) +
        (s ^ 2 - 1) * (-e1 1 * x0 + e1 0 * x1) * (-e1 1 * z0 + e1 0 * z1) := by ring
    _ = x0 * z0 + x1 * z1 := by rw [he1, hs]; ring

private lemma toCoord_cross (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0))
    (X Y Z W : Plane) :
    cross (toCoord A e1 e2 s X - toCoord A e1 e2 s Y)
          (toCoord A e1 e2 s Z - toCoord A e1 e2 s W) =
      s * cross (X - Y) (Z - W) := by
  rw [toCoord_sub, toCoord_sub]
  subst he2
  simp only [dot, cross, mkPlane_zero, mkPlane_one, PiLp.sub_apply] at he1 ⊢
  set x0 := X 0 - Y 0
  set x1 := X 1 - Y 1
  set z0 := Z 0 - W 0
  set z1 := Z 1 - W 1
  calc (x0 * e1 0 + x1 * e1 1) * (s * (z0 * -e1 1 + z1 * e1 0)) -
        s * (x0 * -e1 1 + x1 * e1 0) * (z0 * e1 0 + z1 * e1 1)
      = s * (e1 0 * e1 0 + e1 1 * e1 1) * (x0 * z1 - x1 * z0) := by ring
    _ = s * (x0 * z1 - x1 * z0) := by rw [he1]; ring

private lemma toCoord_dist (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    (X Y : Plane) :
    dist (toCoord A e1 e2 s X) (toCoord A e1 e2 s Y) = dist X Y := by
  have hsq : dist (toCoord A e1 e2 s X) (toCoord A e1 e2 s Y) ^ 2 = dist X Y ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    exact toCoord_dot A e1 e2 s he1 he2 hs X Y X Y
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma toCoord_lineDist (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    (P Q X : Plane) :
    lineDist (toCoord A e1 e2 s P) (toCoord A e1 e2 s Q) (toCoord A e1 e2 s X) =
      lineDist P Q X := by
  simp only [lineDist]
  rw [toCoord_cross A e1 e2 s he1 he2, toCoord_dist A e1 e2 s he1 he2 hs]
  have habs : |s| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  rw [abs_mul, habs, one_mul]

private lemma toCoord_fromCoord (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    (Y : Plane) :
    toCoord A e1 e2 s (fromCoord A e1 e2 s Y) = Y := by
  subst he2
  apply plane_ext
  · simp only [toCoord, fromCoord, dot, mkPlane_zero, mkPlane_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he1 ⊢
    calc (A 0 + Y 0 * e1 0 + s * Y 1 * -e1 1 - A 0) * e1 0 +
          (A 1 + Y 0 * e1 1 + s * Y 1 * e1 0 - A 1) * e1 1
        = Y 0 * (e1 0 * e1 0 + e1 1 * e1 1) := by ring
      _ = Y 0 := by rw [he1, mul_one]
  · simp only [toCoord, fromCoord, dot, mkPlane_zero, mkPlane_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he1 ⊢
    calc s * ((A 0 + Y 0 * e1 0 + s * Y 1 * -e1 1 - A 0) * -e1 1 +
          (A 1 + Y 0 * e1 1 + s * Y 1 * e1 0 - A 1) * e1 0)
        = s ^ 2 * Y 1 * (e1 0 * e1 0 + e1 1 * e1 1) := by ring
      _ = Y 1 := by rw [hs, he1, one_mul, mul_one]

private lemma fromCoord_toCoord (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    (X : Plane) :
    fromCoord A e1 e2 s (toCoord A e1 e2 s X) = X := by
  subst he2
  apply plane_ext
  · simp only [toCoord, fromCoord, dot, mkPlane_zero, mkPlane_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he1 ⊢
    calc A 0 + ((X 0 - A 0) * e1 0 + (X 1 - A 1) * e1 1) * e1 0 +
          s * (s * ((X 0 - A 0) * -e1 1 + (X 1 - A 1) * e1 0)) * -e1 1
        = A 0 + (X 0 - A 0) * (e1 0 * e1 0 + e1 1 * e1 1) +
          (s ^ 2 - 1) * ((X 0 - A 0) * e1 1 * e1 1 - (X 1 - A 1) * e1 0 * e1 1) := by ring
      _ = X 0 := by rw [he1, hs]; ring
  · simp only [toCoord, fromCoord, dot, mkPlane_zero, mkPlane_one,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at he1 ⊢
    calc A 1 + ((X 0 - A 0) * e1 0 + (X 1 - A 1) * e1 1) * e1 1 +
          s * (s * ((X 0 - A 0) * -e1 1 + (X 1 - A 1) * e1 0)) * e1 0
        = A 1 + (X 1 - A 1) * (e1 0 * e1 0 + e1 1 * e1 1) +
          (s ^ 2 - 1) * ((X 1 - A 1) * e1 0 * e1 0 - (X 0 - A 0) * e1 1 * e1 0) := by ring
      _ = X 1 := by rw [he1, hs]; ring

private lemma toCoord_affine (A e1 e2 : Plane) (s : ℝ)
    {α β γ : ℝ} (hsum : α + β + γ = 1) (X Y Z : Plane) :
    toCoord A e1 e2 s (α • X + β • Y + γ • Z) =
      α • toCoord A e1 e2 s X + β • toCoord A e1 e2 s Y + γ • toCoord A e1 e2 s Z := by
  apply plane_ext
  · simp only [toCoord, dot, mkPlane_zero,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    have hA0 : A 0 = (α + β + γ) * A 0 := by rw [hsum, one_mul]
    have hA1 : A 1 = (α + β + γ) * A 1 := by rw [hsum, one_mul]
    conv_lhs => rw [hA0, hA1]
    ring
  · simp only [toCoord, dot, mkPlane_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    have hA0 : A 0 = (α + β + γ) * A 0 := by rw [hsum, one_mul]
    have hA1 : A 1 = (α + β + γ) * A 1 := by rw [hsum, one_mul]
    conv_lhs => rw [hA0, hA1]
    ring

private lemma toCoord_noncollinear (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    {P Q R : Plane} (h : noncollinear P Q R) :
    noncollinear (toCoord A e1 e2 s P) (toCoord A e1 e2 s Q) (toCoord A e1 e2 s R) := by
  simp only [noncollinear] at h ⊢
  rw [toCoord_cross A e1 e2 s he1 he2]
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  exact mul_ne_zero hs0 h

private lemma toCoord_strictlyInside (A e1 e2 : Plane) (s : ℝ)
    {P X Y Z : Plane} (h : strictlyInside P X Y Z) :
    strictlyInside (toCoord A e1 e2 s P) (toCoord A e1 e2 s X)
      (toCoord A e1 e2 s Y) (toCoord A e1 e2 s Z) := by
  rcases h with ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩
  refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
  rw [hP, toCoord_affine A e1 e2 s hsum]

private lemma toCoord_isIncircle (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    {I X Y Z : Plane} {r : ℝ} (h : isIncircle I r X Y Z) :
    isIncircle (toCoord A e1 e2 s I) r (toCoord A e1 e2 s X)
      (toCoord A e1 e2 s Y) (toCoord A e1 e2 s Z) := by
  rcases h with ⟨hnc, hr, hsi, h1, h2, h3⟩
  refine ⟨toCoord_noncollinear A e1 e2 s he1 he2 hs hnc, hr,
    toCoord_strictlyInside A e1 e2 s hsi, ?_, ?_, ?_⟩
  · rw [toCoord_lineDist A e1 e2 s he1 he2 hs, h1]
  · rw [toCoord_lineDist A e1 e2 s he1 he2 hs, h2]
  · rw [toCoord_lineDist A e1 e2 s he1 he2 hs, h3]

private lemma toCoord_convexQuadrilateral (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    {P Q R S : Plane} (h : convexQuadrilateral P Q R S) :
    convexQuadrilateral (toCoord A e1 e2 s P) (toCoord A e1 e2 s Q)
      (toCoord A e1 e2 s R) (toCoord A e1 e2 s S) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [toCoord_cross A e1 e2 s he1 he2, toCoord_cross A e1 e2 s he1 he2]
    have hmul : (s * cross (R - P) (Q - P)) * (s * cross (R - P) (S - P)) =
        s ^ 2 * (cross (R - P) (Q - P) * cross (R - P) (S - P)) := by ring
    rw [hmul, hs, one_mul]; exact h1
  · rw [toCoord_cross A e1 e2 s he1 he2, toCoord_cross A e1 e2 s he1 he2]
    have hmul : (s * cross (S - Q) (P - Q)) * (s * cross (S - Q) (R - Q)) =
        s ^ 2 * (cross (S - Q) (P - Q) * cross (S - Q) (R - Q)) := by ring
    rw [hmul, hs, one_mul]; exact h2

private lemma toCoord_tangentBeyond (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    {O P Q : Plane} {r : ℝ} (h : tangentBeyond O r P Q) :
    tangentBeyond (toCoord A e1 e2 s O) r (toCoord A e1 e2 s P) (toCoord A e1 e2 s Q) := by
  rcases h with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [toCoord_lineDist A e1 e2 s he1 he2 hs, h1]
  · rw [toCoord_dot A e1 e2 s he1 he2 hs, toCoord_dot A e1 e2 s he1 he2 hs]; exact h2

private lemma fromCoord_isExternalSimilicenter (A e1 e2 : Plane) (s : ℝ)
    (he1 : dot e1 e1 = 1) (he2 : e2 = mkPlane (- e1 1) (e1 0)) (hs : s ^ 2 = 1)
    {T' I₁ I₂ : Plane} {r₁ r₂ : ℝ}
    (h : isExternalSimilicenter T' (toCoord A e1 e2 s I₁) (toCoord A e1 e2 s I₂) r₁ r₂) :
    isExternalSimilicenter (fromCoord A e1 e2 s T') I₁ I₂ r₁ r₂ := by
  rcases h with ⟨hne, heq⟩
  refine ⟨hne, ?_⟩
  set T := fromCoord A e1 e2 s T'
  have hT' : toCoord A e1 e2 s T = T' := toCoord_fromCoord A e1 e2 s he1 he2 hs T'
  rw [← hT'] at heq
  have hdiff : toCoord A e1 e2 s (A + r₁ • (I₂ - T)) - toCoord A e1 e2 s A =
      toCoord A e1 e2 s (A + r₂ • (I₁ - T)) - toCoord A e1 e2 s A := by
    rw [toCoord_sub, toCoord_sub]
    have eL : A + r₁ • (I₂ - T) - A = r₁ • (I₂ - T) := by abel
    have eR : A + r₂ • (I₁ - T) - A = r₂ • (I₁ - T) := by abel
    rw [eL, eR]
    apply plane_ext
    · simp only [mkPlane_zero, dot_smul_left]
      have h0 := congrArg (fun p : Plane => p 0) heq
      simp only [PiLp.smul_apply, smul_eq_mul] at h0
      have h0' : r₁ * (toCoord A e1 e2 s I₂ - toCoord A e1 e2 s T) 0 =
          r₂ * (toCoord A e1 e2 s I₁ - toCoord A e1 e2 s T) 0 := h0
      rw [toCoord_sub, toCoord_sub, mkPlane_zero, mkPlane_zero] at h0'
      exact h0'
    · simp only [mkPlane_one, dot_smul_left]
      have h1 := congrArg (fun p : Plane => p 1) heq
      simp only [PiLp.smul_apply, smul_eq_mul] at h1
      have h1' : r₁ * (toCoord A e1 e2 s I₂ - toCoord A e1 e2 s T) 1 =
          r₂ * (toCoord A e1 e2 s I₁ - toCoord A e1 e2 s T) 1 := h1
      rw [toCoord_sub, toCoord_sub, mkPlane_one, mkPlane_one] at h1'
      linarith
  have h_eq : toCoord A e1 e2 s (A + r₁ • (I₂ - T)) = toCoord A e1 e2 s (A + r₂ • (I₁ - T)) :=
    sub_left_inj.mp hdiff
  have hinj := congrArg (fromCoord A e1 e2 s) h_eq
  rw [fromCoord_toCoord A e1 e2 s he1 he2 hs, fromCoord_toCoord A e1 e2 s he1 he2 hs] at hinj
  exact add_left_cancel hinj

/-! ## Angle bisector and tangent length helpers -/

private lemma basis_decomp (u v w : Plane) (huv : cross u v ≠ 0) :
    w = (cross w v / cross u v) • u + (cross u w / cross u v) • v := by
  have huv' : v 1 * u 0 - v 0 * u 1 ≠ 0 := by
    intro h; apply huv; simp only [cross]; linarith
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross] at huv ⊢
    field_simp [huv, huv']
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross] at huv ⊢
    field_simp [huv, huv']
    ring

private lemma bisector_pos (u v w : Plane) (huv : cross u v ≠ 0)
    (r : ℝ)
    (hu : |cross u w| = r) (hv : |cross v w| = r)
    (hsu : 0 < cross u w * cross u v) (hsv : 0 < cross v w * cross v u) :
    w = (r / |cross u v|) • (u + v) := by
  have hdecomp := basis_decomp u v w huv
  have hvu : cross v u = - cross u v := cross_comm v u
  have hwv : cross w v = - cross v w := cross_comm w v
  have hβ_pos : 0 < cross u w / cross u v := by
    have hsq : 0 < cross u v ^ 2 := sq_pos_of_ne_zero huv
    rw [show cross u w / cross u v = (cross u w * cross u v) / cross u v ^ 2 by field_simp [huv]]
    exact div_pos hsu hsq
  have hα_pos : 0 < cross w v / cross u v := by
    have hsq : 0 < cross u v ^ 2 := sq_pos_of_ne_zero huv
    rw [hwv, show -cross v w / cross u v = (cross v w * cross v u) / cross u v ^ 2 by
      rw [hvu]; field_simp [huv]]
    exact div_pos hsv hsq
  have hβ_eq : cross u w / cross u v = r / |cross u v| := by
    have habs : |cross u w / cross u v| = r / |cross u v| := by
      rw [abs_div, hu]
    rwa [abs_of_pos hβ_pos] at habs
  have hα_eq : cross w v / cross u v = r / |cross u v| := by
    have habs : |cross w v / cross u v| = r / |cross u v| := by
      rw [abs_div, hwv, abs_neg, hv]
    rwa [abs_of_pos hα_pos] at habs
  rw [hdecomp, hα_eq, hβ_eq, smul_add]

private lemma bisector_of_pos_dots (u v w : Plane)
    (huu : dot u u = 1) (hvv : dot v v = 1) (huv : cross u v ≠ 0)
    (r : ℝ)
    (hu : |cross u w| = r) (hv : |cross v w| = r)
    (hdu : 0 < dot w u) (hdv : 0 < dot w v) :
    w = (r / |cross u v|) • (u + v) := by
  have hdecomp := basis_decomp u v w huv
  set α := cross w v / cross u v
  set β := cross u w / cross u v
  have hα_abs : |α| = r / |cross u v| := by
    dsimp [α]; rw [abs_div, cross_comm w v, abs_neg, hv]
  have hβ_abs : |β| = r / |cross u v| := by
    dsimp [β]; rw [abs_div, hu]
  have hαβ_abs : |α| = |β| := hα_abs.trans hβ_abs.symm
  have hduv_lt : |dot u v| < 1 := by
    have hsq : dot u v ^ 2 < 1 := by
      have hlag := lagrange u v
      rw [huu, hvv, one_mul] at hlag
      have hpos : 0 < cross u v ^ 2 := sq_pos_of_ne_zero huv
      linarith
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]
    linarith
  have h1m : 0 < 1 - dot u v := by linarith [(abs_lt.mp hduv_lt).2]
  have h1p : 0 < 1 + dot u v := by linarith [(abs_lt.mp hduv_lt).1]
  have hdot_u : dot w u = α + β * dot u v := by
    conv_lhs => rw [hdecomp]
    rw [dot_add_left, dot_smul_left, dot_smul_left, huu, dot_comm v u]
    ring
  have hdot_v : dot w v = α * dot u v + β := by
    conv_lhs => rw [hdecomp]
    rw [dot_add_left, dot_smul_left, dot_smul_left, hvv]
    ring
  have hαβ : α = β := by
    rcases abs_eq_abs.mp hαβ_abs with h | h
    · exact h
    · exfalso
      have hs1 : dot w u = α * (1 - dot u v) := by rw [hdot_u, h]; ring
      have hs2 : dot w v = - α * (1 - dot u v) := by rw [hdot_v, h]; ring
      have hsum : dot w u + dot w v = 0 := by linarith
      linarith
  have hα_pos : 0 < α := by
    have hwu : dot w u = α * (1 + dot u v) := by rw [hdot_u, ← hαβ]; ring
    nlinarith
  have hα_eq : α = r / |cross u v| := by rwa [abs_of_pos hα_pos] at hα_abs
  rw [hdecomp, ← hαβ, hα_eq, smul_add]

private lemma tangent_diff (P Q ω : Plane) (rω : ℝ)
    (hPQ : P ≠ Q) (ht : tangentBeyond ω rω P Q) :
    √(dist P ω ^ 2 - rω ^ 2) - √(dist Q ω ^ 2 - rω ^ 2) = dist P Q := by
  rcases ht with ⟨hdist, hdot⟩
  have hdpos : 0 < dist P Q := dist_pos_of_ne hPQ
  have hdne : dist P Q ≠ 0 := hdpos.ne'
  set d := dist P Q
  have hd_dot : dot (Q - P) (Q - P) = d ^ 2 := by
    dsimp [d]; rw [dist_sq_eq_dot]
    simp [dot]; ring
  have hcross_sq : cross (Q - P) (ω - P) ^ 2 = (rω * d) ^ 2 := by
    have h := hdist
    simp only [lineDist] at h
    have h1 : |cross (Q - P) (ω - P)| = rω * d := by
      dsimp [d]; rw [← h, div_mul_cancel₀ _ hdne]
    rw [← sq_abs (cross (Q - P) (ω - P)), h1]
  have hlagP : cross (Q - P) (ω - P) ^ 2 + dot (Q - P) (ω - P) ^ 2 =
      d ^ 2 * dist P ω ^ 2 := by
    have h := lagrange (Q - P) (ω - P)
    rw [hd_dot] at h
    have hP : dot (ω - P) (ω - P) = dist P ω ^ 2 := by
      rw [dist_sq_eq_dot]; simp [dot]; ring
    rw [hP] at h
    linarith
  have hlagQ : cross (Q - P) (ω - Q) ^ 2 + dot (Q - P) (ω - Q) ^ 2 =
      d ^ 2 * dist Q ω ^ 2 := by
    have h := lagrange (Q - P) (ω - Q)
    rw [hd_dot] at h
    have hQ : dot (ω - Q) (ω - Q) = dist Q ω ^ 2 := by
      rw [dist_sq_eq_dot]; simp [dot]; ring
    rw [hQ] at h
    linarith
  have hcrossQ : cross (Q - P) (ω - Q) = cross (Q - P) (ω - P) := by
    simp [cross]; ring
  have hdotP_pos : d ^ 2 < dot (Q - P) (ω - P) := by
    rw [← hd_dot, dot_comm (Q - P) (ω - P)]; exact hdot
  have hdotQ_def : dot (Q - P) (ω - Q) = dot (Q - P) (ω - P) - d ^ 2 := by
    rw [← hd_dot]; simp [dot]; ring
  have hdotQ_pos : 0 < dot (Q - P) (ω - Q) := by linarith
  have hsqP : (d * √(dist P ω ^ 2 - rω ^ 2)) ^ 2 = dot (Q - P) (ω - P) ^ 2 := by
    have hge : rω ^ 2 ≤ dist P ω ^ 2 := by
      nlinarith [sq_nonneg (dot (Q - P) (ω - P)), sq_pos_of_ne_zero hdne]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hge)]
    linarith
  have hsqQ : (d * √(dist Q ω ^ 2 - rω ^ 2)) ^ 2 = dot (Q - P) (ω - Q) ^ 2 := by
    rw [hcrossQ] at hlagQ
    have hge : rω ^ 2 ≤ dist Q ω ^ 2 := by
      nlinarith [sq_nonneg (dot (Q - P) (ω - Q)), sq_pos_of_ne_zero hdne]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hge)]
    linarith
  have heqP : d * √(dist P ω ^ 2 - rω ^ 2) = dot (Q - P) (ω - P) := by
    refine (sq_eq_sq₀ (mul_nonneg hdpos.le (Real.sqrt_nonneg _)) (by nlinarith)).mp hsqP
  have heqQ : d * √(dist Q ω ^ 2 - rω ^ 2) = dot (Q - P) (ω - Q) := by
    refine (sq_eq_sq₀ (mul_nonneg hdpos.le (Real.sqrt_nonneg _)) hdotQ_pos.le).mp hsqQ
  have hdiff : d * (√(dist P ω ^ 2 - rω ^ 2) - √(dist Q ω ^ 2 - rω ^ 2)) = d * d := by
    linarith
  exact mul_left_cancel₀ hdne hdiff

private lemma unitVec_dot {P Q : Plane} (hPQ : P ≠ Q) :
    dot ((1 / dist P Q) • (Q - P)) ((1 / dist P Q) • (Q - P)) = 1 := by
  have hd : dist P Q ≠ 0 := (dist_pos_of_ne hPQ).ne'
  rw [dot_smul_left, dot_smul_right]
  have hsq : dot (Q - P) (Q - P) = dist P Q ^ 2 := by
    rw [dist_sq_eq_dot]; simp [dot]; ring
  rw [hsq]
  field_simp [hd]

private lemma abs_cross_unitVec {P Q X : Plane} (hPQ : P ≠ Q) :
    |cross ((1 / dist P Q) • (Q - P)) (X - P)| = lineDist P Q X := by
  have hd : 0 < dist P Q := dist_pos_of_ne hPQ
  rw [cross_smul_left, abs_mul, abs_of_pos (one_div_pos.mpr hd), lineDist]
  ring

private lemma ray_side_neg_of_tangent {P Q R ω : Plane} {rω : ℝ}
    (hrω : 0 < rω) (hPQ : P ≠ Q) (hQR : Q ≠ R)
    (hcross_pos : 0 < cross (R - Q) (P - Q))
    (hdQR : lineDist Q R ω = rω)
    (ht : tangentBeyond ω rω P Q) :
    cross (R - Q) (ω - Q) < 0 := by
  rcases ht with ⟨hdPQ, hdotPQ⟩
  have hPQ_pos : 0 < dot (Q - P) (Q - P) := by
    rw [← dist_sq_eq_dot Q P]
    exact sq_pos_of_ne_zero (dist_pos_of_ne hPQ.symm).ne'
  set t := dot (ω - P) (Q - P) / dot (Q - P) (Q - P)
  have ht_gt : 1 < t := (one_lt_div hPQ_pos).mpr hdotPQ
  set K := P + t • (Q - P)
  have hK_sub : K - Q = (t - 1) • (Q - P) := by dsimp [K]; module
  have hωK_dot : dot (ω - K) (Q - P) = 0 := by
    have e : ω - K = (ω - P) - t • (Q - P) := by dsimp [K]; abel
    rw [e, dot_sub_left, dot_smul_left]
    dsimp [t]
    field_simp [hPQ_pos.ne']
    ring
  have hωK_cross : cross (Q - P) (ω - K) = cross (Q - P) (ω - P) := by
    have e : ω - K = (ω - P) - t • (Q - P) := by dsimp [K]; abel
    rw [e, cross_sub_right, cross_smul_right, cross_self, mul_zero, sub_zero]
  have hdistK : dist K ω = rω := by
    have hlag := lagrange (Q - P) (ω - K)
    rw [dot_comm (Q - P) (ω - K), hωK_dot, hωK_cross] at hlag
    have h1 : |cross (Q - P) (ω - P)| = rω * dist P Q := by
      simp only [lineDist] at hdPQ
      rw [← hdPQ, div_mul_cancel₀ _ (dist_pos_of_ne hPQ).ne']
    have h2 : cross (Q - P) (ω - P) ^ 2 = (rω * dist P Q) ^ 2 := by
      rw [← sq_abs, h1]
    have hd_dot : dot (Q - P) (Q - P) = dist P Q ^ 2 := by
      rw [dist_sq_eq_dot]; simp [dot]; ring
    have hK_dot : dot (ω - K) (ω - K) = dist K ω ^ 2 := by
      rw [dist_sq_eq_dot]; simp [dot]; ring
    rw [hd_dot, hK_dot, h2] at hlag
    have hsq : dist K ω ^ 2 = rω ^ 2 := by
      have hd2 : dist P Q ^ 2 ≠ 0 := pow_ne_zero 2 (dist_pos_of_ne hPQ).ne'
      exact mul_left_cancel₀ hd2 (by linarith only [hlag])
    exact (sq_eq_sq₀ dist_nonneg hrω.le).mp hsq
  have hcs : |cross (R - Q) (ω - K)| ≤ |cross (R - Q) (ω - Q)| := by
    have h1 := abs_cross_le (R - Q) (ω - K)
    have hR : √(dot (R - Q) (R - Q)) = dist Q R := by
      rw [← dist_sq_eq_dot R Q, Real.sqrt_sq dist_nonneg, dist_comm]
    have hK : √(dot (ω - K) (ω - K)) = rω := by
      rw [← dist_sq_eq_dot ω K, Real.sqrt_sq dist_nonneg, dist_comm, hdistK]
    rw [hR, hK] at h1
    have h2 : |cross (R - Q) (ω - Q)| = rω * dist Q R := by
      simp only [lineDist] at hdQR
      rw [← hdQR, div_mul_cancel₀ _ (dist_pos_of_ne hQR).ne']
    linarith only [h1, h2]
  have hsplit : cross (R - Q) (ω - Q) = cross (R - Q) (ω - K) + cross (R - Q) (K - Q) := by
    have e : ω - Q = (ω - K) + (K - Q) := by abel
    rw [e, cross_add_right]
  have hKQ_neg : cross (R - Q) (K - Q) < 0 := by
    rw [hK_sub, cross_smul_right, show Q - P = -(P - Q) by abel, cross_neg_right]
    nlinarith only [ht_gt, hcross_pos]
  by_contra hge
  push Not at hge
  rw [abs_of_nonneg hge] at hcs
  have hle := (abs_le.mp hcs).2
  linarith only [hsplit, hKQ_neg, hle]

private lemma ray_side_pos_of_tangent {P Q R ω : Plane} {rω : ℝ}
    (hrω : 0 < rω) (hPQ : P ≠ Q) (hQR : Q ≠ R)
    (hcross_neg : cross (R - Q) (P - Q) < 0)
    (hdQR : lineDist Q R ω = rω)
    (ht : tangentBeyond ω rω P Q) :
    0 < cross (R - Q) (ω - Q) := by
  let f : Plane → Plane := fun X => mkPlane (X 0) (- X 1)
  have hf_cross : ∀ X Y Z W : Plane, cross (f X - f Y) (f Z - f W) = - cross (X - Y) (Z - W) := by
    intro X Y Z W; simp [f, cross]; ring
  have hf_dot : ∀ X Y Z W : Plane, dot (f X - f Y) (f Z - f W) = dot (X - Y) (Z - W) := by
    intro X Y Z W; simp [f, dot]; ring
  have hf_dist : ∀ X Y : Plane, dist (f X) (f Y) = dist X Y := by
    intro X Y
    have hsq : dist (f X) (f Y) ^ 2 = dist X Y ^ 2 := by
      rw [dist_sq_eq_dot, dist_sq_eq_dot, hf_dot]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hf_ne : ∀ {X Y : Plane}, X ≠ Y → f X ≠ f Y := by
    intro X Y hne heq
    apply hne
    apply plane_ext
    · have h0 := congrArg (fun p : Plane => p 0) heq; simpa [f] using h0
    · have h1 := congrArg (fun p : Plane => p 1) heq; simp [f] at h1; linarith
  have hres := ray_side_neg_of_tangent (P := f P) (Q := f Q) (R := f R) (ω := f ω) hrω
    (hf_ne hPQ) (hf_ne hQR) (by rw [hf_cross]; linarith)
    (by simp only [lineDist, hf_cross, abs_neg, hf_dist]; exact hdQR)
    ⟨by simp only [lineDist, hf_cross, abs_neg, hf_dist]; exact ht.1,
     by rw [hf_dot, hf_dot]; exact ht.2⟩
  rw [hf_cross] at hres
  linarith

private lemma normalized_case
    {c bx by_ dx dy : ℝ}
    (hc : 0 < c) (hby : 0 < by_) (hdy : dy < 0)
    (A B C D : Plane)
    (hA : A = mkPlane 0 0) (hB : B = mkPlane bx by_)
    (hC : C = mkPlane c 0) (hD : D = mkPlane dx dy)
    (hconv : convexQuadrilateral A B C D)
    (hBne : dist B A ≠ dist B C)
    (I₁ : Plane) (r₁ : ℝ) (I₂ : Plane) (r₂ : ℝ)
    (hI₁ : isIncircle I₁ r₁ A B C)
    (hI₂ : isIncircle I₂ r₂ A D C)
    (ω : Plane) (rω : ℝ) (hrω : 0 < rω)
    (htA : tangentBeyond ω rω B A)
    (htC : tangentBeyond ω rω B C)
    (hdAD : lineDist A D ω = rω)
    (hdCD : lineDist C D ω = rω) :
    ∃ T : Plane, dist T ω = rω ∧ isExternalSimilicenter T I₁ I₂ r₁ r₂ := by
  subst hA; subst hB; subst hC; subst hD
  have hAC : mkPlane 0 0 ≠ mkPlane c 0 := by
    intro h; have h0 := congrArg (fun p : Plane => p 0) h; simp at h0; linarith
  have hBA : mkPlane bx by_ ≠ mkPlane 0 0 := by
    intro h; have h1 := congrArg (fun p : Plane => p 1) h; simp at h1; linarith
  have hBC : mkPlane bx by_ ≠ mkPlane c 0 := by
    intro h; have h1 := congrArg (fun p : Plane => p 1) h; simp at h1; linarith
  have hDA : mkPlane dx dy ≠ mkPlane 0 0 := by
    intro h; have h1 := congrArg (fun p : Plane => p 1) h; simp at h1; linarith
  have hDC : mkPlane dx dy ≠ mkPlane c 0 := by
    intro h; have h1 := congrArg (fun p : Plane => p 1) h; simp at h1; linarith
  have hAB : mkPlane 0 0 ≠ mkPlane bx by_ := hBA.symm
  have hCB : mkPlane c 0 ≠ mkPlane bx by_ := hBC.symm
  have hAD : mkPlane 0 0 ≠ mkPlane dx dy := hDA.symm
  have hCD : mkPlane c 0 ≠ mkPlane dx dy := hDC.symm
  have hCA : mkPlane c 0 ≠ mkPlane 0 0 := hAC.symm
  -- Cross product signs from convexity
  have hDB_AB_lt : cross (mkPlane dx dy - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) < 0 := by
    have hdiff : cross (mkPlane dx dy - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) -
        cross (mkPlane dx dy - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) = c * (by_ - dy) := by
      simp [cross]; ring
    have hpos : 0 < c * (by_ - dy) := mul_pos hc (by linarith)
    nlinarith [hconv.2]
  have hDB_CB_pos : 0 < cross (mkPlane dx dy - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) := by
    nlinarith [hconv.2]
  have hDA_BA_pos : 0 < cross (mkPlane dx dy - mkPlane 0 0) (mkPlane bx by_ - mkPlane 0 0) := by
    have h : cross (mkPlane dx dy - mkPlane 0 0) (mkPlane bx by_ - mkPlane 0 0) =
        - cross (mkPlane dx dy - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) := by
      simp [cross]; ring
    linarith
  have hDC_BC_lt : cross (mkPlane dx dy - mkPlane c 0) (mkPlane bx by_ - mkPlane c 0) < 0 := by
    have h : cross (mkPlane dx dy - mkPlane c 0) (mkPlane bx by_ - mkPlane c 0) =
        - cross (mkPlane dx dy - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) := by
      simp [cross]; ring
    linarith
  have hDA_CA_pos : 0 < cross (mkPlane dx dy - mkPlane 0 0) (mkPlane c 0 - mkPlane 0 0) := by
    simp [cross]; nlinarith
  have hDC_AC_lt : cross (mkPlane dx dy - mkPlane c 0) (mkPlane 0 0 - mkPlane c 0) < 0 := by
    simp [cross]; nlinarith
  -- Unit vectors at B and D
  set uBA := (1 / dist (mkPlane bx by_) (mkPlane 0 0)) • (mkPlane 0 0 - mkPlane bx by_)
  set uBC := (1 / dist (mkPlane bx by_) (mkPlane c 0)) • (mkPlane c 0 - mkPlane bx by_)
  set uDA := (1 / dist (mkPlane dx dy) (mkPlane 0 0)) • (mkPlane 0 0 - mkPlane dx dy)
  set uDC := (1 / dist (mkPlane dx dy) (mkPlane c 0)) • (mkPlane c 0 - mkPlane dx dy)
  have huBA : dot uBA uBA = 1 := unitVec_dot hBA
  have huBC : dot uBC uBC = 1 := unitVec_dot hBC
  have huDA : dot uDA uDA = 1 := unitVec_dot hDA
  have huDC : dot uDC uDC = 1 := unitVec_dot hDC
  have hBA_BC_pos : 0 < cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) := by
    simp [cross]; nlinarith only [hc, hby]
  have huB_cross : cross uBA uBC ≠ 0 := by
    dsimp [uBA, uBC]; rw [cross_smul_left, cross_smul_right]
    exact ne_of_gt (mul_pos (one_div_pos.mpr (dist_pos_of_ne hBA))
      (mul_pos (one_div_pos.mpr (dist_pos_of_ne hBC)) hBA_BC_pos))
  have hDA_DC_lt : cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) < 0 := by
    simp [cross]; nlinarith only [hc, hdy]
  have huD_cross : cross uDA uDC ≠ 0 := by
    dsimp [uDA, uDC]; rw [cross_smul_left, cross_smul_right]
    have h1 : 0 < (1 / dist (mkPlane dx dy) (mkPlane 0 0)) := one_div_pos.mpr (dist_pos_of_ne hDA)
    have h2 : 0 < (1 / dist (mkPlane dx dy) (mkPlane c 0)) := one_div_pos.mpr (dist_pos_of_ne hDC)
    exact mul_neg_of_pos_of_neg h1 (mul_neg_of_pos_of_neg h2 hDA_DC_lt) |>.ne
  -- Bisector relations at B
  rcases hI₁ with ⟨_, hr₁, hsi₁, hdAB₁, hdBC₁, hdCA₁⟩
  rcases hI₂ with ⟨_, hr₂, hsi₂, hdAD₂, hdDC₂, hdCA₂⟩
  have hω_B : ω - mkPlane bx by_ = (rω / |cross uBA uBC|) • (uBA + uBC) := by
    refine bisector_of_pos_dots uBA uBC (ω - mkPlane bx by_) huBA huBC huB_cross rω ?_ ?_ ?_ ?_
    · rw [abs_cross_unitVec hBA]; exact htA.1
    · rw [abs_cross_unitVec hBC]; exact htC.1
    · dsimp [uBA]; rw [dot_smul_right]
      have hpos : 0 < dot (ω - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) := by
        have hdd : 0 < dot (mkPlane 0 0 - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) := by
          rw [← dist_sq_eq_dot (mkPlane 0 0) (mkPlane bx by_)]
          exact sq_pos_of_ne_zero (dist_pos_of_ne hAB).ne'
        linarith [htA.2]
      exact mul_pos (one_div_pos.mpr (dist_pos_of_ne hBA)) hpos
    · dsimp [uBC]; rw [dot_smul_right]
      have hpos : 0 < dot (ω - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) := by
        have hdd : 0 < dot (mkPlane c 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) := by
          rw [← dist_sq_eq_dot (mkPlane c 0) (mkPlane bx by_)]
          exact sq_pos_of_ne_zero (dist_pos_of_ne hCB).ne'
        linarith [htC.2]
      exact mul_pos (one_div_pos.mpr (dist_pos_of_ne hBC)) hpos
  have hI₁_B : I₁ - mkPlane bx by_ = (r₁ / |cross uBA uBC|) • (uBA + uBC) := by
    rcases hsi₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hI₁_eq⟩
    have hsub : I₁ - mkPlane bx by_ =
        α₁ • (mkPlane 0 0 - mkPlane bx by_) + γ₁ • (mkPlane c 0 - mkPlane bx by_) := by
      have hβ₁_eq : β₁ = 1 - α₁ - γ₁ := by linarith only [hsum₁]
      rw [hI₁_eq, hβ₁_eq]
      apply plane_ext <;>
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mkPlane_zero, mkPlane_one] <;> ring
    refine bisector_pos uBA uBC (I₁ - mkPlane bx by_) huB_cross r₁ ?_ ?_ ?_ ?_
    · rw [abs_cross_unitVec hBA, lineDist_symm]; exact hdAB₁
    · rw [abs_cross_unitVec hBC]; exact hdBC₁
    · dsimp [uBA, uBC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, hsub,
        cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add]
      have hd1 : 0 < 1 / dist (mkPlane bx by_) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hBA)
      have hd2 : 0 < 1 / dist (mkPlane bx by_) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hBC)
      have hsq : 0 < cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) ^ 2 :=
        sq_pos_of_ne_zero hBA_BC_pos.ne'
      have hprod : 1 / dist (mkPlane bx by_) (mkPlane 0 0) *
          (γ₁ * cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_)) *
          (1 / dist (mkPlane bx by_) (mkPlane 0 0) *
            (1 / dist (mkPlane bx by_) (mkPlane c 0) *
              cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_))) =
          (1 / dist (mkPlane bx by_) (mkPlane 0 0)) ^ 2 *
          (1 / dist (mkPlane bx by_) (mkPlane c 0)) * γ₁ *
          cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) ^ 2 := by ring
      rw [hprod]
      positivity
    · dsimp [uBA, uBC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, hsub,
        cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero,
        cross_comm (mkPlane c 0 - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_)]
      have hd1 : 0 < 1 / dist (mkPlane bx by_) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hBA)
      have hd2 : 0 < 1 / dist (mkPlane bx by_) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hBC)
      have hsq : 0 < cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) ^ 2 :=
        sq_pos_of_ne_zero hBA_BC_pos.ne'
      have hprod : 1 / dist (mkPlane bx by_) (mkPlane c 0) *
          (α₁ * -cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_)) *
          (1 / dist (mkPlane bx by_) (mkPlane c 0) *
            (1 / dist (mkPlane bx by_) (mkPlane 0 0) *
              -cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_))) =
          (1 / dist (mkPlane bx by_) (mkPlane c 0)) ^ 2 *
          (1 / dist (mkPlane bx by_) (mkPlane 0 0)) * α₁ *
          cross (mkPlane 0 0 - mkPlane bx by_) (mkPlane c 0 - mkPlane bx by_) ^ 2 := by ring
      rw [hprod]
      positivity
  have hr₁ω_B : r₁ • (ω - mkPlane bx by_) = rω • (I₁ - mkPlane bx by_) := by
    rw [hω_B, hI₁_B, smul_smul, smul_smul]
    congr 1
    ring
  -- Bisector relations at D
  have hω_DA_lt : cross (mkPlane dx dy - mkPlane 0 0) (ω - mkPlane 0 0) < 0 :=
    ray_side_neg_of_tangent hrω hBA hAD hDA_BA_pos hdAD htA
  have hω_DC_pos : 0 < cross (mkPlane dx dy - mkPlane c 0) (ω - mkPlane c 0) :=
    ray_side_pos_of_tangent hrω hBC hCD hDC_BC_lt hdCD htC
  have hω_D : -(ω - mkPlane dx dy) = (rω / |cross uDA uDC|) • (uDA + uDC) := by
    refine bisector_pos uDA uDC (-(ω - mkPlane dx dy)) huD_cross rω ?_ ?_ ?_ ?_
    · rw [cross_neg_right, abs_neg, abs_cross_unitVec hDA, lineDist_symm]; exact hdAD
    · rw [cross_neg_right, abs_neg, abs_cross_unitVec hDC, lineDist_symm]; exact hdCD
    · dsimp [uDA, uDC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, cross_neg_right]
      have e : cross (mkPlane 0 0 - mkPlane dx dy) (ω - mkPlane dx dy) =
          - cross (mkPlane dx dy - mkPlane 0 0) (ω - mkPlane 0 0) := by
        simp [cross]; ring
      rw [e, neg_neg]
      have hd1 : 0 < 1 / dist (mkPlane dx dy) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hDA)
      have hd2 : 0 < 1 / dist (mkPlane dx dy) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hDC)
      have hprod : 1 / dist (mkPlane dx dy) (mkPlane 0 0) *
          cross (mkPlane dx dy - mkPlane 0 0) (ω - mkPlane 0 0) *
          (1 / dist (mkPlane dx dy) (mkPlane 0 0) *
            (1 / dist (mkPlane dx dy) (mkPlane c 0) *
              cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy))) =
          (1 / dist (mkPlane dx dy) (mkPlane 0 0)) ^ 2 *
          (1 / dist (mkPlane dx dy) (mkPlane c 0)) *
          (cross (mkPlane dx dy - mkPlane 0 0) (ω - mkPlane 0 0) *
            cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy)) := by ring
      rw [hprod]
      exact mul_pos (by positivity) (by nlinarith only [hω_DA_lt, hDA_DC_lt])
    · dsimp [uDA, uDC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, cross_neg_right]
      have e1 : cross (mkPlane c 0 - mkPlane dx dy) (ω - mkPlane dx dy) =
          - cross (mkPlane dx dy - mkPlane c 0) (ω - mkPlane c 0) := by
        simp [cross]; ring
      have e2 : cross (mkPlane c 0 - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy) =
          - cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) := by
        simp [cross]; ring
      rw [e1, e2, neg_neg]
      have hd1 : 0 < 1 / dist (mkPlane dx dy) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hDA)
      have hd2 : 0 < 1 / dist (mkPlane dx dy) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hDC)
      have hprod : 1 / dist (mkPlane dx dy) (mkPlane c 0) *
          cross (mkPlane dx dy - mkPlane c 0) (ω - mkPlane c 0) *
          (1 / dist (mkPlane dx dy) (mkPlane c 0) *
            (1 / dist (mkPlane dx dy) (mkPlane 0 0) *
              -cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy))) =
          (1 / dist (mkPlane dx dy) (mkPlane c 0)) ^ 2 *
          (1 / dist (mkPlane dx dy) (mkPlane 0 0)) *
          (cross (mkPlane dx dy - mkPlane c 0) (ω - mkPlane c 0) *
            (-cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy))) := by ring
      rw [hprod]
      exact mul_pos (by positivity) (by nlinarith only [hω_DC_pos, hDA_DC_lt])
  have hI₂_D : I₂ - mkPlane dx dy = (r₂ / |cross uDA uDC|) • (uDA + uDC) := by
    rcases hsi₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hI₂_eq⟩
    have hsub : I₂ - mkPlane dx dy =
        α₂ • (mkPlane 0 0 - mkPlane dx dy) + γ₂ • (mkPlane c 0 - mkPlane dx dy) := by
      have hβ₂_eq : β₂ = 1 - α₂ - γ₂ := by linarith only [hsum₂]
      rw [hI₂_eq, hβ₂_eq]
      apply plane_ext <;>
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          mkPlane_zero, mkPlane_one] <;> ring
    refine bisector_pos uDA uDC (I₂ - mkPlane dx dy) huD_cross r₂ ?_ ?_ ?_ ?_
    · rw [abs_cross_unitVec hDA, lineDist_symm]; exact hdAD₂
    · rw [abs_cross_unitVec hDC]; exact hdDC₂
    · dsimp [uDA, uDC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, hsub,
        cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add]
      have hd1 : 0 < 1 / dist (mkPlane dx dy) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hDA)
      have hd2 : 0 < 1 / dist (mkPlane dx dy) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hDC)
      have hsq : 0 < cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) ^ 2 :=
        sq_pos_of_ne_zero hDA_DC_lt.ne
      have hprod : 1 / dist (mkPlane dx dy) (mkPlane 0 0) *
          (γ₂ * cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy)) *
          (1 / dist (mkPlane dx dy) (mkPlane 0 0) *
            (1 / dist (mkPlane dx dy) (mkPlane c 0) *
              cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy))) =
          (1 / dist (mkPlane dx dy) (mkPlane 0 0)) ^ 2 *
          (1 / dist (mkPlane dx dy) (mkPlane c 0)) * γ₂ *
          cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) ^ 2 := by ring
      rw [hprod]
      positivity
    · dsimp [uDA, uDC]
      rw [cross_smul_left, cross_smul_left, cross_smul_right, hsub,
        cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero,
        cross_comm (mkPlane c 0 - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy)]
      have hd1 : 0 < 1 / dist (mkPlane dx dy) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hDA)
      have hd2 : 0 < 1 / dist (mkPlane dx dy) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hDC)
      have hsq : 0 < cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) ^ 2 :=
        sq_pos_of_ne_zero hDA_DC_lt.ne
      have hprod : 1 / dist (mkPlane dx dy) (mkPlane c 0) *
          (α₂ * -cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy)) *
          (1 / dist (mkPlane dx dy) (mkPlane c 0) *
            (1 / dist (mkPlane dx dy) (mkPlane 0 0) *
              -cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy))) =
          (1 / dist (mkPlane dx dy) (mkPlane c 0)) ^ 2 *
          (1 / dist (mkPlane dx dy) (mkPlane 0 0)) * α₂ *
          cross (mkPlane 0 0 - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) ^ 2 := by ring
      rw [hprod]
      positivity
  have hr₂ω_D : r₂ • (ω - mkPlane dx dy) = (-rω) • (I₂ - mkPlane dx dy) := by
    have hω_D' : ω - mkPlane dx dy = (-rω / |cross uDA uDC|) • (uDA + uDC) := by
      have := congrArg Neg.neg hω_D
      simp only [neg_neg, ← neg_smul] at this
      rw [this]; congr 1; ring
    rw [hω_D', hI₂_D, smul_smul, smul_smul]
    congr 1; ring
  -- Lemma 1: dist B A + dist A D = dist B C + dist C D
  have hduv_D : |dot uDA uDC| < 1 := by
    have hsq : dot uDA uDC ^ 2 < 1 := by
      have hlag := lagrange uDA uDC
      rw [huDA, huDC, one_mul] at hlag
      linarith [sq_pos_of_ne_zero huD_cross]
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by norm_num)]
    linarith
  have h1p_D : 0 < 1 + dot uDA uDC := by linarith [(abs_lt.mp hduv_D).1]
  have hdot_ωDA : dot (ω - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy) < 0 := by
    have h1 : dot (-(ω - mkPlane dx dy)) uDA = (rω / |cross uDA uDC|) * (1 + dot uDA uDC) := by
      rw [hω_D, dot_smul_left, dot_add_left, huDA, dot_comm uDC uDA]
    have h2 : 0 < dot (-(ω - mkPlane dx dy)) uDA := by
      rw [h1]
      exact mul_pos (div_pos hrω (abs_pos.mpr huD_cross)) h1p_D
    dsimp [uDA] at h2
    rw [dot_neg_left, dot_smul_right] at h2
    have hd_pos : 0 < 1 / dist (mkPlane dx dy) (mkPlane 0 0) := one_div_pos.mpr (dist_pos_of_ne hDA)
    have hneg : -(1 / dist (mkPlane dx dy) (mkPlane 0 0) *
        dot (ω - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy)) > 0 := h2
    have hmul : 0 < (1 / dist (mkPlane dx dy) (mkPlane 0 0)) *
        (- dot (ω - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy)) := by linarith only [hneg]
    linarith only [pos_of_mul_pos_right hmul hd_pos.le]
  have hdot_ωDC : dot (ω - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) < 0 := by
    have h1 : dot (-(ω - mkPlane dx dy)) uDC = (rω / |cross uDA uDC|) * (dot uDA uDC + 1) := by
      rw [hω_D, dot_smul_left, dot_add_left, huDC]
    have h2 : 0 < dot (-(ω - mkPlane dx dy)) uDC := by
      rw [h1]
      exact mul_pos (div_pos hrω (abs_pos.mpr huD_cross)) (by linarith only [h1p_D])
    dsimp [uDC] at h2
    rw [dot_neg_left, dot_smul_right] at h2
    have hd_pos : 0 < 1 / dist (mkPlane dx dy) (mkPlane c 0) := one_div_pos.mpr (dist_pos_of_ne hDC)
    have hmul : 0 < (1 / dist (mkPlane dx dy) (mkPlane c 0)) *
        (- dot (ω - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy)) := by linarith only [h2]
    linarith only [pos_of_mul_pos_right hmul hd_pos.le]
  have htAD : tangentBeyond ω rω (mkPlane 0 0) (mkPlane dx dy) := by
    refine ⟨hdAD, ?_⟩
    have hsplit : dot (ω - mkPlane 0 0) (mkPlane dx dy - mkPlane 0 0) =
        dot (mkPlane dx dy - mkPlane 0 0) (mkPlane dx dy - mkPlane 0 0) -
        dot (ω - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy) := by
      simp [dot]; ring
    linarith
  have htCD : tangentBeyond ω rω (mkPlane c 0) (mkPlane dx dy) := by
    refine ⟨hdCD, ?_⟩
    have hsplit : dot (ω - mkPlane c 0) (mkPlane dx dy - mkPlane c 0) =
        dot (mkPlane dx dy - mkPlane c 0) (mkPlane dx dy - mkPlane c 0) -
        dot (ω - mkPlane dx dy) (mkPlane c 0 - mkPlane dx dy) := by
      simp [dot]; ring
    linarith
  have hBA_t := tangent_diff (mkPlane bx by_) (mkPlane 0 0) ω rω hBA htA
  have hBC_t := tangent_diff (mkPlane bx by_) (mkPlane c 0) ω rω hBC htC
  have hAD_t := tangent_diff (mkPlane 0 0) (mkPlane dx dy) ω rω hAD htAD
  have hCD_t := tangent_diff (mkPlane c 0) (mkPlane dx dy) ω rω hCD htCD
  have hpithot : dist (mkPlane bx by_) (mkPlane 0 0) + dist (mkPlane 0 0) (mkPlane dx dy) =
      dist (mkPlane bx by_) (mkPlane c 0) + dist (mkPlane c 0) (mkPlane dx dy) := by
    linarith only [hBA_t, hBC_t, hAD_t, hCD_t]
  -- Incircle coordinates for I₁ and I₂
  have hI₁_y : I₁ 1 = r₁ := by
    have hca : lineDist (mkPlane c 0) (mkPlane 0 0) I₁ = r₁ := hdCA₁
    simp only [lineDist, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one] at hca
    have hd : dist (mkPlane c 0) (mkPlane 0 0) = c := by
      have hsq : dist (mkPlane c 0) (mkPlane 0 0) ^ 2 = c ^ 2 := by
        rw [dist_sq_eq_dot]; simp [dot]; ring
      exact (sq_eq_sq₀ dist_nonneg hc.le).mp hsq
    rw [hd] at hca
    have habs : |I₁ 1| = r₁ := by
      have h1 : |-c * I₁ 1| = r₁ * c := by
        have e : (0 - c) * (I₁ 1 - 0) - (0 - 0) * (I₁ 0 - c) = -c * I₁ 1 := by ring
        rw [e] at hca
        rw [← hca, div_mul_cancel₀ _ hc.ne']
      rw [abs_mul, abs_neg, abs_of_pos hc, mul_comm] at h1
      exact mul_right_cancel₀ hc.ne' h1
    rcases hsi₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hI₁_eq⟩
    have hpos : 0 < I₁ 1 := by
      rw [hI₁_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]
      nlinarith only [hβ₁, hby]
    rwa [abs_of_pos hpos] at habs
  have hI₂_y : I₂ 1 = -r₂ := by
    have hca : lineDist (mkPlane c 0) (mkPlane 0 0) I₂ = r₂ := hdCA₂
    simp only [lineDist, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one] at hca
    have hd : dist (mkPlane c 0) (mkPlane 0 0) = c := by
      have hsq : dist (mkPlane c 0) (mkPlane 0 0) ^ 2 = c ^ 2 := by
        rw [dist_sq_eq_dot]; simp [dot]; ring
      exact (sq_eq_sq₀ dist_nonneg hc.le).mp hsq
    rw [hd] at hca
    have habs : |I₂ 1| = r₂ := by
      have h1 : |-c * I₂ 1| = r₂ * c := by
        have e : (0 - c) * (I₂ 1 - 0) - (0 - 0) * (I₂ 0 - c) = -c * I₂ 1 := by ring
        rw [e] at hca
        rw [← hca, div_mul_cancel₀ _ hc.ne']
      rw [abs_mul, abs_neg, abs_of_pos hc, mul_comm] at h1
      exact mul_right_cancel₀ hc.ne' h1
    rcases hsi₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hI₂_eq⟩
    have hneg : I₂ 1 < 0 := by
      rw [hI₂_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]
      nlinarith only [hβ₂, hdy]
    rw [abs_of_neg hneg] at habs
    linarith only [habs]
  set p := I₁ 0
  set q := I₂ 0
  set dAB := dist (mkPlane 0 0) (mkPlane bx by_)
  set dBC := dist (mkPlane bx by_) (mkPlane c 0)
  set dAD := dist (mkPlane 0 0) (mkPlane dx dy)
  set dCD := dist (mkPlane c 0) (mkPlane dx dy)
  have hdAB_sq : dAB ^ 2 = bx ^ 2 + by_ ^ 2 := by
    dsimp [dAB]; rw [dist_sq_eq_dot]; simp [dot]; ring
  have hdBC_sq : dBC ^ 2 = (c - bx) ^ 2 + by_ ^ 2 := by
    dsimp [dBC]; rw [dist_sq_eq_dot]; simp [dot]; ring
  have hdAD_sq : dAD ^ 2 = dx ^ 2 + dy ^ 2 := by
    dsimp [dAD]; rw [dist_sq_eq_dot]; simp [dot]; ring
  have hdCD_sq : dCD ^ 2 = (c - dx) ^ 2 + dy ^ 2 := by
    dsimp [dCD]; rw [dist_sq_eq_dot]; simp [dot]; ring
  have hr₁_AB : by_ * p = r₁ * (dAB + bx) := by
    rcases hsi₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hI₁_eq⟩
    have hcross_neg : cross (mkPlane bx by_ - mkPlane 0 0) (I₁ - mkPlane 0 0) < 0 := by
      have hα₁_eq : α₁ = 1 - β₁ - γ₁ := by linarith only [hsum₁]
      have e : I₁ - mkPlane 0 0 = β₁ • (mkPlane bx by_ - mkPlane 0 0) + γ₁ • (mkPlane c 0 - mkPlane 0 0) := by
        rw [hI₁_eq, hα₁_eq]
        apply plane_ext <;>
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            mkPlane_zero, mkPlane_one] <;> ring
      rw [e, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add]
      have : cross (mkPlane bx by_ - mkPlane 0 0) (mkPlane c 0 - mkPlane 0 0) = - c * by_ := by
        simp [cross]; ring
      rw [this, show γ₁ * (-c * by_) = -(γ₁ * c * by_) by ring]
      linarith only [mul_pos (mul_pos hγ₁ hc) hby]
    have hd : lineDist (mkPlane 0 0) (mkPlane bx by_) I₁ = r₁ := hdAB₁
    simp only [lineDist] at hd
    have h1 : |cross (mkPlane bx by_ - mkPlane 0 0) (I₁ - mkPlane 0 0)| = r₁ * dAB := by
      dsimp [dAB]; rw [← hd, div_mul_cancel₀ _ (dist_pos_of_ne hAB).ne']
    rw [abs_of_neg hcross_neg] at h1
    have h2 : cross (mkPlane bx by_ - mkPlane 0 0) (I₁ - mkPlane 0 0) = bx * r₁ - by_ * p := by
      simp [cross, p, hI₁_y]
    linarith only [h1, h2]
  have hr₁_BC : by_ * (c - p) = r₁ * (dBC + (c - bx)) := by
    rcases hsi₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, hI₁_eq⟩
    have hcross_neg : cross (mkPlane c 0 - mkPlane bx by_) (I₁ - mkPlane bx by_) < 0 := by
      have hβ₁_eq : β₁ = 1 - α₁ - γ₁ := by linarith only [hsum₁]
      have e : I₁ - mkPlane bx by_ = α₁ • (mkPlane 0 0 - mkPlane bx by_) + γ₁ • (mkPlane c 0 - mkPlane bx by_) := by
        rw [hI₁_eq, hβ₁_eq]
        apply plane_ext <;>
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            mkPlane_zero, mkPlane_one] <;> ring
      rw [e, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero]
      have : cross (mkPlane c 0 - mkPlane bx by_) (mkPlane 0 0 - mkPlane bx by_) = - c * by_ := by
        simp [cross]; ring
      rw [this, show α₁ * (-c * by_) = -(α₁ * c * by_) by ring]
      linarith only [mul_pos (mul_pos hα₁ hc) hby]
    have hd : lineDist (mkPlane bx by_) (mkPlane c 0) I₁ = r₁ := hdBC₁
    simp only [lineDist] at hd
    have h1 : |cross (mkPlane c 0 - mkPlane bx by_) (I₁ - mkPlane bx by_)| = r₁ * dBC := by
      dsimp [dBC]; rw [← hd, div_mul_cancel₀ _ (dist_pos_of_ne hBC).ne']
    rw [abs_of_neg hcross_neg] at h1
    have h2 : cross (mkPlane c 0 - mkPlane bx by_) (I₁ - mkPlane bx by_) =
        (c - bx) * r₁ - by_ * (c - p) := by
      simp [cross, p, hI₁_y]; ring
    linarith only [h1, h2]
  have hr₁_sum : by_ * c = r₁ * (dAB + dBC + c) := by nlinarith only [hr₁_AB, hr₁_BC]
  have hp_val : p = (c + dAB - dBC) / 2 := by
    have h3 : (c + dAB - dBC) * (dAB + dBC + c) = 2 * c * (dAB + bx) := by
      nlinarith only [hdAB_sq, hdBC_sq]
    have hmul : by_ * ((2 * p - (c + dAB - dBC)) * (dAB + dBC + c)) = 0 := by
      calc by_ * ((2 * p - (c + dAB - dBC)) * (dAB + dBC + c))
          = 2 * (by_ * p) * (dAB + dBC + c) - by_ * ((c + dAB - dBC) * (dAB + dBC + c)) := by ring
        _ = 2 * (r₁ * (dAB + bx)) * (dAB + dBC + c) - by_ * (2 * c * (dAB + bx)) := by rw [hr₁_AB, h3]
        _ = 2 * (r₁ * (dAB + dBC + c) - by_ * c) * (dAB + bx) := by ring
        _ = 0 := by rw [← hr₁_sum]; ring
    have hpos : 0 < dAB + dBC + c := by
      have h1 : 0 ≤ dAB := dist_nonneg
      have h2 : 0 ≤ dBC := dist_nonneg
      linarith only [h1, h2, hc]
    have hzero : (2 * p - (c + dAB - dBC)) * (dAB + dBC + c) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hby.ne'
    linarith only [(mul_eq_zero.mp hzero).resolve_right hpos.ne']
  have hr₂_AD : (-dy) * q = r₂ * (dAD + dx) := by
    rcases hsi₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hI₂_eq⟩
    have hcross_pos : 0 < cross (mkPlane dx dy - mkPlane 0 0) (I₂ - mkPlane 0 0) := by
      have hα₂_eq : α₂ = 1 - β₂ - γ₂ := by linarith only [hsum₂]
      have e : I₂ - mkPlane 0 0 = β₂ • (mkPlane dx dy - mkPlane 0 0) + γ₂ • (mkPlane c 0 - mkPlane 0 0) := by
        rw [hI₂_eq, hα₂_eq]
        apply plane_ext <;>
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            mkPlane_zero, mkPlane_one] <;> ring
      rw [e, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, zero_add]
      have : cross (mkPlane dx dy - mkPlane 0 0) (mkPlane c 0 - mkPlane 0 0) = - c * dy := by
        simp [cross]; ring
      rw [this, show γ₂ * (-c * dy) = γ₂ * c * (-dy) by ring]
      exact mul_pos (mul_pos hγ₂ hc) (neg_pos.mpr hdy)
    have hd : lineDist (mkPlane 0 0) (mkPlane dx dy) I₂ = r₂ := hdAD₂
    simp only [lineDist] at hd
    have h1 : |cross (mkPlane dx dy - mkPlane 0 0) (I₂ - mkPlane 0 0)| = r₂ * dAD := by
      dsimp [dAD]; rw [← hd, div_mul_cancel₀ _ (dist_pos_of_ne hAD).ne']
    rw [abs_of_pos hcross_pos] at h1
    have h2 : cross (mkPlane dx dy - mkPlane 0 0) (I₂ - mkPlane 0 0) = (-dy) * q - dx * r₂ := by
      simp [cross, q, hI₂_y]; ring
    linarith only [h1, h2]
  have hr₂_DC : (-dy) * (c - q) = r₂ * (dCD + (c - dx)) := by
    rcases hsi₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hI₂_eq⟩
    have hcross_pos : 0 < cross (mkPlane c 0 - mkPlane dx dy) (I₂ - mkPlane dx dy) := by
      have hβ₂_eq : β₂ = 1 - α₂ - γ₂ := by linarith only [hsum₂]
      have e : I₂ - mkPlane dx dy = α₂ • (mkPlane 0 0 - mkPlane dx dy) + γ₂ • (mkPlane c 0 - mkPlane dx dy) := by
        rw [hI₂_eq, hβ₂_eq]
        apply plane_ext <;>
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            mkPlane_zero, mkPlane_one] <;> ring
      rw [e, cross_add_right, cross_smul_right, cross_smul_right, cross_self, mul_zero, add_zero]
      have : cross (mkPlane c 0 - mkPlane dx dy) (mkPlane 0 0 - mkPlane dx dy) = - c * dy := by
        simp [cross]; ring
      rw [this, show α₂ * (-c * dy) = α₂ * c * (-dy) by ring]
      exact mul_pos (mul_pos hα₂ hc) (neg_pos.mpr hdy)
    have hd : lineDist (mkPlane dx dy) (mkPlane c 0) I₂ = r₂ := hdDC₂
    simp only [lineDist] at hd
    have h1 : |cross (mkPlane c 0 - mkPlane dx dy) (I₂ - mkPlane dx dy)| = r₂ * dCD := by
      dsimp [dCD]; rw [dist_comm, ← hd, div_mul_cancel₀ _ (dist_pos_of_ne hDC).ne']
    rw [abs_of_pos hcross_pos] at h1
    have h2 : cross (mkPlane c 0 - mkPlane dx dy) (I₂ - mkPlane dx dy) =
        (-dy) * (c - q) - (c - dx) * r₂ := by
      simp [cross, q, hI₂_y]; ring
    linarith only [h1, h2]
  have hr₂_sum : (-dy) * c = r₂ * (dAD + dCD + c) := by nlinarith only [hr₂_AD, hr₂_DC]
  have hq_val : q = (c + dAD - dCD) / 2 := by
    have h3 : (c + dAD - dCD) * (dAD + dCD + c) = 2 * c * (dAD + dx) := by
      nlinarith only [hdAD_sq, hdCD_sq]
    have hmul : (-dy) * ((2 * q - (c + dAD - dCD)) * (dAD + dCD + c)) = 0 := by
      calc (-dy) * ((2 * q - (c + dAD - dCD)) * (dAD + dCD + c))
          = 2 * ((-dy) * q) * (dAD + dCD + c) - (-dy) * ((c + dAD - dCD) * (dAD + dCD + c)) := by ring
        _ = 2 * (r₂ * (dAD + dx)) * (dAD + dCD + c) - (-dy) * (2 * c * (dAD + dx)) := by rw [hr₂_AD, h3]
        _ = 2 * (r₂ * (dAD + dCD + c) - (-dy) * c) * (dAD + dx) := by ring
        _ = 0 := by rw [← hr₂_sum]; ring
    have hpos : 0 < dAD + dCD + c := by
      have h1 : 0 ≤ dAD := dist_nonneg
      have h2 : 0 ≤ dCD := dist_nonneg
      linarith only [h1, h2, hc]
    have hdy_ne : -dy ≠ 0 := by linarith only [hdy]
    have hzero : (2 * q - (c + dAD - dCD)) * (dAD + dCD + c) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hdy_ne
    linarith only [(mul_eq_zero.mp hzero).resolve_right hpos.ne']
  have hpq_sum : p + q = c := by
    have hdAB' : dist (mkPlane bx by_) (mkPlane 0 0) = dAB := dist_comm _ _
    have hdBC' : dist (mkPlane bx by_) (mkPlane c 0) = dBC := rfl
    have hdAD' : dist (mkPlane 0 0) (mkPlane dx dy) = dAD := rfl
    have hdCD' : dist (mkPlane c 0) (mkPlane dx dy) = dCD := rfl
    linarith only [hp_val, hq_val, hpithot, hdAB', hdBC', hdAD', hdCD']
  have hpq_ne : p ≠ q := by
    intro h
    apply hBne
    have hdAB' : dist (mkPlane bx by_) (mkPlane 0 0) = dAB := dist_comm _ _
    have hdBC' : dist (mkPlane bx by_) (mkPlane c 0) = dBC := rfl
    linarith only [h, hp_val, hpq_sum, hdAB', hdBC']
  -- Construct T and verify
  set P := mkPlane p 0
  set P' := mkPlane p (2 * r₁)
  set Q := mkPlane q 0
  set Q' := mkPlane q (-2 * r₂)
  set T := mkPlane (ω 0) (ω 1 + rω)
  refine ⟨T, ?_, ?_⟩
  · have hsq : dist T ω ^ 2 = rω ^ 2 := by
      rw [dist_sq_eq_dot]; simp [T, dot]; ring
    exact (sq_eq_sq₀ dist_nonneg hrω.le).mp hsq
  · have hBP'Q : cross (P' - mkPlane bx by_) (Q - mkPlane bx by_) = 0 := by
      have h1 : cross (P' - mkPlane bx by_) (Q - mkPlane bx by_) =
          by_ * (c - 2 * p) - 2 * r₁ * (c - p - bx) := by
        simp only [P', Q, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        rw [show q = c - p by linarith only [hpq_sum]]; ring
      rw [h1]
      have hmul : (by_ * (c - 2 * p) - 2 * r₁ * (c - p - bx)) * (dAB + dBC + c) = 0 := by
        have hp2 : c - 2 * p = dBC - dAB := by linarith only [hp_val]
        have h2 : (c - 2 * p) * (dAB + dBC + c) = c * (c - 2 * bx + dBC - dAB) := by
          rw [hp2]; nlinarith only [hdAB_sq, hdBC_sq]
        have h3 : 2 * (c - p - bx) = c - 2 * bx + dBC - dAB := by linarith only [hp_val]
        calc (by_ * (c - 2 * p) - 2 * r₁ * (c - p - bx)) * (dAB + dBC + c)
            = by_ * ((c - 2 * p) * (dAB + dBC + c)) - r₁ * (dAB + dBC + c) * (2 * (c - p - bx)) := by ring
          _ = by_ * (c * (c - 2 * bx + dBC - dAB)) - (by_ * c) * (c - 2 * bx + dBC - dAB) := by rw [h2, ← hr₁_sum, h3]
          _ = 0 := by ring
      have hpos : 0 < dAB + dBC + c := by
        have h1' : 0 ≤ dAB := dist_nonneg
        have h2' : 0 ≤ dBC := dist_nonneg
        linarith only [h1', h2', hc]
      exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
    have hDQ'P : cross (Q' - mkPlane dx dy) (P - mkPlane dx dy) = 0 := by
      have h1 : cross (Q' - mkPlane dx dy) (P - mkPlane dx dy) =
          -((-dy) * (c - 2 * q) - 2 * r₂ * (c - q - dx)) := by
        simp only [Q', P, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one]
        rw [show p = c - q by linarith only [hpq_sum]]; ring
      rw [h1, neg_eq_zero]
      have hmul : ((-dy) * (c - 2 * q) - 2 * r₂ * (c - q - dx)) * (dAD + dCD + c) = 0 := by
        have hq2 : c - 2 * q = dCD - dAD := by linarith only [hq_val]
        have h2 : (c - 2 * q) * (dAD + dCD + c) = c * (c - 2 * dx + dCD - dAD) := by
          rw [hq2]; nlinarith only [hdAD_sq, hdCD_sq]
        have h3 : 2 * (c - q - dx) = c - 2 * dx + dCD - dAD := by linarith only [hq_val]
        calc ((-dy) * (c - 2 * q) - 2 * r₂ * (c - q - dx)) * (dAD + dCD + c)
            = (-dy) * ((c - 2 * q) * (dAD + dCD + c)) - r₂ * (dAD + dCD + c) * (2 * (c - q - dx)) := by ring
          _ = (-dy) * (c * (c - 2 * dx + dCD - dAD)) - ((-dy) * c) * (c - 2 * dx + dCD - dAD) := by rw [h2, ← hr₂_sum, h3]
          _ = 0 := by ring
      have hpos : 0 < dAD + dCD + c := by
        have h1' : 0 ≤ dAD := dist_nonneg
        have h2' : 0 ≤ dCD := dist_nonneg
        linarith only [h1', h2', hc]
      exact (mul_eq_zero.mp hmul).resolve_right hpos.ne'
    have hTP' : r₁ • (T - mkPlane bx by_) = rω • (P' - mkPlane bx by_) := by
      have hTω : T - ω = mkPlane 0 rω := by
        apply plane_ext <;> simp [T]
      have hP'I₁ : P' - I₁ = mkPlane 0 r₁ := by
        apply plane_ext <;> simp [P', p, hI₁_y]; ring
      have e1 : T - mkPlane bx by_ = (ω - mkPlane bx by_) + (T - ω) := by abel
      have e2 : P' - mkPlane bx by_ = (I₁ - mkPlane bx by_) + (P' - I₁) := by abel
      rw [e1, e2, smul_add, smul_add, hr₁ω_B, hTω, hP'I₁]
      congr 1
      apply plane_ext <;> simp; ring
    have hTQ' : r₂ • (T - mkPlane dx dy) = (-rω) • (Q' - mkPlane dx dy) := by
      have hTω : T - ω = mkPlane 0 rω := by
        apply plane_ext <;> simp [T]
      have hQ'I₂ : Q' - I₂ = mkPlane 0 (-r₂) := by
        apply plane_ext <;> simp [Q', q, hI₂_y]; ring
      have e1 : T - mkPlane dx dy = (ω - mkPlane dx dy) + (T - ω) := by abel
      have e2 : Q' - mkPlane dx dy = (I₂ - mkPlane dx dy) + (Q' - I₂) := by abel
      rw [e1, e2, smul_add, smul_add, hr₂ω_D, hTω, hQ'I₂]
      congr 1
      apply plane_ext <;> simp; ring
    have hTP'Q : cross (P' - Q) (T - Q) = 0 := by
      have h1 : r₁ * cross (P' - Q) (T - Q) =
          cross (P' - mkPlane bx by_ - (Q - mkPlane bx by_))
            (r₁ • (T - mkPlane bx by_) - r₁ • (Q - mkPlane bx by_)) := by
        rw [← cross_smul_right]
        congr 1 <;> module
      rw [hTP'] at h1
      have h2 : cross (P' - mkPlane bx by_ - (Q - mkPlane bx by_))
          (rω • (P' - mkPlane bx by_) - r₁ • (Q - mkPlane bx by_)) =
          (rω - r₁) * cross (P' - mkPlane bx by_) (Q - mkPlane bx by_) := by
        simp [cross]; ring
      rw [h2, hBP'Q, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr₁.ne'
    have hTQ'P : cross (Q' - P) (T - P) = 0 := by
      have h1 : r₂ * cross (Q' - P) (T - P) =
          cross (Q' - mkPlane dx dy - (P - mkPlane dx dy))
            (r₂ • (T - mkPlane dx dy) - r₂ • (P - mkPlane dx dy)) := by
        rw [← cross_smul_right]
        congr 1 <;> module
      rw [hTQ'] at h1
      have h2 : cross (Q' - mkPlane dx dy - (P - mkPlane dx dy))
          ((-rω) • (Q' - mkPlane dx dy) - r₂ • (P - mkPlane dx dy)) =
          (-rω - r₂) * cross (Q' - mkPlane dx dy) (P - mkPlane dx dy) := by
        simp [cross]; ring
      rw [h2, hDQ'P, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hr₂.ne'
    have hx1 : (p - q) * T 1 = 2 * r₁ * (T 0 - q) := by
      simp only [P', Q, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one] at hTP'Q
      linarith only [hTP'Q]
    have hx2 : (p - q) * T 1 = 2 * r₂ * (T 0 - p) := by
      simp only [Q', P, cross, PiLp.sub_apply, mkPlane_zero, mkPlane_one] at hTQ'P
      linarith only [hTQ'P]
    have hmul : (p - q) * (T 1 * (r₂ - r₁) - 2 * r₁ * r₂) = 0 := by
      have h0 : 2 * r₁ * r₂ * (p - q) = r₂ * (2 * r₁ * (T 0 - q)) - r₁ * (2 * r₂ * (T 0 - p)) := by ring
      rw [← hx1, ← hx2] at h0
      linarith only [h0]
    have hy_rel : T 1 * (r₂ - r₁) = 2 * r₁ * r₂ := by
      have h1 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hpq_ne)
      linarith only [h1]
    refine ⟨?_, ?_⟩
    · intro heq
      rw [heq, sub_self, mul_zero] at hy_rel
      nlinarith only [hy_rel, hr₁, hr₂]
    · apply plane_ext
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change r₁ * (q - T 0) = r₂ * (p - T 0)
        nlinarith only [hx1, hx2, hpq_ne]
      · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hI₁_y, hI₂_y]
        linarith only [hy_rel]

public theorem imo_2008_p6 : statement := by
  intro A B C D hconv hBne I₁ r₁ I₂ r₂ hI₁ hI₂ ω rω hrω htA htC hdAD hdCD
  have hAC_ne : A ≠ C := by
    intro h
    have hc0 : cross (C - A) (B - A) = 0 := by rw [h, sub_self]; simp [cross]
    have h1 := hconv.1
    rw [hc0, zero_mul] at h1
    exact lt_irrefl 0 h1
  set c := dist A C
  have hc : 0 < c := dist_pos_of_ne hAC_ne
  set e1 := (1 / c) • (C - A)
  set e2 := mkPlane (- e1 1) (e1 0)
  have he1 : dot e1 e1 = 1 := unitVec_dot hAC_ne
  have hc_cross_ne : cross (C - A) (B - A) ≠ 0 := by
    intro h0
    have h1 := hconv.1
    rw [h0, zero_mul] at h1
    exact lt_irrefl 0 h1
  set s : ℝ := if 0 < cross (C - A) (B - A) then 1 else -1
  have hs : s ^ 2 = 1 := by
    dsimp [s]; split_ifs <;> norm_num
  have hs_cross : 0 < s * cross (C - A) (B - A) := by
    dsimp [s]
    split_ifs with h
    · linarith
    · have hlt : cross (C - A) (B - A) < 0 := lt_of_le_of_ne (le_of_not_gt h) hc_cross_ne
      linarith
  set f := toCoord A e1 e2 s
  have hA' : f A = mkPlane 0 0 := by
    apply plane_ext <;> simp [f, toCoord, dot]
  have hC' : f C = mkPlane c 0 := by
    apply plane_ext
    · simp only [f, toCoord, mkPlane_zero]
      dsimp [e1]; rw [dot_smul_right]
      have hsq : dot (C - A) (C - A) = c ^ 2 := by
        dsimp [c]; rw [dist_sq_eq_dot]; simp [dot]; ring
      rw [hsq]; field_simp [hc.ne']
    · simp only [f, toCoord, mkPlane_one]
      simp only [e2, e1, dot, mkPlane_zero, mkPlane_one, PiLp.smul_apply, smul_eq_mul]
      ring
  have hBy : 0 < (f B) 1 := by
    have h1 : (f B) 1 = s * dot (B - A) e2 := rfl
    have h2 : dot (B - A) e2 = (1 / c) * cross (C - A) (B - A) := by
      simp [e2, e1, dot, cross]; ring
    rw [h1, h2]
    have : s * ((1 / c) * cross (C - A) (B - A)) = (1 / c) * (s * cross (C - A) (B - A)) := by ring
    rw [this]
    exact mul_pos (one_div_pos.mpr hc) hs_cross
  have hDy : (f D) 1 < 0 := by
    have h1 : (f D) 1 = s * dot (D - A) e2 := rfl
    have h2 : dot (D - A) e2 = (1 / c) * cross (C - A) (D - A) := by
      simp [e2, e1, dot, cross]; ring
    rw [h1, h2]
    have : s * ((1 / c) * cross (C - A) (D - A)) = (1 / c) * (s * cross (C - A) (D - A)) := by ring
    rw [this]
    have hlt : s * cross (C - A) (D - A) < 0 := by
      have hconv1 := hconv.1
      nlinarith
    exact mul_neg_of_pos_of_neg (one_div_pos.mpr hc) hlt
  have hB' : f B = mkPlane ((f B) 0) ((f B) 1) := plane_ext rfl rfl
  have hD' : f D = mkPlane ((f D) 0) ((f D) 1) := plane_ext rfl rfl
  obtain ⟨T', hT'dist, hT'sim⟩ := normalized_case hc hBy hDy (f A) (f B) (f C) (f D)
    hA' hB' hC' hD'
    (toCoord_convexQuadrilateral A e1 e2 s he1 rfl hs hconv)
    (by rw [toCoord_dist A e1 e2 s he1 rfl hs, toCoord_dist A e1 e2 s he1 rfl hs]; exact hBne)
    (f I₁) r₁ (f I₂) r₂
    (toCoord_isIncircle A e1 e2 s he1 rfl hs hI₁)
    (toCoord_isIncircle A e1 e2 s he1 rfl hs hI₂)
    (f ω) rω hrω
    (toCoord_tangentBeyond A e1 e2 s he1 rfl hs htA)
    (toCoord_tangentBeyond A e1 e2 s he1 rfl hs htC)
    (by rw [toCoord_lineDist A e1 e2 s he1 rfl hs]; exact hdAD)
    (by rw [toCoord_lineDist A e1 e2 s he1 rfl hs]; exact hdCD)
  refine ⟨fromCoord A e1 e2 s T', ?_, fromCoord_isExternalSimilicenter A e1 e2 s he1 rfl hs hT'sim⟩
  rw [← toCoord_dist A e1 e2 s he1 rfl hs, toCoord_fromCoord A e1 e2 s he1 rfl hs]
  exact hT'dist

end Imo2008P6
