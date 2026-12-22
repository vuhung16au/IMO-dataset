/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1985/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1985P1` -> `Imo1985P1`; `public theorem main`
-> `public theorem imo_1985_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Fin.VecNotation

namespace Imo1985P1

open scoped RealInnerProductSpace

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar inner product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- `X` lies on the closed segment from `A` to `B`. -/
@[expose] public def onSegment (A B X : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X = (1 - t) • A + t • B

/-- The quadrilateral `ABCD` is convex with its vertices in the stated cyclic
order, in one of the two possible orientations. The four turning products are
all positive in one orientation and all negative in the other. -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  (0 < cross (B - A) (C - B) ∧
      0 < cross (C - B) (D - C) ∧
        0 < cross (D - C) (A - D) ∧
          0 < cross (A - D) (B - A)) ∨
    (cross (B - A) (C - B) < 0 ∧
      cross (C - B) (D - C) < 0 ∧
        cross (D - C) (A - D) < 0 ∧
          cross (A - D) (B - A) < 0)

/-- `ABCD` is a cyclic quadrilateral with its four vertices distinct and with
`A,B,C,D` in cyclic order. -/
@[expose] public def isCyclicQuadrilateral (A B C D : Plane) : Prop :=
  convexQuadrilateral A B C D ∧
    A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
      ∃ P : Plane, ∃ R : ℝ, 0 < R ∧
        dist P A = R ∧ dist P B = R ∧ dist P C = R ∧ dist P D = R

/-- The segment `PQ` is tangent to the circle with center `O` and radius `r`:
there is a point `T` on the segment such that `OT = r` and `OT` is
perpendicular to `PQ`. -/
@[expose] public def tangentAt (O : Plane) (r : ℝ) (P Q : Plane) : Prop :=
  ∃ T : Plane, onSegment P Q T ∧ dist O T = r ∧
    dot (T - O) (Q - P) = 0

/-- Complete statement of IMO 1985 Problem 1, in the coordinate model of the
Euclidean plane.

`ABCD` is a cyclic quadrilateral in cyclic order with distinct vertices; a
circle of center `O` and radius `r > 0` has `O` on the side `AB` and is
tangent to the three other sides `AD`, `DC`, `CB`. Tangency to a side is
expressed by `tangentAt`, which requires a contact point on the closed side
and a radius perpendicular to that side. The conclusion is
`AD + BC = AB`, with the Euclidean distance. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D O : Plane,
    isCyclicQuadrilateral A B C D →
    onSegment A B O →
    (∃ r : ℝ, 0 < r ∧
      tangentAt O r A D ∧ tangentAt O r D C ∧ tangentAt O r C B) →
    dist A D + dist B C = dist A B

private noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

private noncomputable def rot90 (u : Plane) : Plane := pt (-u 1) (u 0)

private lemma rot90_dot_self (e : Plane) : dot (rot90 e) (rot90 e) = dot e e := by
  simp [rot90, pt, dot]
  ring

private lemma rot90_dot (e u : Plane) : dot u (rot90 e) = -u 0 * e 1 + u 1 * e 0 := by
  simp [rot90, pt, dot]

private lemma rot90_cross (e u : Plane) : cross e u = dot u (rot90 e) := by
  simp [rot90, pt, dot, cross]
  ring

private lemma frame_dot_rot (e u v : Plane) (he : dot e e = 1) :
    dot u e * dot v e + dot u (rot90 e) * dot v (rot90 e) = dot u v := by
  have he' : e 0 * e 0 + e 1 * e 1 = 1 := by simpa [dot] using he
  have h : dot u e * dot v e + dot u (rot90 e) * dot v (rot90 e)
      = dot u v * (e 0 * e 0 + e 1 * e 1) := by
    simp [dot, rot90, pt]
    ring
  rw [h, he', mul_one]

private lemma frame_dot (e f u v : Plane) (he : dot e e = 1)
    (hf : f = rot90 e ∨ f = -rot90 e) :
    dot u e * dot v e + dot u f * dot v f = dot u v := by
  rcases hf with rfl | rfl
  · exact frame_dot_rot e u v he
  · have hneg1 : dot u (-rot90 e) = -dot u (rot90 e) := by simp [dot]; ring
    have hneg2 : dot v (-rot90 e) = -dot v (rot90 e) := by simp [dot]; ring
    rw [hneg1, hneg2, neg_mul_neg]
    exact frame_dot_rot e u v he


private noncomputable def lin (e f u : Plane) : Plane := pt (dot u e) (dot u f)

private lemma lin_zero (e f : Plane) : lin e f 0 = 0 := by
  ext i
  fin_cases i <;> simp [lin, pt, dot]

private lemma lin_add (e f u v : Plane) : lin e f (u + v) = lin e f u + lin e f v := by
  ext i
  fin_cases i <;> simp [lin, pt, dot] <;> ring

private lemma lin_smul (e f : Plane) (c : ℝ) (u : Plane) : lin e f (c • u) = c • lin e f u := by
  ext i
  fin_cases i <;> simp [lin, pt, dot] <;> ring

private lemma lin_sub (e f u v : Plane) : lin e f (u - v) = lin e f u - lin e f v := by
  have h := lin_add e f u (-v)
  have hs := lin_smul e f (-1) v
  simp only [neg_smul, one_smul] at hs
  rw [sub_eq_add_neg, h, hs]
  abel

private lemma dot_self (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [dot]
  ring

private lemma lin_dot (e f u v : Plane) (he : dot e e = 1)
    (hf : f = rot90 e ∨ f = -rot90 e) :
    dot (lin e f u) (lin e f v) = dot u v := by
  have h := frame_dot e f u v he hf
  simp only [lin, pt, dot]
  exact h

private lemma lin_norm (e f u : Plane) (he : dot e e = 1)
    (hf : f = rot90 e ∨ f = -rot90 e) :
    ‖lin e f u‖ = ‖u‖ := by
  have h : ‖lin e f u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← dot_self (lin e f u), ← dot_self u]
    exact lin_dot e f u u he hf
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private noncomputable def axisA (r t : ℝ) : Plane :=
  pt (-(r * (1 + t ^ 2) / (2 * t))) 0

private noncomputable def axisB (r s : ℝ) : Plane :=
  pt (r * (1 + s ^ 2) / (2 * s)) 0

private noncomputable def axisD (r t y : ℝ) : Plane :=
  pt (((1 - t ^ 2) * y - 2 * r * t) / (1 + t ^ 2))
     ((r * (1 - t ^ 2) + 2 * t * y) / (1 + t ^ 2))

private noncomputable def axisC (r s z : ℝ) : Plane :=
  pt ((2 * r * s - (1 - s ^ 2) * z) / (1 + s ^ 2))
     ((r * (1 - s ^ 2) + 2 * s * z) / (1 + s ^ 2))

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity
private lemma one_add_sq_ne (x : ℝ) : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'

private lemma axisA_0 (r t : ℝ) : (axisA r t) 0 = -(r * (1 + t ^ 2) / (2 * t)) := by
  simp [axisA, pt]
private lemma axisA_1 (r t : ℝ) : (axisA r t) 1 = 0 := by
  simp [axisA, pt]
private lemma axisB_0 (r s : ℝ) : (axisB r s) 0 = r * (1 + s ^ 2) / (2 * s) := by
  simp [axisB, pt]
private lemma axisB_1 (r s : ℝ) : (axisB r s) 1 = 0 := by
  simp [axisB, pt]
private lemma axisD_0 (r t y : ℝ) : (axisD r t y) 0 = ((1 - t ^ 2) * y - 2 * r * t) / (1 + t ^ 2) := by
  simp [axisD, pt]
private lemma axisD_1 (r t y : ℝ) : (axisD r t y) 1 = (r * (1 - t ^ 2) + 2 * t * y) / (1 + t ^ 2) := by
  simp [axisD, pt]
private lemma axisC_0 (r s z : ℝ) : (axisC r s z) 0 = (2 * r * s - (1 - s ^ 2) * z) / (1 + s ^ 2) := by
  simp [axisC, pt]
private lemma axisC_1 (r s z : ℝ) : (axisC r s z) 1 = (r * (1 - s ^ 2) + 2 * s * z) / (1 + s ^ 2) := by
  simp [axisC, pt]

private lemma dc_identity (r t s y z : ℝ) (ht : 0 < t) (hs : 0 < s) :
    ((axisC r s z 0 - axisD r t y 0) ^ 2 + (axisC r s z 1 - axisD r t y 1) ^ 2 - (y + z) ^ 2)
      = -4 * (s + t) * ((y + z) * (r - r * s * t) + (s + t) * (y * z - r ^ 2)) /
          ((s ^ 2 + 1) * (t ^ 2 + 1)) := by
  rw [axisC_0, axisC_1, axisD_0, axisD_1]
  field_simp [one_add_sq_ne s, one_add_sq_ne t]
  ring

private lemma dist_sq_pt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt x₁ y₁) (pt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [pt, PiLp.sub_apply]

private lemma axisB_gt_axisA (r t s : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) :
    0 < (axisB r s) 0 - (axisA r t) 0 := by
  rw [axisB_0, axisA_0]
  have h1 : 0 < r * (1 + s ^ 2) / (2 * s) := by positivity
  have h2 : 0 < r * (1 + t ^ 2) / (2 * t) := by positivity
  linarith

private lemma p_zero_of_dc (r t s y z : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hdc : (axisC r s z 0 - axisD r t y 0) ^ 2 + (axisC r s z 1 - axisD r t y 1) ^ 2
      = (y + z) ^ 2) :
    (y + z) * (r - r * s * t) + (s + t) * (y * z - r ^ 2) = 0 := by
  have h := dc_identity r t s y z ht hs
  rw [hdc] at h
  simp only [sub_self] at h
  have hden : (s ^ 2 + 1) * (t ^ 2 + 1) ≠ 0 := by positivity
  have hst : 0 < s + t := by linarith
  have h4 : -4 * (s + t) ≠ 0 := by nlinarith
  have hmul : -4 * (s + t) * ((y + z) * (r - r * s * t) + (s + t) * (y * z - r ^ 2)) = 0 := by
    have h' := congrArg (fun w : ℝ => w * ((s ^ 2 + 1) * (t ^ 2 + 1))) h
    field_simp [hden] at h'
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left h4

private lemma z_of_cyclic (r t s y z : ℝ) (ht : 0 < t)
    (hcyc : s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0) :
    z = (s * (1 + t ^ 2) * y + r * (t ^ 2 - s ^ 2)) / (t * (1 + s ^ 2)) := by
  have htne : t ≠ 0 := ht.ne'
  have hs1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne s
  have h := hcyc
  field_simp [htne, hs1] at h ⊢
  linarith

private lemma p_eq_cyclic (r t s y z : ℝ) (ht : 0 < t)
    (hcyc : s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0) :
    (y + z) * (r - r * s * t) + (s + t) * (y * z - r ^ 2)
      = (r + s * y) * (s + t) * (t ^ 2 + 1) * (y - r * s) / (t * (s ^ 2 + 1)) := by
  rw [z_of_cyclic r t s y z ht hcyc]
  have htne : t ≠ 0 := ht.ne'
  have hs1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne s
  field_simp [htne, hs1]
  ring

private lemma y_eq_rs (r t s y z : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) (hy : 0 ≤ y)
    (hcyc : s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0)
    (hP : (y + z) * (r - r * s * t) + (s + t) * (y * z - r ^ 2) = 0) :
    y = r * s := by
  have hid := p_eq_cyclic r t s y z ht hcyc
  rw [hP] at hid
  have hden : t * (s ^ 2 + 1) ≠ 0 := by positivity
  have hprod : (r + s * y) * (s + t) * (t ^ 2 + 1) * (y - r * s) = 0 := by
    have h' := hid.symm
    field_simp [hden] at h'
    linarith
  have hleft : (r + s * y) * (s + t) * (t ^ 2 + 1) ≠ 0 := by
    have h1 : 0 < r + s * y := by nlinarith [mul_nonneg (le_of_lt hs) hy]
    have h2 : 0 < s + t := by linarith
    have h3 : 0 < t ^ 2 + 1 := by positivity
    positivity
  have hyrs : y - r * s = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact absurd h hleft
    · exact h
  linarith

private lemma z_eq_rt (r t s z : ℝ) (ht : 0 < t)
    (hcyc : s * (1 + t ^ 2) * (r * s) - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0) :
    z = r * t := by
  have htne : t ≠ 0 := ht.ne'
  have hs1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne s
  have h := hcyc
  field_simp [htne, hs1] at h
  ring_nf at h
  have hfac : t * (1 + s ^ 2) * (z - r * t) = 0 := by
    linear_combination -h
  have hne : t * (1 + s ^ 2) ≠ 0 := mul_ne_zero htne hs1
  have hz : z - r * t = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  linarith

private lemma dist_AD_formula (r t s : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) (ht1 : t ≤ 1) :
    dist (axisA r t) (axisD r t (r * s)) = r * (1 - t ^ 2) / (2 * t) + r * s := by
  have hsq : dist (axisA r t) (axisD r t (r * s)) ^ 2
      = (r * (1 - t ^ 2) / (2 * t) + r * s) ^ 2 := by
    unfold axisA axisD
    rw [dist_sq_pt]
    field_simp [ht.ne']
    ring
  have hnn : 0 ≤ r * (1 - t ^ 2) / (2 * t) + r * s := by
    have hposx : 0 ≤ r * (1 - t ^ 2) / (2 * t) := by
      apply div_nonneg
      · have h1 : 0 ≤ t * (1 - t) := mul_nonneg (le_of_lt ht) (by linarith)
        nlinarith [hr, ht, ht1, h1]
      · positivity
    have hposy : 0 ≤ r * s := mul_nonneg (le_of_lt hr) (le_of_lt hs)
    linarith
  exact (sq_eq_sq₀ dist_nonneg hnn).mp hsq

private lemma dist_BC_formula (r t s : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) (hs1 : s ≤ 1) :
    dist (axisB r s) (axisC r s (r * t)) = r * (1 - s ^ 2) / (2 * s) + r * t := by
  have hsq : dist (axisB r s) (axisC r s (r * t)) ^ 2
      = (r * (1 - s ^ 2) / (2 * s) + r * t) ^ 2 := by
    unfold axisB axisC
    rw [dist_sq_pt]
    field_simp [hs.ne']
    ring
  have hnn : 0 ≤ r * (1 - s ^ 2) / (2 * s) + r * t := by
    have hposx : 0 ≤ r * (1 - s ^ 2) / (2 * s) := by
      apply div_nonneg
      · have h1 : 0 ≤ s * (1 - s) := mul_nonneg (le_of_lt hs) (by linarith)
        nlinarith [hr, hs, hs1, h1]
      · positivity
    have hposy : 0 ≤ r * t := mul_nonneg (le_of_lt hr) (le_of_lt ht)
    linarith
  exact (sq_eq_sq₀ dist_nonneg hnn).mp hsq

private lemma dist_AB_formula (r t s : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s) :
    dist (axisA r t) (axisB r s) = r * (1 + t ^ 2) / (2 * t) + r * (1 + s ^ 2) / (2 * s) := by
  have hsq : dist (axisA r t) (axisB r s) ^ 2
      = (r * (1 + t ^ 2) / (2 * t) + r * (1 + s ^ 2) / (2 * s)) ^ 2 := by
    unfold axisA axisB
    rw [dist_sq_pt]
    field_simp [ht.ne', hs.ne']
    ring
  have hnn : 0 ≤ r * (1 + t ^ 2) / (2 * t) + r * (1 + s ^ 2) / (2 * s) := by positivity
  exact (sq_eq_sq₀ dist_nonneg hnn).mp hsq

private lemma p1_algebra (r t s y z : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s)
    (ht1 : t ≤ 1) (hs1 : s ≤ 1) (hy : 0 ≤ y)
    (hcyc : s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0)
    (hdc : (axisC r s z 0 - axisD r t y 0) ^ 2 + (axisC r s z 1 - axisD r t y 1) ^ 2
      = (y + z) ^ 2) :
    dist (axisA r t) (axisD r t y) + dist (axisB r s) (axisC r s z)
      = dist (axisA r t) (axisB r s) := by
  have hP := p_zero_of_dc r t s y z ht hs hdc
  have hy' := y_eq_rs r t s y z hr ht hs hy hcyc hP
  have hcyc' : s * (1 + t ^ 2) * (r * s) - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0 := by
    rwa [hy'] at hcyc
  have hz' := z_eq_rt r t s z ht hcyc'
  rw [hy', hz']
  rw [dist_AD_formula r t s hr ht hs ht1, dist_BC_formula r t s hr ht hs hs1,
    dist_AB_formula r t s hr ht hs]
  field_simp [ht.ne', hs.ne']
  ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring
private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring
private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot, PiLp.sub_apply]; ring
private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot, PiLp.sub_apply]; ring
private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp [dot]; ring
private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp [dot]; ring
private lemma dot_neg_left (u v : Plane) : dot (-u) v = -dot u v := by
  simp [dot]; ring
private lemma dot_neg_right (u v : Plane) : dot u (-v) = -dot u v := by
  simp [dot]; ring

private lemma E_coords
    (a r : ℝ) (A D O E : Plane) (ha : 0 < a) (hr : 0 < r)
    (hO : O = 0) (hA : A = pt (-a) 0)
    (hEon : onSegment A D E) (hEdist : dist O E = r)
    (hEdot : dot (E - O) (D - A) = 0) (hDpos : 0 < D 1) :
    E = pt (-r ^ 2 / a) (r * dist A E / a) := by
  obtain ⟨t, ht0, ht1, hEeq⟩ := hEon
  have hEA : E - A = t • (D - A) := by
    rw [hEeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  have hEdot' : dot E (D - A) = 0 := by
    have h := hEdot
    rw [hO, sub_zero] at h
    exact h
  have hEdge : dot E (E - A) = 0 := by
    rw [hEA, dot_smul_right, hEdot', mul_zero]
  have hEnorm : ‖E‖ = r := by
    have h := hEdist
    rw [hO, dist_eq_norm] at h
    simpa using h
  have hEEr : dot E E = r ^ 2 := by
    rw [dot_self, hEnorm]
  have hEq : dot E E = dot E A := by
    have hsub : dot E (E - A) = dot E E - dot E A := dot_sub_right E E A
    rw [hsub] at hEdge
    linarith
  have hEAdot : dot E A = -a * E 0 := by
    rw [hA]
    simp [pt, dot]
    ring
  have hmul : a * E 0 = -r ^ 2 := by
    linarith
  have hE0 : E 0 = -r ^ 2 / a := by
    rw [eq_div_iff (ne_of_gt ha)]
    linarith [hmul]
  have hE1nonneg : 0 ≤ E 1 := by
    have hE1eq : E 1 = t * D 1 := by
      have h := congrArg (fun X : Plane => X 1) hEeq
      simpa [hA, pt] using h
    rw [hE1eq]
    exact mul_nonneg ht0 (le_of_lt hDpos)
  have hx_sq : (dist A E) ^ 2 = a ^ 2 - r ^ 2 := by
    rw [dist_eq_norm, ← dot_self (A - E)]
    have hcoord : dot (A - E) (A - E) = (-a - E 0) ^ 2 + (E 1) ^ 2 := by
      rw [hA]
      simp [pt, dot, PiLp.sub_apply]
      ring
    rw [hcoord, hE0]
    have hE1sq : E 1 ^ 2 = r ^ 2 - (-r ^ 2 / a) ^ 2 := by
      have hEE : E 0 ^ 2 + E 1 ^ 2 = r ^ 2 := by
        have h := hEEr
        simpa [dot, sq] using h
      rw [hE0] at hEE
      linarith
    rw [hE1sq]
    field_simp [ne_of_gt ha]
    ring
  have hE1_sq : E 1 ^ 2 = (r * dist A E / a) ^ 2 := by
    have hEE : E 0 ^ 2 + E 1 ^ 2 = r ^ 2 := by
      have h := hEEr
      simpa [dot, sq] using h
    rw [hE0] at hEE
    field_simp [ne_of_gt ha] at hEE ⊢
    nlinarith [hEE, hx_sq]
  have hE1 : E 1 = r * dist A E / a := by
    have hnn : 0 ≤ r * dist A E / a := by positivity
    exact (sq_eq_sq₀ hE1nonneg hnn).mp hE1_sq
  ext i
  fin_cases i
  · simpa [pt] using hE0
  · simpa [pt] using hE1

private lemma dist_eq_add_of_onSegment {A D E : Plane} (h : onSegment A D E) :
    dist A E + dist E D = dist A D := by
  obtain ⟨t, ht0, ht1, hEeq⟩ := h
  have h1 : ((1 - t) • A + t • D) - A = t • (D - A) := by
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  have h2 : D - ((1 - t) • A + t • D) = (1 - t) • (D - A) := by
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  rw [hEeq]
  rw [dist_comm A ((1 - t) • A + t • D), dist_comm ((1 - t) • A + t • D) D,
    dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h3 : A - D = -(D - A) := by abel
  rw [h1, h2, h3, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht0, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
  ring

private lemma E_sub_A_eq (a r x : ℝ) (A E : Plane) (ha : 0 < a)
    (hA : A = pt (-a) 0) (hE : E = pt (-r ^ 2 / a) (r * x / a))
    (hx2 : x ^ 2 = a ^ 2 - r ^ 2) :
    E - A = x • pt (x / a) (r / a) := by
  ext i
  fin_cases i
  · simp [hE, hA, pt, PiLp.sub_apply]
    field_simp [ne_of_gt ha]
    nlinarith [hx2]
  · simp [hE, hA, pt, PiLp.sub_apply]
    field_simp [ne_of_gt ha]

private lemma D_coords
    (a r x y : ℝ) (A D E : Plane) (ha : 0 < a) (hr : 0 < r)
    (hA : A = pt (-a) 0) (hE : E = pt (-r ^ 2 / a) (r * x / a))
    (hx0 : 0 ≤ x) (hx2 : x ^ 2 = a ^ 2 - r ^ 2) (hxlen : x = dist A E)
    (hylen : y = dist D E) (hEon : onSegment A D E)
    (hEdot : dot (E - 0) (D - A) = 0) (hDpos : 0 < D 1) :
    D = pt ((x * y - r ^ 2) / a) (r * (x + y) / a) := by
  have hAD_len : dist A D = x + y := by
    have h := dist_eq_add_of_onSegment hEon
    rw [← hxlen, dist_comm E D, ← hylen] at h
    linarith
  have hEA : E - A = x • pt (x / a) (r / a) :=
    E_sub_A_eq a r x A E ha hA hE hx2
  obtain ⟨t, ht0, ht1, hEeq⟩ := hEon
  have hEA_t : E - A = t • (D - A) := by
    rw [hEeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  by_cases hxpos : 0 < x
  · let u : Plane := pt (x / a) (r / a)
    have hu_norm : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [u, pt]
        field_simp [ne_of_gt ha]
        nlinarith [hx2]
      have hnn : 0 ≤ ‖u‖ := norm_nonneg u
      nlinarith
    have hEAu : E - A = x • u := hEA
    have htDA : t • (D - A) = x • u := by
      rw [← hEA_t, hEAu]
    have htne : t ≠ 0 := by
      intro ht
      rw [ht, zero_smul] at htDA
      have hnorm := congrArg norm htDA
      rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hxpos, hu_norm, mul_one] at hnorm
      linarith
    have hnorm_eq : t * ‖D - A‖ = x := by
      have hnorm := congrArg norm htDA
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0,
        abs_of_pos hxpos, hu_norm, mul_one] at hnorm
      exact hnorm
    have hADnorm : ‖D - A‖ = x + y := by
      rw [← hAD_len, dist_eq_norm, norm_sub_rev]
    have htxy : t * (x + y) = x := by
      rw [← hADnorm]; exact hnorm_eq
    have hxdiv : x / t = x + y := by
      field_simp [htne]
      linarith
    have hDA : D - A = (x + y) • u := by
      have h1 : D - A = (x / t) • u := by
        calc D - A = (1 / t) • (t • (D - A)) := by
              rw [smul_smul, one_div, inv_mul_cancel₀ htne, one_smul]
          _ = (1 / t) • (x • u) := by rw [htDA]
          _ = (x / t) • u := by
              rw [smul_smul]
              congr 1
              field_simp [htne]
      rw [hxdiv] at h1
      exact h1
    have hD : D = A + (x + y) • u := by
      rw [← hDA]
      abel
    rw [hD]
    ext i
    fin_cases i
    · simp [hA, u, pt, PiLp.add_apply, PiLp.smul_apply]
      field_simp [ne_of_gt ha]
      nlinarith [hx2]
    · simp [hA, u, pt, PiLp.add_apply, PiLp.smul_apply]
      field_simp [ne_of_gt ha]
  · have hxzero : x = 0 := le_antisymm (not_lt.mp hxpos) hx0
    have hareq : a = r := by
      have hx2' := hx2
      rw [hxzero] at hx2'
      norm_num at hx2'
      have h2 : a ^ 2 = r ^ 2 := by linarith
      exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hr)).mp h2
    have hEA0 : E - A = 0 := by
      rw [hxzero, zero_smul] at hEA
      exact hEA
    have hEAeq : E = A := sub_eq_zero.mp hEA0
    have hAdot : dot A (D - A) = 0 := by
      have h := hEdot
      rw [sub_zero] at h
      rwa [hEAeq] at h
    have hD0 : D 0 = -a := by
      have h := hAdot
      rw [hA] at h
      have hdot : -a * (D 0 + a) = 0 := by
        simpa [pt, dot, PiLp.sub_apply] using h
      have hsum : D 0 + a = 0 := by
        rcases mul_eq_zero.mp hdot with h1 | h1
        · linarith
        · exact h1
      linarith
    have hD1 : D 1 = y := by
      have hdist : dist D E = y := hylen.symm
      rw [hEAeq] at hdist
      have hnorm : ‖D - A‖ = y := by
        rw [← dist_eq_norm]
        exact hdist
      have hDAcoords : D - A = pt 0 (D 1) := by
        ext i
        fin_cases i
        · simp [hA, pt, PiLp.sub_apply, hD0]
        · simp [hA, pt, PiLp.sub_apply]
      have hnorm2 : ‖D - A‖ = D 1 := by
        rw [hDAcoords]
        have hsq : ‖pt 0 (D 1)‖ ^ 2 = (D 1) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [pt]
        exact (sq_eq_sq₀ (norm_nonneg _) (le_of_lt hDpos)).mp hsq
      linarith
    ext i
    fin_cases i
    · simp [hD0, hxzero, hareq, pt]
      field_simp [ne_of_gt hr]
    · simp [hD1, hxzero, hareq, pt]
      field_simp [ne_of_gt hr]

private lemma G_coords
    (b r : ℝ) (B C G O : Plane) (hb : 0 < b) (hr : 0 < r)
    (hB : B = pt b 0)
    (hGon : onSegment C B G) (hGdist : dist O G = r)
    (hGdot : dot (G - O) (B - C) = 0) (hCpos : 0 < C 1)
    (hO : O = 0) :
    G = pt (r ^ 2 / b) (r * dist B G / b) := by
  obtain ⟨t, ht0, ht1, hGeq⟩ := hGon
  have hGB : G - B = (1 - t) • (C - B) := by
    rw [hGeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  have hGdot' : dot G (B - C) = 0 := by
    have h := hGdot
    rw [hO, sub_zero] at h
    exact h
  have hG_CB : dot G (C - B) = 0 := by
    have h : C - B = -(B - C) := by abel
    rw [h, dot_neg_right, hGdot', neg_zero]
  have hGedge : dot G (G - B) = 0 := by
    rw [hGB, dot_smul_right, hG_CB, mul_zero]
  have hGnorm : ‖G‖ = r := by
    have h := hGdist
    rw [hO, dist_eq_norm] at h
    simpa using h
  have hGGr : dot G G = r ^ 2 := by
    rw [dot_self, hGnorm]
  have hEq : dot G G = dot G B := by
    have hsub : dot G (G - B) = dot G G - dot G B := dot_sub_right G G B
    rw [hsub] at hGedge
    linarith
  have hGBdot : dot G B = b * G 0 := by
    rw [hB]
    simp [pt, dot]
    ring
  have hmul : b * G 0 = r ^ 2 := by
    linarith
  have hG0 : G 0 = r ^ 2 / b := by
    rw [eq_div_iff (ne_of_gt hb)]
    linarith [hmul]
  have hG1nonneg : 0 ≤ G 1 := by
    have hG1eq : G 1 = (1 - t) * C 1 := by
      have h := congrArg (fun X : Plane => X 1) hGeq
      simpa [hB, pt] using h
    rw [hG1eq]
    exact mul_nonneg (by linarith) (le_of_lt hCpos)
  have hw_sq : (dist B G) ^ 2 = b ^ 2 - r ^ 2 := by
    rw [dist_eq_norm, ← dot_self (B - G)]
    have hcoord : dot (B - G) (B - G) = (b - G 0) ^ 2 + (G 1) ^ 2 := by
      rw [hB]
      simp [pt, dot, PiLp.sub_apply]
      ring
    rw [hcoord, hG0]
    have hG1sq : G 1 ^ 2 = r ^ 2 - (r ^ 2 / b) ^ 2 := by
      have hGG : G 0 ^ 2 + G 1 ^ 2 = r ^ 2 := by
        have h := hGGr
        simpa [dot, sq] using h
      rw [hG0] at hGG
      linarith
    rw [hG1sq]
    field_simp [ne_of_gt hb]
    ring
  have hG1_sq : G 1 ^ 2 = (r * dist B G / b) ^ 2 := by
    have hGG : G 0 ^ 2 + G 1 ^ 2 = r ^ 2 := by
      have h := hGGr
      simpa [dot, sq] using h
    rw [hG0] at hGG
    field_simp [ne_of_gt hb] at hGG ⊢
    nlinarith [hGG, hw_sq]
  have hG1 : G 1 = r * dist B G / b := by
    have hnn : 0 ≤ r * dist B G / b := by positivity
    exact (sq_eq_sq₀ hG1nonneg hnn).mp hG1_sq
  ext i
  fin_cases i
  · simpa [pt] using hG0
  · simpa [pt] using hG1

private lemma G_sub_B_eq (b r w : ℝ) (B G : Plane) (hb : 0 < b)
    (hB : B = pt b 0) (hG : G = pt (r ^ 2 / b) (r * w / b))
    (hw2 : w ^ 2 = b ^ 2 - r ^ 2) :
    G - B = w • pt (-w / b) (r / b) := by
  ext i
  fin_cases i
  · simp [hG, hB, pt, PiLp.sub_apply]
    field_simp [ne_of_gt hb]
    nlinarith [hw2]
  · simp [hG, hB, pt, PiLp.sub_apply]
    field_simp [ne_of_gt hb]

private lemma C_coords
    (b r w z : ℝ) (B C G O : Plane) (hb : 0 < b) (hr : 0 < r)
    (hB : B = pt b 0) (hG : G = pt (r ^ 2 / b) (r * w / b))
    (hw0 : 0 ≤ w) (hw2 : w ^ 2 = b ^ 2 - r ^ 2) (hwlen : w = dist B G)
    (hzlen : z = dist C G) (hGon : onSegment C B G)
    (hGdot : dot (G - O) (B - C) = 0) (hO : O = 0) (hCpos : 0 < C 1) :
    C = pt ((r ^ 2 - z * w) / b) (r * (w + z) / b) := by
  have hBC_len : dist B C = w + z := by
    have h := dist_eq_add_of_onSegment hGon
    rw [← hzlen, dist_comm G B, ← hwlen, dist_comm C B] at h
    linarith
  have hGB_vec : G - B = w • pt (-w / b) (r / b) :=
    G_sub_B_eq b r w B G hb hB hG hw2
  obtain ⟨t, ht0, ht1, hGeq⟩ := hGon
  have hGB_t : G - B = (1 - t) • (C - B) := by
    rw [hGeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  by_cases hwpos : 0 < w
  · let v : Plane := pt (-w / b) (r / b)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        simp [v, pt]
        field_simp [ne_of_gt hb]
        nlinarith [hw2]
      have hnn := norm_nonneg v
      nlinarith
    have hGBv : G - B = w • v := hGB_vec
    have hsCB : (1 - t) • (C - B) = w • v := by
      rw [← hGB_t, hGBv]
    have hsne : 1 - t ≠ 0 := by
      intro hs
      rw [hs, zero_smul] at hsCB
      have hnorm := congrArg norm hsCB
      rw [norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hwpos, hv_norm, mul_one] at hnorm
      linarith
    have hnorm_eq : (1 - t) * ‖C - B‖ = w := by
      have hnorm := congrArg norm hsCB
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_pos hwpos, hv_norm, mul_one] at hnorm
      exact hnorm
    have hBCnorm : ‖C - B‖ = w + z := by
      rw [← hBC_len, dist_eq_norm, norm_sub_rev]
    have hslen : (1 - t) * (w + z) = w := by
      rw [← hBCnorm]; exact hnorm_eq
    have hwdiv : w / (1 - t) = w + z := by
      field_simp [hsne]
      linarith
    have hCB : C - B = (w + z) • v := by
      have h1 : C - B = (w / (1 - t)) • v := by
        calc C - B = (1 / (1 - t)) • ((1 - t) • (C - B)) := by
              rw [smul_smul, one_div, inv_mul_cancel₀ hsne, one_smul]
          _ = (1 / (1 - t)) • (w • v) := by rw [hsCB]
          _ = (w / (1 - t)) • v := by
              rw [smul_smul]
              congr 1
              field_simp [hsne]
      rw [hwdiv] at h1
      exact h1
    have hC : C = B + (w + z) • v := by
      rw [← hCB]
      abel
    rw [hC]
    ext i
    fin_cases i
    · simp [hB, v, pt, PiLp.add_apply, PiLp.smul_apply]
      field_simp [ne_of_gt hb]
      nlinarith [hw2]
    · simp [hB, v, pt, PiLp.add_apply, PiLp.smul_apply]
      field_simp [ne_of_gt hb]
  · have hwzero : w = 0 := le_antisymm (not_lt.mp hwpos) hw0
    have hbreq : b = r := by
      have hw2' := hw2
      rw [hwzero] at hw2'
      norm_num at hw2'
      have h2 : b ^ 2 = r ^ 2 := by linarith
      exact (sq_eq_sq₀ (le_of_lt hb) (le_of_lt hr)).mp h2
    have hGB0 : G - B = 0 := by
      rw [hwzero, zero_smul] at hGB_vec
      exact hGB_vec
    have hGB_eq : G = B := sub_eq_zero.mp hGB0
    have hGdot' : dot G (B - C) = 0 := by
      have h := hGdot
      rw [hO, sub_zero] at h
      exact h
    have hC0 : C 0 = b := by
      have h := hGdot'
      rw [hGB_eq, hB] at h
      have hdot : b * (b - C 0) = 0 := by
        simpa [pt, dot, PiLp.sub_apply] using h
      have hbne : b ≠ 0 := ne_of_gt hb
      have hsum : b - C 0 = 0 := by
        rcases mul_eq_zero.mp hdot with h1 | h1
        · exact absurd h1 hbne
        · exact h1
      linarith
    have hC1 : C 1 = z := by
      have hdist : dist C G = z := hzlen.symm
      rw [hGB_eq] at hdist
      have hnorm : ‖C - B‖ = z := by
        rw [← dist_eq_norm]
        exact hdist
      have hCBcoords : C - B = pt (C 0 - b) (C 1) := by
        ext i
        fin_cases i <;> simp [hB, pt, PiLp.sub_apply]
      have hnorm2 : ‖C - B‖ = C 1 := by
        rw [hCBcoords, hC0]
        have hsq : ‖pt (b - b) (C 1)‖ ^ 2 = (C 1) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [pt]
        exact (sq_eq_sq₀ (norm_nonneg _) (le_of_lt hCpos)).mp hsq
      linarith
    ext i
    fin_cases i
    · simp [hC0, hwzero, hbreq, pt]
      field_simp [ne_of_gt hr]
    · simp [hC1, hwzero, hbreq, pt]
      field_simp [ne_of_gt hr]

set_option maxRecDepth 10000 in
private lemma cyclic_elim_identity (r t s y z p1 : ℝ) (ht : 0 < t) (hs : 0 < s) :
    let A0 := -(r * (1 + t ^ 2) / (2 * t))
    let B0 := r * (1 + s ^ 2) / (2 * s)
    let p0 := (A0 + B0) / 2
    let D0 := ((1 - t ^ 2) * y - 2 * r * t) / (1 + t ^ 2)
    let D1 := (r * (1 - t ^ 2) + 2 * t * y) / (1 + t ^ 2)
    let C0 := (2 * r * s - (1 - s ^ 2) * z) / (1 + s ^ 2)
    let C1 := (r * (1 - s ^ 2) + 2 * s * z) / (1 + s ^ 2)
    (((C0 - p0) ^ 2 + (C1 - p1) ^ 2 - ((A0 - p0) ^ 2 + (0 - p1) ^ 2)) * D1
      - ((D0 - p0) ^ 2 + (D1 - p1) ^ 2 - ((A0 - p0) ^ 2 + (0 - p1) ^ 2)) * C1)
      = -(r * (1 - s ^ 2) + 2 * s * z) * (r * (1 - t ^ 2) + 2 * t * y)
          * (s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2))
          / (2 * s * t * (s ^ 2 + 1) * (t ^ 2 + 1)) := by
  dsimp only
  field_simp [ht.ne', hs.ne', one_add_sq_ne s, one_add_sq_ne t]
  ring

private lemma cyclic_elim_axis (r t s y z p0 p1 : ℝ) (ht : 0 < t) (hs : 0 < s)
    (hp0 : p0 = ((axisA r t) 0 + (axisB r s) 0) / 2) :
    (((axisC r s z) 0 - p0) ^ 2 + ((axisC r s z) 1 - p1) ^ 2
        - (((axisA r t) 0 - p0) ^ 2 + ((axisA r t) 1 - p1) ^ 2)) * ((axisD r t y) 1)
      - (((axisD r t y) 0 - p0) ^ 2 + ((axisD r t y) 1 - p1) ^ 2
        - (((axisA r t) 0 - p0) ^ 2 + ((axisA r t) 1 - p1) ^ 2)) * ((axisC r s z) 1)
      = -(r * (1 - s ^ 2) + 2 * s * z) * (r * (1 - t ^ 2) + 2 * t * y)
          * (s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2))
          / (2 * s * t * (s ^ 2 + 1) * (t ^ 2 + 1)) := by
  rw [hp0]
  simp only [axisA_0, axisA_1, axisB_0, axisC_0, axisC_1, axisD_0, axisD_1]
  field_simp [ht.ne', hs.ne', one_add_sq_ne s, one_add_sq_ne t]
  ring

private lemma pt_self (P : Plane) : P = pt (P 0) (P 1) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma dist_sq_to_pt (P : Plane) (x y : ℝ) :
    dist P (pt x y) ^ 2 = (P 0 - x) ^ 2 + (P 1 - y) ^ 2 := by
  have h : P = pt (P 0) (P 1) := pt_self P
  rw [h]
  exact dist_sq_pt (P 0) (P 1) x y

private lemma cyclic_relation_ts
    (r t s y z : ℝ) (P : Plane) (R : ℝ) (hr : 0 < r) (ht : 0 < t) (hs : 0 < s)
    (hPA : dist P (axisA r t) = R) (hPB : dist P (axisB r s) = R)
    (hPD : dist P (axisD r t y) = R) (hPC : dist P (axisC r s z) = R)
    (hDpos : 0 < (axisD r t y) 1) (hCpos : 0 < (axisC r s z) 1) :
    s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0 := by
  let p0 : ℝ := P 0
  let p1 : ℝ := P 1
  have hPA2 : (p0 - (axisA r t) 0) ^ 2 + (p1 - (axisA r t) 1) ^ 2 = R ^ 2 := by
    have h := congrArg (fun w : ℝ => w ^ 2) hPA
    rw [show axisA r t = pt ((axisA r t) 0) ((axisA r t) 1) from (pt_self (axisA r t)),
      dist_sq_to_pt] at h
    simpa [p0, p1] using h
  have hPB2 : (p0 - (axisB r s) 0) ^ 2 + (p1 - (axisB r s) 1) ^ 2 = R ^ 2 := by
    have h := congrArg (fun w : ℝ => w ^ 2) hPB
    rw [show axisB r s = pt ((axisB r s) 0) ((axisB r s) 1) from (pt_self (axisB r s)),
      dist_sq_to_pt] at h
    simpa [p0, p1] using h
  have hPD2 : (p0 - (axisD r t y) 0) ^ 2 + (p1 - (axisD r t y) 1) ^ 2 = R ^ 2 := by
    have h := congrArg (fun w : ℝ => w ^ 2) hPD
    rw [show axisD r t y = pt ((axisD r t y) 0) ((axisD r t y) 1) from (pt_self (axisD r t y)),
      dist_sq_to_pt] at h
    simpa [p0, p1] using h
  have hPC2 : (p0 - (axisC r s z) 0) ^ 2 + (p1 - (axisC r s z) 1) ^ 2 = R ^ 2 := by
    have h := congrArg (fun w : ℝ => w ^ 2) hPC
    rw [show axisC r s z = pt ((axisC r s z) 0) ((axisC r s z) 1) from (pt_self (axisC r s z)),
      dist_sq_to_pt] at h
    simpa [p0, p1] using h
  have hA1 : (axisA r t) 1 = 0 := axisA_1 r t
  have hB1 : (axisB r s) 1 = 0 := axisB_1 r s
  have hPA2' : (p0 - (axisA r t) 0) ^ 2 + p1 ^ 2 = R ^ 2 := by
    simpa [hA1] using hPA2
  have hPB2' : (p0 - (axisB r s) 0) ^ 2 + p1 ^ 2 = R ^ 2 := by
    simpa [hB1] using hPB2
  have hdiff : (p0 - (axisA r t) 0) ^ 2 = (p0 - (axisB r s) 0) ^ 2 := by
    linarith
  have hfac : ((axisB r s) 0 - (axisA r t) 0) * (2 * p0 - (axisA r t) 0 - (axisB r s) 0) = 0 := by
    have hid : (p0 - (axisA r t) 0) ^ 2 - (p0 - (axisB r s) 0) ^ 2
        = ((axisB r s) 0 - (axisA r t) 0) * (2 * p0 - (axisA r t) 0 - (axisB r s) 0) := by ring
    linarith
  have hBAne : (axisB r s) 0 - (axisA r t) 0 ≠ 0 :=
    ne_of_gt (axisB_gt_axisA r t s hr ht hs)
  have hp0 : p0 = ((axisA r t) 0 + (axisB r s) 0) / 2 := by
    have hsum : 2 * p0 - (axisA r t) 0 - (axisB r s) 0 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hBAne
    linarith
  let ED : ℝ := (p0 - (axisD r t y) 0) ^ 2 + (p1 - (axisD r t y) 1) ^ 2
    - ((p0 - (axisA r t) 0) ^ 2 + (p1 - (axisA r t) 1) ^ 2)
  let EC : ℝ := (p0 - (axisC r s z) 0) ^ 2 + (p1 - (axisC r s z) 1) ^ 2
    - ((p0 - (axisA r t) 0) ^ 2 + (p1 - (axisA r t) 1) ^ 2)
  have hED0 : ED = 0 := by dsimp [ED]; linarith
  have hEC0 : EC = 0 := by dsimp [EC]; linarith
  have hcomb : EC * (axisD r t y) 1 - ED * (axisC r s z) 1 = 0 := by
    rw [hED0, hEC0]; ring
  have hcomb' : (((axisC r s z) 0 - p0) ^ 2 + ((axisC r s z) 1 - p1) ^ 2
        - (((axisA r t) 0 - p0) ^ 2 + ((axisA r t) 1 - p1) ^ 2)) * ((axisD r t y) 1)
      - (((axisD r t y) 0 - p0) ^ 2 + ((axisD r t y) 1 - p1) ^ 2
        - (((axisA r t) 0 - p0) ^ 2 + ((axisA r t) 1 - p1) ^ 2)) * ((axisC r s z) 1) = 0 := by
    dsimp [EC, ED] at hcomb
    linear_combination hcomb
  have hid := cyclic_elim_axis r t s y z p0 p1 ht hs hp0
  rw [hcomb'] at hid
  have hden : 2 * s * t * (s ^ 2 + 1) * (t ^ 2 + 1) ≠ 0 := by positivity
  have hnum : -(r * (1 - s ^ 2) + 2 * s * z) * (r * (1 - t ^ 2) + 2 * t * y)
      * (s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2)) = 0 := by
    have hzero : -(r * (1 - s ^ 2) + 2 * s * z) * (r * (1 - t ^ 2) + 2 * t * y)
        * (s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2))
        / (2 * s * t * (s ^ 2 + 1) * (t ^ 2 + 1)) = 0 := hid.symm
    exact (div_eq_zero_iff.mp hzero).resolve_right hden
  have hDfac : r * (1 - t ^ 2) + 2 * t * y ≠ 0 := by
    have h := hDpos
    rw [axisD_1] at h
    have h1 : 1 + t ^ 2 ≠ 0 := one_add_sq_ne t
    intro h0
    rw [h0, zero_div] at h
    linarith
  have hCfac : r * (1 - s ^ 2) + 2 * s * z ≠ 0 := by
    have h := hCpos
    rw [axisC_1] at h
    have h1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne s
    intro h0
    rw [h0, zero_div] at h
    linarith
  have hneg : -(r * (1 - s ^ 2) + 2 * s * z) ≠ 0 := neg_ne_zero.mpr hCfac
  have hlin : s * (1 + t ^ 2) * y - t * (1 + s ^ 2) * z + r * (t ^ 2 - s ^ 2) = 0 := by
    rcases mul_eq_zero.mp hnum with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hneg
      · exact absurd h2 hDfac
    · exact h
  exact hlin

private lemma param_props {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx0 : 0 ≤ x)
    (hx2 : x ^ 2 = a ^ 2 - r ^ 2) :
    let t := (a - x) / r
    0 < t ∧ t ≤ 1 ∧ a = r * (1 + t ^ 2) / (2 * t) ∧ x = r * (1 - t ^ 2) / (2 * t) := by
  intro t
  have hsum : 0 < a + x := by linarith
  have hprod : (a - x) * (a + x) = r ^ 2 := by nlinarith [hx2]
  have hdiff : 0 < a - x := by
    by_contra hnot
    have hle : a - x ≤ 0 := le_of_not_gt hnot
    have hnonpos : (a - x) * (a + x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum)
    nlinarith [hprod, hr]
  have htpos : 0 < t := by
    dsimp [t]
    exact div_pos hdiff hr
  have htne : t ≠ 0 := htpos.ne'
  have h1 : a - x = r * t := by
    dsimp [t]
    field_simp [hr.ne']
  have h2 : a + x = r / t := by
    rw [eq_div_iff htne]
    have hp : (r * t) * (a + x) = r ^ 2 := by
      rw [← h1]; exact hprod
    have hrne : r ≠ 0 := hr.ne'
    field_simp [hrne] at hp
    linarith
  have hsq_le : (a - x) ^ 2 ≤ r ^ 2 := by
    have hcalc : (a - x) ^ 2 = r ^ 2 - 2 * x * (a - x) := by nlinarith [hx2]
    nlinarith [hcalc, hx0, hdiff]
  have hle_r : a - x ≤ r := (sq_le_sq₀ (le_of_lt hdiff) (le_of_lt hr)).mp hsq_le
  have htle : t ≤ 1 := by
    dsimp [t]
    rw [div_le_one hr]
    exact hle_r
  have ha_formula : a = r * (1 + t ^ 2) / (2 * t) := by
    field_simp [htne]
    nlinarith [h1, h2]
  have hx_formula : x = r * (1 - t ^ 2) / (2 * t) := by
    field_simp [htne]
    nlinarith [h1, h2]
  exact ⟨htpos, htle, ha_formula, hx_formula⟩

private lemma dot_eq_inner (u v : Plane) : dot u v = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [dot, mul_comm]

private lemma tangent_len_eq {D E F : Plane} {r : ℝ}
    (hEdist : ‖E‖ = r) (hFdist : ‖F‖ = r)
    (hEdot : dot E (D - E) = 0) (hFdot : dot F (D - F) = 0) :
    dist D E = dist D F := by
  have hEinner : ⟪E, D - E⟫ = 0 := by
    rw [← dot_eq_inner]; exact hEdot
  have hFinner : ⟪F, D - F⟫ = 0 := by
    rw [← dot_eq_inner]; exact hFdot
  have hE_perp : ⟪D, E⟫ = ‖E‖ ^ 2 := by
    rw [inner_sub_right] at hEinner
    have h1 : ⟪E, E⟫ = ‖E‖ ^ 2 := real_inner_self_eq_norm_sq E
    rw [real_inner_comm E D]
    linarith
  have hF_perp : ⟪D, F⟫ = ‖F‖ ^ 2 := by
    rw [inner_sub_right] at hFinner
    have h1 : ⟪F, F⟫ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F
    rw [real_inner_comm F D]
    linarith
  have hDsqE : ‖D - E‖ ^ 2 = ‖D‖ ^ 2 - ‖E‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [hE_perp]
  have hDsqF : ‖D - F‖ ^ 2 = ‖D‖ ^ 2 - ‖F‖ ^ 2 := by
    rw [norm_sub_sq_real]
    nlinarith [hF_perp]
  have hsq : dist D E ^ 2 = dist D F ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, hDsqE, hDsqF, hEdist, hFdist]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private def fourCyclic (A B C D : Plane) : Prop :=
  ∃ (P : Plane) (R : ℝ), 0 < R ∧ dist P A = R ∧ dist P B = R ∧ dist P C = R ∧ dist P D = R

private lemma p1_normalized
    (a b : ℝ) (A B C D O : Plane)
    (hO : O = 0) (hA : A = pt (-a) 0) (hB : B = pt b 0)
    (ha : 0 < a) (hb : 0 < b) (hDpos : 0 < D 1) (hCpos : 0 < C 1)
    (hcyc : fourCyclic A B C D)
    (htan : ∃ r : ℝ, 0 < r ∧ tangentAt O r A D ∧ tangentAt O r D C ∧ tangentAt O r C B) :
    dist A D + dist B C = dist A B := by
  obtain ⟨r, hr, htanAD, htanDC, htanCB⟩ := htan
  obtain ⟨E, hEon, hEdist, hEdot⟩ := htanAD
  let x : ℝ := dist A E
  let y : ℝ := dist D E
  have hx0 : 0 ≤ x := dist_nonneg
  have hE := E_coords a r A D O E ha hr hO hA hEon hEdist hEdot hDpos
  have hE' : E = pt (-r ^ 2 / a) (r * x / a) := by
    have h := hE
    simpa [x] using h
  have hEnorm : ‖E‖ = r := by
    have h := hEdist
    rw [hO, dist_eq_norm] at h
    simpa using h
  have hEE_sq : E 0 ^ 2 + E 1 ^ 2 = r ^ 2 := by
    have h : dot E E = r ^ 2 := by rw [dot_self, hEnorm]
    have h' := h
    simpa [dot, sq] using h'
  have hx2 : x ^ 2 = a ^ 2 - r ^ 2 := by
    have h := hEE_sq
    rw [hE'] at h
    simp [pt] at h
    field_simp [ne_of_gt ha] at h
    nlinarith [h, hr]
  have hEdot0 : dot (E - 0) (D - A) = 0 := by rwa [hO] at hEdot
  have hD := D_coords a r x y A D E ha hr hA hE' hx0 hx2 (by rfl) (by rfl) hEon hEdot0 hDpos
  have hD' : D = pt ((x * y - r ^ 2) / a) (r * (x + y) / a) := hD
  obtain ⟨G, hGon, hGdist, hGdot⟩ := htanCB
  let w : ℝ := dist B G
  let z : ℝ := dist C G
  have hw0 : 0 ≤ w := dist_nonneg
  have hG := G_coords b r B C G O hb hr hB hGon hGdist hGdot hCpos hO
  have hG' : G = pt (r ^ 2 / b) (r * w / b) := by
    have h := hG
    simpa [w] using h
  have hGnorm : ‖G‖ = r := by
    have h := hGdist
    rw [hO, dist_eq_norm] at h
    simpa using h
  have hGG_sq : G 0 ^ 2 + G 1 ^ 2 = r ^ 2 := by
    have h : dot G G = r ^ 2 := by rw [dot_self, hGnorm]
    have h' := h
    simpa [dot, sq] using h'
  have hw2 : w ^ 2 = b ^ 2 - r ^ 2 := by
    have h := hGG_sq
    rw [hG'] at h
    simp [pt] at h
    field_simp [ne_of_gt hb] at h
    nlinarith [h, hr]
  have hC := C_coords b r w z B C G O hb hr hB hG' hw0 hw2 (by rfl) (by rfl) hGon hGdot hO hCpos
  have hC' : C = pt ((r ^ 2 - z * w) / b) (r * (w + z) / b) := hC
  obtain ⟨htpos, htle, ha_t, hx_t⟩ := param_props (a := a) (r := r) (x := x) ha hr hx0 hx2
  obtain ⟨hspos, hsle, hb_s, hw_s⟩ := param_props (a := b) (r := r) (x := w) hb hr hw0 hw2
  let t : ℝ := (a - x) / r
  let s : ℝ := (b - w) / r
  have htpos' : 0 < t := htpos
  have htle' : t ≤ 1 := htle
  have hspos' : 0 < s := hspos
  have hsle' : s ≤ 1 := hsle
  have ha_t' : a = r * (1 + t ^ 2) / (2 * t) := ha_t
  have hx_t' : x = r * (1 - t ^ 2) / (2 * t) := hx_t
  have hb_s' : b = r * (1 + s ^ 2) / (2 * s) := hb_s
  have hw_s' : w = r * (1 - s ^ 2) / (2 * s) := hw_s
  have hA_axis : A = axisA r t := by
    rw [hA, ha_t']
    rfl
  have hB_axis : B = axisB r s := by
    rw [hB, hb_s']
    rfl
  have hD_axis : D = axisD r t y := by
    rw [hD']
    ext i
    fin_cases i
    · simp [axisD, pt, ha_t', hx_t']
      field_simp [ne_of_gt htpos', ne_of_gt hr]
    · simp [axisD, pt, ha_t', hx_t']
      field_simp [ne_of_gt htpos', ne_of_gt hr]
  have hC_axis : C = axisC r s z := by
    rw [hC']
    ext i
    fin_cases i
    · simp [axisC, pt, hb_s', hw_s']
      field_simp [ne_of_gt hspos', ne_of_gt hr]
    · simp [axisC, pt, hb_s', hw_s']
      field_simp [ne_of_gt hspos', ne_of_gt hr]
  obtain ⟨F, hFon, hFdist, hFdot⟩ := htanDC
  have hFnorm : ‖F‖ = r := by
    have h := hFdist
    rw [hO, dist_eq_norm] at h
    simpa using h
  have hEdot1 : dot E (D - A) = 0 := by
    have h := hEdot0
    simpa using h
  have hEperp : dot E (D - E) = 0 := by
    obtain ⟨tE, htE0, htE1, hEeq⟩ := hEon
    have hEA : E - A = tE • (D - A) := by
      rw [hEeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hEEA : dot E (E - A) = 0 := by
      rw [hEA, dot_smul_right, hEdot1, mul_zero]
    have hDE : D - E = (D - A) - (E - A) := by abel
    rw [hDE, dot_sub_right, hEdot1, hEEA, sub_zero]
  have hFperp : dot F (D - F) = 0 := by
    obtain ⟨sF, hsF0, hsF1, hFeq⟩ := hFon
    have hDF : D - F = sF • (D - C) := by
      rw [hFeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hdotCD : dot F (D - C) = 0 := by
      have hD_C : D - C = -(C - D) := by abel
      rw [hD_C, dot_neg_right]
      have h := hFdot
      rw [hO, sub_zero] at h
      rw [h, neg_zero]
    rw [hDF, dot_smul_right, hdotCD, mul_zero]
  have hGdot1 : dot G (B - C) = 0 := by
    have h := hGdot
    rw [hO, sub_zero] at h
    exact h
  have hGperp : dot G (C - G) = 0 := by
    obtain ⟨tG, htG0, htG1, hGeq⟩ := hGon
    have hGC : G - C = tG • (B - C) := by
      rw [hGeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hGGC : dot G (G - C) = 0 := by
      rw [hGC, dot_smul_right, hGdot1, mul_zero]
    have hCG : C - G = -(G - C) := by abel
    rw [hCG, dot_neg_right, hGGC, neg_zero]
  have hFperpC : dot F (C - F) = 0 := by
    obtain ⟨sF, hsF0, hsF1, hFeq⟩ := hFon
    have hCF : C - F = (1 - sF) • (C - D) := by
      rw [hFeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hFdot0 : dot F (C - D) = 0 := by
      have h := hFdot
      rw [hO, sub_zero] at h
      exact h
    rw [hCF, dot_smul_right, hFdot0, mul_zero]
  have hDE_DF : dist D E = dist D F :=
    tangent_len_eq (D := D) (E := E) (F := F) (r := r) hEnorm hFnorm hEperp hFperp
  have hCG_CF : dist C G = dist C F :=
    tangent_len_eq (D := C) (E := G) (F := F) (r := r) hGnorm hFnorm hGperp hFperpC
  have hDC_len : dist D C = y + z := by
    have h := dist_eq_add_of_onSegment hFon
    have hDF : dist D F = y := by
      rw [← hDE_DF]
    have hFC : dist F C = z := by
      rw [dist_comm F C, ← hCG_CF]
    rw [hDF, hFC] at h
    exact h.symm
  have hdc_sq : (axisC r s z 0 - axisD r t y 0) ^ 2 + (axisC r s z 1 - axisD r t y 1) ^ 2
      = (y + z) ^ 2 := by
    have h := hDC_len
    rw [hD_axis, hC_axis] at h
    have hsq : dist (axisD r t y) (axisC r s z) ^ 2
        = (axisC r s z 0 - axisD r t y 0) ^ 2 + (axisC r s z 1 - axisD r t y 1) ^ 2 := by
      unfold axisD axisC
      rw [dist_sq_pt]
      simp [pt]
      ring
    rw [← hsq, h]
  obtain ⟨P, R, hRpos, hPA, hPB, hPC, hPD⟩ := hcyc
  have hPA' : dist P (axisA r t) = R := by rwa [hA_axis] at hPA
  have hPB' : dist P (axisB r s) = R := by rwa [hB_axis] at hPB
  have hPC' : dist P (axisC r s z) = R := by rwa [hC_axis] at hPC
  have hPD' : dist P (axisD r t y) = R := by rwa [hD_axis] at hPD
  have hDpos' : 0 < (axisD r t y) 1 := by rwa [← hD_axis]
  have hCpos' : 0 < (axisC r s z) 1 := by rwa [← hC_axis]
  have hcyc_ts := cyclic_relation_ts r t s y z P R hr htpos' hspos' hPA' hPB' hPD' hPC' hDpos' hCpos'
  have halg := p1_algebra r t s y z hr htpos' hspos' htle' hsle' dist_nonneg hcyc_ts hdc_sq
  rw [← hA_axis, ← hD_axis, ← hB_axis, ← hC_axis] at halg
  exact halg

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross, PiLp.sub_apply]; ring
private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross, PiLp.sub_apply]; ring
private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp [cross]; ring
private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp [cross]; ring
private lemma cross_neg_left (u v : Plane) : cross (-u) v = -cross u v := by
  simp [cross]; ring
private lemma cross_neg_right (u v : Plane) : cross u (-v) = -cross u v := by
  simp [cross]; ring
private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp [cross]; ring

private noncomputable def mapT (O e f : Plane) (X : Plane) : Plane := lin e f (X - O)

private lemma mapT_O (O e f : Plane) : mapT O e f O = 0 := by
  simp [mapT, lin_zero]

private lemma mapT_sub (O e f X Y : Plane) :
    mapT O e f X - mapT O e f Y = lin e f (X - Y) := by
  dsimp [mapT]
  rw [← lin_sub]
  congr 1
  abel

private lemma mapT_dist (O e f : Plane) (he : dot e e = 1) (hf : f = rot90 e ∨ f = -rot90 e)
    (X Y : Plane) :
    dist (mapT O e f X) (mapT O e f Y) = dist X Y := by
  rw [dist_eq_norm, dist_eq_norm, mapT_sub, lin_norm e f (X - Y) he hf]

private lemma mapT_dot (O e f : Plane) (he : dot e e = 1) (hf : f = rot90 e ∨ f = -rot90 e)
    (X Y Z W : Plane) :
    dot (mapT O e f X - mapT O e f Y) (mapT O e f Z - mapT O e f W)
      = dot (X - Y) (Z - W) := by
  rw [mapT_sub, mapT_sub]
  exact lin_dot e f (X - Y) (Z - W) he hf

private lemma lin_affine (e f : Plane) (A B : Plane) (t : ℝ) :
    lin e f ((1 - t) • A + t • B) = (1 - t) • lin e f A + t • lin e f B := by
  rw [lin_add, lin_smul, lin_smul]

private lemma mapT_segment (O e f A B X : Plane) (h : onSegment A B X) :
    onSegment (mapT O e f A) (mapT O e f B) (mapT O e f X) := by
  obtain ⟨t, ht0, ht1, hX⟩ := h
  refine ⟨t, ht0, ht1, ?_⟩
  rw [hX]
  dsimp [mapT]
  have heq : (1 - t) • A + t • B - O = (1 - t) • (A - O) + t • (B - O) := by
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  rw [heq, lin_affine]

private lemma mapT_tangent (O e f P Q : Plane) (he : dot e e = 1)
    (hf : f = rot90 e ∨ f = -rot90 e) {r : ℝ} (h : tangentAt O r P Q) :
    tangentAt (mapT O e f O) r (mapT O e f P) (mapT O e f Q) := by
  obtain ⟨T0, hT0on, hT0dist, hT0dot⟩ := h
  refine ⟨mapT O e f T0, mapT_segment O e f P Q T0 hT0on, ?_, ?_⟩
  · have hdist := mapT_dist O e f he hf O T0
    rw [mapT_O] at hdist ⊢
    rw [hdist, hT0dist]
  · have hdot := mapT_dot O e f he hf T0 O Q P
    rw [mapT_O] at hdot ⊢
    rw [hdot, hT0dot]

private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring
private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring
private lemma cross_skew (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma convex_cross_same_side {A B C D : Plane} (h : convexQuadrilateral A B C D) :
    (0 < cross (B - A) (C - A) ∧ 0 < cross (B - A) (D - A)) ∨
    (cross (B - A) (C - A) < 0 ∧ cross (B - A) (D - A) < 0) := by
  have hC : cross (B - A) (C - A) = cross (B - A) (C - B) := by
    have h1 : C - A = (C - B) + (B - A) := by abel
    rw [h1, cross_add_right, cross_self, add_zero]
  have hD : cross (B - A) (D - A) = cross (A - D) (B - A) := by
    have h1 : A - D = -(D - A) := by abel
    rw [h1, cross_neg_left, cross_skew]
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    rw [hC, hD]
    exact ⟨h1, h4⟩
  · right
    rw [hC, hD]
    exact ⟨h1, h4⟩

public theorem imo_1985_p1 : statement := by
  intro A B C D O hcyc hOseg htan
  rcases hcyc with ⟨hconv, hAB, hAC, hAD, hBC, hBD, hCD, P, R, hRpos, hPA, hPB, hPC, hPD⟩
  obtain ⟨t, ht0, ht1, hOeq⟩ := hOseg
  obtain ⟨r, hr, hADtan, hDCtan, hCBtan⟩ := htan
  have hO_ne_A : O ≠ A := by
    intro hOA
    obtain ⟨E, hEon, hEdist, hEdot⟩ := hADtan
    rw [hOA] at hEdist hEdot
    obtain ⟨s, hs0, hs1, hEeq⟩ := hEon
    have hEA : E - A = s • (D - A) := by
      rw [hEeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hsd : s * dot (D - A) (D - A) = 0 := by
      have h := hEdot
      rw [hEA, dot_smul_left] at h
      exact h
    have hDAnorm : 0 < dot (D - A) (D - A) := by
      rw [dot_self]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hAD.symm)) 2
    have hs0' : s = 0 := (mul_eq_zero.mp hsd).resolve_right (ne_of_gt hDAnorm)
    rw [hs0'] at hEeq
    have hEAeq : E = A := by simpa using hEeq
    rw [hEAeq] at hEdist
    simp at hEdist
    linarith
  have hO_ne_B : O ≠ B := by
    intro hOB
    obtain ⟨G, hGon, hGdist, hGdot⟩ := hCBtan
    rw [hOB] at hGdist hGdot
    obtain ⟨s, hs0, hs1, hGeq⟩ := hGon
    have hGB : G - B = (1 - s) • (C - B) := by
      rw [hGeq]
      simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
      abel
    have hGCB : dot (G - B) (C - B) = 0 := by
      have h := hGdot
      have hBC' : B - C = -(C - B) := by abel
      rw [hBC', dot_neg_right] at h
      rwa [neg_eq_zero] at h
    have hsd : (1 - s) * dot (C - B) (C - B) = 0 := by
      rw [hGB, dot_smul_left] at hGCB
      exact hGCB
    have hCBnorm : 0 < dot (C - B) (C - B) := by
      rw [dot_self]
      exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm)) 2
    have hs1' : 1 - s = 0 := (mul_eq_zero.mp hsd).resolve_right (ne_of_gt hCBnorm)
    have hGeqB : G = B := by
      rw [hGeq]
      have hsone : s = 1 := by linarith
      rw [hsone]
      simp
    rw [hGeqB] at hGdist
    simp at hGdist
    linarith
  have htpos : 0 < t := by
    rcases lt_or_eq_of_le ht0 with h | h
    · exact h
    · exfalso
      have hOA : O = A := by
        rw [hOeq, ← h]
        simp
      exact hO_ne_A hOA
  have htlt : t < 1 := by
    rcases lt_or_eq_of_le ht1 with h | h
    · exact h
    · exfalso
      have hOB : O = B := by
        rw [hOeq, h]
        simp
      exact hO_ne_B hOB
  let L : ℝ := dist A B
  have hLpos : 0 < L := by dsimp [L]; exact dist_pos.mpr hAB
  have hBAnorm : ‖B - A‖ = L := by
    dsimp [L]
    rw [dist_comm A B, dist_eq_norm, norm_sub_rev]
  let e : Plane := (L⁻¹) • (B - A)
  have he_unit : dot e e = 1 := by
    dsimp [e]
    rw [dot_smul_left, dot_smul_right, dot_self, ← hBAnorm]
    have hnorm_ne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
    field_simp [hnorm_ne]
  have hBA : B - A = L • e := by
    dsimp [e]
    rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul]
  have hAOrel : A - O = -t • (B - A) := by
    rw [hOeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  have hBOrel : B - O = (1 - t) • (B - A) := by
    rw [hOeq]
    simp only [sub_eq_add_neg, smul_add, smul_neg, add_smul, neg_smul, one_smul]
    abel
  have hOArel : O - A = t • (B - A) := by
    have h : O - A = -(A - O) := by abel
    rw [h, hAOrel, neg_smul, neg_neg]
  let a : ℝ := dist O A
  let b : ℝ := dist O B
  have hAnorm : a = t * L := by
    dsimp [a]
    rw [dist_comm O A, dist_eq_norm, hAOrel, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos htpos, hBAnorm]
  have hBOnorm : b = (1 - t) * L := by
    dsimp [b]
    rw [dist_comm O B, dist_eq_norm, hBOrel, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < 1 - t), hBAnorm]
  have ha : 0 < a := by rw [hAnorm]; positivity
  have hb : 0 < b := by rw [hBOnorm]; positivity
  have hAO : A - O = -a • e := by
    rw [hAOrel, hBA, smul_smul]
    have hcoef : -t * L = -a := by rw [hAnorm]; ring
    rw [hcoef]
  have hBO : B - O = b • e := by
    rw [hBOrel, hBA, smul_smul]
    have hcoef : (1 - t) * L = b := by rw [hBOnorm]
    rw [hcoef]
  have hcc := convex_cross_same_side hconv
  let cD : ℝ := cross (B - A) (D - A)
  let cC : ℝ := cross (B - A) (C - A)
  have hcD_ne : cD ≠ 0 := by
    rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ne_of_gt h2
    · exact ne_of_lt h2
  let sgn : ℝ := if 0 < cD then 1 else -1
  let f : Plane := sgn • rot90 e
  have hsgn_cases : sgn = 1 ∨ sgn = -1 := by
    by_cases h : 0 < cD
    · left; dsimp [sgn]; rw [ite_eq_left h]
    · right; dsimp [sgn]; rw [ite_eq_right h]
  have hf_cases : f = rot90 e ∨ f = -rot90 e := by
    rcases hsgn_cases with h | h
    · left; dsimp [f]; rw [h, one_smul]
    · right; dsimp [f]; rw [h]; simp
  have hef : dot e f = 0 := by
    rcases hf_cases with h | h
    · rw [h, rot90_dot]; ring
    · rw [h, dot_neg_right, rot90_dot]; ring
  have hff : dot f f = 1 := by
    rcases hf_cases with h | h
    · rw [h, rot90_dot_self, he_unit]
    · rw [h]
      have hneg : dot (-rot90 e) (-rot90 e) = dot (rot90 e) (rot90 e) := by
        simp [dot]
      rw [hneg, rot90_dot_self, he_unit]
  let T : Plane → Plane := mapT O e f
  have hTO : T O = 0 := mapT_O O e f
  have hlin_e : lin e f e = pt 1 0 := by
    simp [lin, pt, he_unit, hef]
  have hTA : T A = pt (-a) 0 := by
    dsimp [T, mapT]
    rw [hAO, lin_smul, hlin_e]
    ext i
    fin_cases i <;> simp [pt]
  have hTB : T B = pt b 0 := by
    dsimp [T, mapT]
    rw [hBO, lin_smul, hlin_e]
    ext i
    fin_cases i <;> simp [pt]
  have hcrossDO : cross (B - A) (D - O) = cD := by
    dsimp [cD]
    have hDO : D - O = (D - A) - (O - A) := by abel
    rw [hDO, cross_sub_right, hOArel, cross_smul_right, cross_self, mul_zero, sub_zero]
  have hcrossCO : cross (B - A) (C - O) = cC := by
    dsimp [cC]
    have hCO : C - O = (C - A) - (O - A) := by abel
    rw [hCO, cross_sub_right, hOArel, cross_smul_right, cross_self, mul_zero, sub_zero]
  have hsgn_cD : 0 < sgn * cD := by
    by_cases h : 0 < cD
    · dsimp [sgn]; rw [ite_eq_left h]; simpa using h
    · have hlt : cD < 0 := lt_of_le_of_ne (le_of_not_gt h) hcD_ne
      dsimp [sgn]; rw [ite_eq_right h]; nlinarith
  have hsgn_cC : 0 < sgn * cC := by
    rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp [sgn]; rw [ite_eq_left h2]; simpa using h1
    · have hnot : ¬0 < cD := not_lt.mpr (le_of_lt h2)
      dsimp [sgn]; rw [ite_eq_right hnot]; nlinarith
  have hDdot : dot (D - O) f = sgn * (L⁻¹) * cD := by
    dsimp [f, e]
    rw [dot_smul_right, ← rot90_cross, cross_smul_left, hcrossDO]
    ring
  have hCdot : dot (C - O) f = sgn * (L⁻¹) * cC := by
    dsimp [f, e]
    rw [dot_smul_right, ← rot90_cross, cross_smul_left, hcrossCO]
    ring
  have hTD_y : 0 < (T D) 1 := by
    have hcoord : (T D) 1 = dot (D - O) f := by
      dsimp [T, mapT, lin]
      simp [pt]
    rw [hcoord, hDdot]
    have hL_inv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
    have hmul : 0 < L⁻¹ * (sgn * cD) := mul_pos hL_inv_pos hsgn_cD
    have heq : sgn * L⁻¹ * cD = L⁻¹ * (sgn * cD) := by ring
    rw [heq]
    exact hmul
  have hTC_y : 0 < (T C) 1 := by
    have hcoord : (T C) 1 = dot (C - O) f := by
      dsimp [T, mapT, lin]
      simp [pt]
    rw [hcoord, hCdot]
    have hL_inv_pos : 0 < L⁻¹ := inv_pos.mpr hLpos
    have hmul : 0 < L⁻¹ * (sgn * cC) := mul_pos hL_inv_pos hsgn_cC
    have heq : sgn * L⁻¹ * cC = L⁻¹ * (sgn * cC) := by ring
    rw [heq]
    exact hmul
  have hPA_T : dist (T P) (T A) = R := by
    dsimp [T]
    rw [mapT_dist O e f he_unit hf_cases P A]
    exact hPA
  have hPB_T : dist (T P) (T B) = R := by
    dsimp [T]
    rw [mapT_dist O e f he_unit hf_cases P B]
    exact hPB
  have hPC_T : dist (T P) (T C) = R := by
    dsimp [T]
    rw [mapT_dist O e f he_unit hf_cases P C]
    exact hPC
  have hPD_T : dist (T P) (T D) = R := by
    dsimp [T]
    rw [mapT_dist O e f he_unit hf_cases P D]
    exact hPD
  have hcycT : fourCyclic (T A) (T B) (T C) (T D) :=
    ⟨T P, R, hRpos, hPA_T, hPB_T, hPC_T, hPD_T⟩
  have htanT : ∃ r : ℝ, 0 < r ∧ tangentAt (T O) r (T A) (T D)
      ∧ tangentAt (T O) r (T D) (T C) ∧ tangentAt (T O) r (T C) (T B) := by
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · dsimp [T]
      exact mapT_tangent O e f A D he_unit hf_cases hADtan
    · dsimp [T]
      exact mapT_tangent O e f D C he_unit hf_cases hDCtan
    · dsimp [T]
      exact mapT_tangent O e f C B he_unit hf_cases hCBtan
  have hnorm := p1_normalized a b (T A) (T B) (T C) (T D) (T O)
    hTO hTA hTB ha hb hTD_y hTC_y hcycT htanT
  have hAD' : dist (T A) (T D) = dist A D := mapT_dist O e f he_unit hf_cases A D
  have hBC' : dist (T B) (T C) = dist B C := mapT_dist O e f he_unit hf_cases B C
  have hAB' : dist (T A) (T B) = dist A B := mapT_dist O e f he_unit hf_cases A B
  rw [hAD', hBC', hAB'] at hnorm
  exact hnorm

end Imo1985P1
