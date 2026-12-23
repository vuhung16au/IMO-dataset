/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2004/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2004P1` -> `Imo2004P1`; `public theorem main`
-> `public theorem imo_2004_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

namespace Imo2004P1

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The signed area (cross product) of two planar vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The three points are non-collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The triangle is non-degenerate and acute: all three vertex dot products
are positive. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
    0 < dot (A - C) (B - C)

/-- `P` lies on the closed segment `AB`. -/
@[expose] public noncomputable def onSegment (A B P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ P = (1 - t) • A + t • B

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- `P` lies on the circle with diameter `BC`. -/
@[expose] public noncomputable def onDiameterCircle (B C P : Plane) : Prop :=
  dist (midpoint B C) P = dist B C / 2

/-- `P` lies on the internal angle bisector of `∠BAC`. -/
@[expose] public noncomputable def onInternalAngleBisector
    (P A B C : Plane) : Prop :=
  A ≠ B ∧ A ≠ C ∧ ∃ t : ℝ, 0 < t ∧
    P = A + t • (((dist A B)⁻¹) • (B - A) + ((dist A C)⁻¹) • (C - A))

/-- The four points lie on a common circle with positive radius. -/
@[expose] public noncomputable def concyclic4
    (A B C D : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ), 0 < r ∧ dist O A = r ∧ dist O B = r ∧
    dist O C = r ∧ dist O D = r

/-- Complete statement of IMO 2004 Problem 1, in the coordinate model.

`ABC` is acute with `AB ≠ AC`. The circle with diameter `BC` meets the
segments `AB` and `AC` again at `M` and `N`; `O` is the midpoint of `BC`;
`R` is the intersection of the internal bisectors of `∠BAC` and `∠MON`.
The conclusion is that the circumcircles of `BMR` and `CNR` share a point
`X` on the closed segment `BC`. The condition `AB ≠ AC` is encoded as
`dist A B ≠ dist A C`; "acute-angled" is encoded by the three positive vertex
dot products. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C M N O R : Plane,
    acuteTriangle A B C →
    dist A B ≠ dist A C →
    onSegment A B M →
    M ≠ B →
    onDiameterCircle B C M →
    onSegment A C N →
    N ≠ C →
    onDiameterCircle B C N →
    O = midpoint B C →
    onInternalAngleBisector R A B C →
    onInternalAngleBisector R O M N →
    ∃ X : Plane,
      onSegment B C X ∧
        concyclic4 X B M R ∧
        concyclic4 X C N R


/-! ### Dot and cross product algebra -/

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
private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring
private lemma cross_self (u : Plane) : cross u u = 0 := by simp [cross]; ring
private lemma cross_neg_right (u v : Plane) : cross u (-v) = - cross u v := by simp [cross]; ring
private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by simp [cross]; ring
private lemma cross_comm (u v : Plane) : cross u v = - cross v u := by simp [cross]; ring
private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring
private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring
private lemma cross_smul_left (a : ℝ) (u v : Plane) : cross (a • u) v = a * cross u v := by
  simp [cross]; ring
private lemma cross_smul_right (a : ℝ) (u v : Plane) : cross u (a • v) = a * cross u v := by
  simp [cross]; ring

private lemma dist_sq_eq_dot (x y : Plane) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

private lemma lagrange (u v : Plane) :
    dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := by
  simp [dot, cross]; ring

private lemma eq_zero_of_dot_eq_zero_of_cross_ne_zero {f v w : Plane}
    (hcross : cross v w ≠ 0) (hv : dot f v = 0) (hw : dot f w = 0) : f = 0 := by
  simp only [dot, cross] at hv hw hcross
  have e1 : f 0 * v 0 = -(f 1 * v 1) := by linarith
  have e2 : f 0 * w 0 = -(f 1 * w 1) := by linarith
  have f1 : f 1 * v 1 = -(f 0 * v 0) := by linarith
  have f2 : f 1 * w 1 = -(f 0 * w 0) := by linarith
  have hfx : f 0 * (v 0 * w 1 - v 1 * w 0) = 0 := by
    calc f 0 * (v 0 * w 1 - v 1 * w 0)
        = (f 0 * v 0) * w 1 - (f 0 * w 0) * v 1 := by ring
      _ = (-(f 1 * v 1)) * w 1 - (-(f 1 * w 1)) * v 1 := by rw [e1, e2]
      _ = 0 := by ring
  have hfy : f 1 * (v 0 * w 1 - v 1 * w 0) = 0 := by
    calc f 1 * (v 0 * w 1 - v 1 * w 0)
        = (f 1 * v 0) * w 1 - (f 1 * v 1) * w 0 := by ring
      _ = (f 1 * v 0) * w 1 + (f 0 * v 0) * w 0 := by rw [f1]; ring
      _ = v 0 * (f 1 * w 1 + f 0 * w 0) := by ring
      _ = 0 := by rw [f2]; ring
  have hf0 : f 0 = 0 := (mul_eq_zero.mp hfx).resolve_right hcross
  have hf1 : f 1 = 0 := (mul_eq_zero.mp hfy).resolve_right hcross
  ext i
  fin_cases i
  · simpa using hf0
  · simpa using hf1

private noncomputable def offset (u v : Plane) : Plane :=
  let D := dot u u * dot v v - dot u v ^ 2
  ((dot v v * (dot u u - dot u v) / (2 * D)) • u +
   (dot u u * (dot v v - dot u v) / (2 * D)) • v)

private lemma dot_offset_left (u v : Plane) (hcross : cross u v ≠ 0) :
    dot (offset u v) u = dot u u / 2 := by
  have hlag : dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := lagrange u v
  have hD : dot u u * dot v v - dot u v ^ 2 ≠ 0 := by
    rw [hlag]; exact pow_ne_zero 2 hcross
  dsimp [offset]
  simp only [dot_add_left, dot_smul_left]
  rw [dot_comm v u]
  have hcomb : (dot v v * (dot u u - dot u v) / (2 * (dot u u * dot v v - dot u v ^ 2))) * dot u u +
      (dot u u * (dot v v - dot u v) / (2 * (dot u u * dot v v - dot u v ^ 2))) * dot u v =
      ((dot v v * (dot u u - dot u v)) * dot u u +
        (dot u u * (dot v v - dot u v)) * dot u v) /
        (2 * (dot u u * dot v v - dot u v ^ 2)) := by ring
  rw [hcomb]
  have hnum : (dot v v * (dot u u - dot u v)) * dot u u +
      (dot u u * (dot v v - dot u v)) * dot u v =
      dot u u * (dot u u * dot v v - dot u v ^ 2) := by ring
  rw [hnum]
  field_simp [hD]

private lemma dot_offset_right (u v : Plane) (hcross : cross u v ≠ 0) :
    dot (offset u v) v = dot v v / 2 := by
  have hlag : dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := lagrange u v
  have hD : dot u u * dot v v - dot u v ^ 2 ≠ 0 := by
    rw [hlag]; exact pow_ne_zero 2 hcross
  have hD' : dot v v * dot u u - dot u v ^ 2 ≠ 0 := by
    rw [mul_comm (dot v v) (dot u u)]
    exact hD
  dsimp [offset]
  simp only [dot_add_left, dot_smul_left]
  have hcomb : (dot v v * (dot u u - dot u v) / (2 * (dot u u * dot v v - dot u v ^ 2))) * dot u v +
      (dot u u * (dot v v - dot u v) / (2 * (dot u u * dot v v - dot u v ^ 2))) * dot v v =
      ((dot v v * (dot u u - dot u v)) * dot u v +
        (dot u u * (dot v v - dot u v)) * dot v v) /
        (2 * (dot u u * dot v v - dot u v ^ 2)) := by ring
  rw [hcomb]
  have hnum : (dot v v * (dot u u - dot u v)) * dot u v +
      (dot u u * (dot v v - dot u v)) * dot v v =
      dot v v * (dot u u * dot v v - dot u v ^ 2) := by ring
  rw [hnum]
  field_simp [hD']

private noncomputable def circumcenter (A B C : Plane) : Plane :=
  A + offset (B - A) (C - A)

private lemma circ_offset_eq (A B C : Plane) :
    circumcenter A B C - A = offset (B - A) (C - A) := by
  simp [circumcenter]

private lemma circ_offset_B (A B C : Plane) :
    circumcenter A B C - B = offset (B - A) (C - A) - (B - A) := by
  simp [circumcenter]; abel

private lemma circ_offset_C (A B C : Plane) :
    circumcenter A B C - C = offset (B - A) (C - A) - (C - A) := by
  simp [circumcenter]; abel

private lemma circ_sq_AB (A B C : Plane) (hcross : cross (B - A) (C - A) ≠ 0) :
    dot (circumcenter A B C - A) (circumcenter A B C - A) =
    dot (circumcenter A B C - B) (circumcenter A B C - B) := by
  have h1 := dot_offset_left (B - A) (C - A) hcross
  rw [circ_offset_eq A B C, circ_offset_B A B C]
  have hww : dot (offset (B - A) (C - A) - (B - A))
      (offset (B - A) (C - A) - (B - A)) =
      dot (offset (B - A) (C - A)) (offset (B - A) (C - A)) -
        2 * dot (offset (B - A) (C - A)) (B - A) + dot (B - A) (B - A) := by
    simp only [dot_sub_left, dot_sub_right, dot_comm (B - A)]
    ring
  rw [hww, h1]
  ring

private lemma circ_sq_AC (A B C : Plane) (hcross : cross (B - A) (C - A) ≠ 0) :
    dot (circumcenter A B C - A) (circumcenter A B C - A) =
    dot (circumcenter A B C - C) (circumcenter A B C - C) := by
  have h2 := dot_offset_right (B - A) (C - A) hcross
  rw [circ_offset_eq A B C, circ_offset_C A B C]
  have hww : dot (offset (B - A) (C - A) - (C - A))
      (offset (B - A) (C - A) - (C - A)) =
      dot (offset (B - A) (C - A)) (offset (B - A) (C - A)) -
        2 * dot (offset (B - A) (C - A)) (C - A) + dot (C - A) (C - A) := by
    simp only [dot_sub_left, dot_sub_right, dot_comm (C - A)]
    ring
  rw [hww, h2]
  ring

/-- Thales: `M` on the circle with diameter `BC` means `(M-B) · (M-C) = 0`. -/
private lemma dot_eq_zero_of_onDiameterCircle {B C M : Plane}
    (h : onDiameterCircle B C M) : dot (M - B) (M - C) = 0 := by
  unfold onDiameterCircle at h
  have h2 : dist (midpoint B C) M ^ 2 = (dist B C / 2) ^ 2 := by rw [h]
  rw [dist_sq_eq_dot, div_pow, dist_sq_eq_dot] at h2
  have hmid : midpoint B C - M = (1 / 2 : ℝ) • ((B - M) + (C - M)) := by
    simp only [midpoint]
    module
  have hBC : B - C = (B - M) - (C - M) := by abel
  rw [hmid, hBC] at h2
  have hgoal : dot (M - B) (M - C) = dot (B - M) (C - M) := by
    rw [show M - B = -(B - M) by abel, show M - C = -(C - M) by abel,
      dot_neg_left, dot_neg_right, neg_neg]
  rw [hgoal]
  simp only [dot_sub_left, dot_sub_right]
  simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
    dot_smul_left, dot_smul_right] at h2
  rw [dot_comm M B, dot_comm C M, dot_comm C B] at h2
  ring_nf at h2
  linarith

/-- If `X` and `R` lie on a line through `A`, `X` is on the circle `(O0, r)`, and the
power of `A` equals `AX * AR`, then `R` is on that circle. -/
private lemma on_circle_of_power {A O0 X R : Plane} {r ξ ρ : ℝ} {w : Plane}
    (hX : X = A + ξ • w) (hR : R = A + ρ • w)
    (hξ : ξ ≠ 0) (hr : 0 ≤ r)
    (hpow : dist O0 A ^ 2 - r ^ 2 = ξ * ρ * dot w w)
    (hXcirc : dist O0 X = r) :
    dist O0 R = r := by
  have hXa : X - O0 = (A - O0) + ξ • w := by rw [hX]; abel
  have hRa : R - O0 = (A - O0) + ρ • w := by rw [hR]; abel
  have hAneg : dot (O0 - A) (O0 - A) = dot (A - O0) (A - O0) := by
    rw [show O0 - A = -(A - O0) by abel, dot_neg_left, dot_neg_right, neg_neg]
  have hXneg : dot (O0 - X) (O0 - X) = dot (X - O0) (X - O0) := by
    rw [show O0 - X = -(X - O0) by abel, dot_neg_left, dot_neg_right, neg_neg]
  have hRneg : dot (O0 - R) (O0 - R) = dot (R - O0) (R - O0) := by
    rw [show O0 - R = -(R - O0) by abel, dot_neg_left, dot_neg_right, neg_neg]
  have hXsq : dist O0 X ^ 2 = dist O0 A ^ 2 + 2 * ξ * dot (A - O0) w
      + ξ ^ 2 * dot w w := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, hAneg, hXneg, hXa]
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
      dot_smul_left, dot_smul_right]
    rw [dot_comm w A, dot_comm w O0]
    ring
  have hRsq : dist O0 R ^ 2 = dist O0 A ^ 2 + 2 * ρ * dot (A - O0) w
      + ρ ^ 2 * dot w w := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, hAneg, hRneg, hRa]
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
      dot_smul_left, dot_smul_right]
    rw [dot_comm w A, dot_comm w O0]
    ring
  have hXsq' : dist O0 X ^ 2 = r ^ 2 := by rw [hXcirc]
  have hdot : 2 * ξ * dot (A - O0) w
      = -(dist O0 A ^ 2 - r ^ 2) - ξ ^ 2 * dot w w := by
    linarith
  have hdotρ : 2 * ρ * dot (A - O0) w
      = (ρ / ξ) * (2 * ξ * dot (A - O0) w) := by
    field_simp
  have h2 : dist O0 R ^ 2 - r ^ 2 = 0 := by
    rw [hRsq, hdotρ, hdot]
    rw [show dist O0 A ^ 2 - r ^ 2 = ξ * ρ * dot w w from hpow]
    field_simp [hξ]
    nlinarith [hpow]
  have hsq : dist O0 R ^ 2 = r ^ 2 := by linarith
  nlinarith [dist_nonneg (x := O0) (y := R), hr]

/-- If `R` lies on the perpendicular bisector of `MN` (through `O`) and `OM = ON`,
then `RM = RN`. -/
private lemma dist_eq_of_bisector {O M N R : Plane} {lam : ℝ}
    (hOM : dist O M = dist O N)
    (hR : R = O + lam • ((M - O) + (N - O))) :
    dist R M = dist R N := by
  have hsq : dist O M ^ 2 = dist O N ^ 2 := by rw [hOM]
  rw [dist_sq_eq_dot, dist_sq_eq_dot] at hsq
  have hsq2 : dot (M - O) (M - O) = dot (N - O) (N - O) := by
    have h1 : dot (M - O) (M - O) = dot (O - M) (O - M) := by
      rw [show M - O = -(O - M) by abel, dot_neg_left, dot_neg_right, neg_neg]
    have h2 : dot (N - O) (N - O) = dot (O - N) (O - N) := by
      rw [show N - O = -(O - N) by abel, dot_neg_left, dot_neg_right, neg_neg]
    rw [h1, h2, hsq]
  have hRM : R - M = (lam - 1) • (M - O) + lam • (N - O) := by
    rw [hR]; module
  have hRN : R - N = lam • (M - O) + (lam - 1) • (N - O) := by
    rw [hR]; module
  have hsq' : dist R M ^ 2 = dist R N ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot, hRM, hRN]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
    rw [dot_comm (N - O) (M - O), hsq2]
    ring
  nlinarith [hsq', dist_nonneg (x := R) (y := M), dist_nonneg (x := R) (y := N)]

/-- Converse of the power-of-a-point theorem on two secants through `A`:
if `B, M` lie on the ray `A + ℝ≥0 • u`, `X, R` lie on the ray `A + ℝ≥0 • w`, and
`AB * AM = AX * AR`, then `X, B, M, R` are concyclic. -/
private lemma concyclic4_of_secants {A B M X R u w : Plane} {μ β ξ ρ : ℝ}
    (hB : B = A + β • u) (hM : M = A + μ • u)
    (hX : X = A + ξ • w) (hR : R = A + ρ • w)
    (hξ : 0 < ξ)
    (hu : u ≠ 0) (hind : cross u w ≠ 0) (hβμ : β ≠ μ)
    (hpow : μ * β * dot u u = ξ * ρ * dot w w) :
    concyclic4 X B M R := by
  have hBM : B ≠ M := by
    intro h
    have h1 : β • u = μ • u := by
      have := congrArg (fun p => p - A) h
      simpa [hB, hM] using this
    have h2 : (β - μ) • u = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact hβμ (sub_eq_zero.mp h3)
    · exact hu h3
  have hMsub : M - B = (μ - β) • u := by rw [hM, hB]; module
  have hXsub : X - B = ξ • w - β • u := by rw [hX, hB]; module
  have hμν : μ - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβμ)
  have hcrossBMX : cross (M - B) (X - B) ≠ 0 := by
    rw [hMsub, hXsub, cross_sub_right, cross_smul_left, cross_smul_right,
      cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero, sub_zero]
    exact mul_ne_zero hμν (mul_ne_zero (ne_of_gt hξ) hind)
  let O0 : Plane := circumcenter B M X
  have hOBsq : dist O0 B ^ 2 = dist O0 M ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    exact circ_sq_AB B M X hcrossBMX
  have hOXsq : dist O0 B ^ 2 = dist O0 X ^ 2 := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    exact circ_sq_AC B M X hcrossBMX
  have hOB : dist O0 B = dist O0 M := by
    nlinarith [hOBsq, dist_nonneg (x := O0) (y := B), dist_nonneg (x := O0) (y := M)]
  have hOX : dist O0 B = dist O0 X := by
    nlinarith [hOXsq, dist_nonneg (x := O0) (y := B), dist_nonneg (x := O0) (y := X)]
  have hrpos : 0 < dist O0 B := by
    rcases lt_or_eq_of_le (dist_nonneg (x := O0) (y := B)) with h | h
    · exact h
    · exfalso
      have hO0B : O0 = B := dist_eq_zero.mp h.symm
      have h0M : dist O0 M = 0 := by rw [← hOB]; exact h.symm
      have hO0M : O0 = M := dist_eq_zero.mp h0M
      exact hBM (hO0B.symm.trans hO0M)
  have hBs : B - A = β • u := by rw [hB]; module
  have hMs : M - A = μ • u := by rw [hM]; module
  have hA_B : dist O0 A ^ 2 - dist O0 B ^ 2
      = β * (2 * dot (O0 - A) u) - β ^ 2 * dot u u := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    have hsub : O0 - B = (O0 - A) - (B - A) := by abel
    rw [hsub, hBs]
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hA_M : dist O0 A ^ 2 - dist O0 M ^ 2
      = μ * (2 * dot (O0 - A) u) - μ ^ 2 * dot u u := by
    rw [dist_sq_eq_dot, dist_sq_eq_dot]
    have hsub : O0 - M = (O0 - A) - (M - A) := by abel
    rw [hsub, hMs]
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hA_M' : dist O0 A ^ 2 - dist O0 B ^ 2
      = μ * (2 * dot (O0 - A) u) - μ ^ 2 * dot u u := by
    rw [hOB]
    exact hA_M
  have heq : 2 * dot (O0 - A) u = (β + μ) * dot u u := by
    have hdiff : (β - μ) * (2 * dot (O0 - A) u - (β + μ) * dot u u) = 0 := by
      nlinarith [hA_B, hA_M']
    have hzero := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hβμ)
    linarith
  have hpowA : dist O0 A ^ 2 - dist O0 B ^ 2 = μ * β * dot u u := by
    rw [hA_B, heq]
    ring
  have hRcirc : dist O0 R = dist O0 B := by
    have hpow' : dist O0 A ^ 2 - dist O0 B ^ 2 = ξ * ρ * dot w w := by
      rw [hpowA, hpow]
    exact on_circle_of_power (r := dist O0 B) hX hR (ne_of_gt hξ) (le_of_lt hrpos) hpow' hOX.symm
  exact ⟨O0, dist O0 B, hrpos, hOX.symm, rfl, hOB.symm, hRcirc⟩

/-- The foot of the altitude from `C` to `AB` (the second intersection of `AB`
with the circle of diameter `BC`) is `A + (b κ) u` where `κ = u · v`. -/
private lemma foot_formula {A B C M u v : Plane} {c b κ : ℝ}
    (hc : 0 < c)
    (hu : dot u u = 1) (hκ : κ = dot u v)
    (hB : B = A + c • u) (hC : C = A + b • v)
    (hseg : onSegment A B M) (hne : M ≠ B)
    (hcirc : onDiameterCircle B C M) :
    M = A + (b * κ) • u := by
  rcases hseg with ⟨s, _hs0, _hs1, hM⟩
  have hM' : M = A + s • (B - A) := by rw [hM]; module
  have hBA : B - A = c • u := by rw [hB]; abel
  have hM'' : M = A + (s * c) • u := by rw [hM', hBA, smul_smul, mul_comm]
  have hsne : s ≠ 1 := by
    intro hs
    apply hne
    rw [hM'', hs, one_mul, hB]
  have hdot0 := dot_eq_zero_of_onDiameterCircle hcirc
  have hMB : M - B = ((s - 1) * c) • u := by rw [hM'', hB]; module
  have hMC : M - C = (s * c) • u - b • v := by rw [hM'', hC]; module
  rw [hMB, hMC] at hdot0
  simp only [dot_sub_right, dot_smul_left, dot_smul_right] at hdot0
  rw [hu] at hdot0
  rw [← hκ] at hdot0
  have hfac : ((s - 1) * c) * (s * c - b * κ) = 0 := by
    rw [← hdot0]
    ring
  have hsc : s * c = b * κ := by
    have hne' : (s - 1) * c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hsne) (ne_of_gt hc)
    have := (mul_eq_zero.mp hfac).resolve_left hne'
    linarith
  rw [hM'', hsc]

/-- Difference of squared distances from `R` to `M` and `N` in terms of the
angle-bisector parameter `t`. -/
private lemma RM_sq_minus_RN_sq {A M N R u v : Plane} {t b c κ : ℝ}
    (hM : M = A + (b * κ) • u) (hN : N = A + (c * κ) • v)
    (hR : R = A + t • (u + v))
    (hu : dot u u = 1) (hv : dot v v = 1) (huv : dot u v = κ) :
    dist R M ^ 2 - dist R N ^ 2 =
      (c - b) * κ * (2 * t * (1 + κ) - (b + c) * κ) := by
  rw [dist_sq_eq_dot, dist_sq_eq_dot]
  have hRM : R - M = (t - b * κ) • u + t • v := by
    rw [hR, hM]; module
  have hRN : R - N = t • u + (t - c * κ) • v := by
    rw [hR, hN]; module
  rw [hRM, hRN]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [dot_comm v u, hu, hv, huv]
  ring


public theorem imo_2004_p1 : statement := by
  intro A B C M N O R hAcute hABne hMseg hMneB hMcirc hNseg hNneC hNcirc hO hRA hRO
  rcases hAcute with ⟨hnc, hApos, _, _⟩
  have hABne_pt : A ≠ B := by
    intro h; apply hnc; rw [h]; simp [cross]
  have hACne_pt : A ≠ C := by
    intro h; apply hnc; rw [h]; simp [cross]
  have hBCne_pt : B ≠ C := by
    intro h; apply hnc; rw [h, cross_self]
  have hcpos : 0 < dist A B := dist_pos.mpr hABne_pt
  have hbpos : 0 < dist A C := dist_pos.mpr hACne_pt
  set c : ℝ := dist A B with hcdef
  set b : ℝ := dist A C with hbdef
  set u : Plane := c⁻¹ • (B - A) with hudef
  set v : Plane := b⁻¹ • (C - A) with hvdef
  set κ : ℝ := dot u v with hκdef
  have hc : 0 < c := by rw [hcdef]; exact hcpos
  have hb : 0 < b := by rw [hbdef]; exact hbpos
  have hcb : c ≠ b := by
    rw [hcdef, hbdef]; exact hABne
  have hu : dot u u = 1 := by
    rw [hudef]
    simp only [dot_smul_left, dot_smul_right]
    have hdd : dist A B ^ 2 = dot (B - A) (B - A) := by
      rw [dist_sq_eq_dot, show A - B = -(B - A) by abel, dot_neg_left, dot_neg_right, neg_neg]
    rw [← hdd, ← hcdef]
    field_simp [ne_of_gt hc]
  have hv : dot v v = 1 := by
    rw [hvdef]
    simp only [dot_smul_left, dot_smul_right]
    have hdd : dist A C ^ 2 = dot (C - A) (C - A) := by
      rw [dist_sq_eq_dot, show A - C = -(C - A) by abel, dot_neg_left, dot_neg_right, neg_neg]
    rw [← hdd, ← hbdef]
    field_simp [ne_of_gt hb]
  have hBeq : B = A + c • u := by
    rw [hudef, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
    abel
  have hCeq : C = A + b • v := by
    rw [hvdef, smul_smul, mul_inv_cancel₀ (ne_of_gt hb), one_smul]
    abel
  have hBA : B - A = c • u := by rw [hBeq]; abel
  have hCA : C - A = b • v := by rw [hCeq]; abel
  have hdotBA : dot (B - A) (C - A) = c * b * κ := by
    rw [hBA, hCA, hκdef]
    simp only [dot_smul_left, dot_smul_right]
    ring
  have hκpos : 0 < κ := by
    have h1 : 0 < c * b * κ := by rw [← hdotBA]; exact hApos
    have h2 : 0 < c * b := mul_pos hc hb
    nlinarith
  have hcross_uv : cross u v ≠ 0 := by
    intro h
    apply hnc
    have hcr : cross (B - A) (C - A) = c * b * cross u v := by
      rw [hBA, hCA, cross_smul_left, cross_smul_right]; ring
    rw [hcr, h, mul_zero]
  have hκ2 : κ ^ 2 < 1 := by
    have hl := lagrange u v
    rw [hu, hv, ← hκdef] at hl
    have hcsq : 0 < cross u v ^ 2 := by
      rw [pow_two]; exact mul_self_pos.mpr hcross_uv
    nlinarith
  have hκlt1 : κ < 1 := by nlinarith [hκpos, hκ2]
  have h1k : 0 < 1 + κ := by linarith
  have hMform : M = A + (b * κ) • u :=
    foot_formula (A := A) (B := B) (C := C) (M := M) (u := u) (v := v)
      (c := c) (b := b) (κ := κ) hc hu hκdef hBeq hCeq hMseg hMneB hMcirc
  have hNcirc' : onDiameterCircle C B N := by
    simpa [onDiameterCircle, midpoint, dist_comm, add_comm] using hNcirc
  have hNform : N = A + (c * κ) • v := by
    have hκ' : κ = dot v u := by rw [hκdef, dot_comm]
    exact foot_formula (A := A) (B := C) (C := B) (M := N) (u := v) (v := u)
      (c := b) (b := c) (κ := κ) hb hv hκ' hCeq hBeq hNseg hNneC hNcirc'
  -- R on the angle bisector at A
  rcases hRA with ⟨_, _, τ, hτpos, hRτ⟩
  have hRτ' : R = A + τ • (u + v) := by
    rw [hRτ, ← hcdef, ← hbdef, ← hudef, ← hvdef]
  -- R on the angle bisector at O
  rcases hRO with ⟨_, _, σ, hσpos, hRσ⟩
  have hOMd : dist O M = dist B C / 2 := by rw [hO]; exact hMcirc
  have hONd : dist O N = dist B C / 2 := by rw [hO]; exact hNcirc
  have hOMN : dist O M = dist O N := by rw [hOMd, hONd]
  have hRσ' : R = O + (σ * (dist O M)⁻¹) • ((M - O) + (N - O)) := by
    rw [hRσ, ← hOMN]
    congr 1
    rw [← smul_add, smul_smul]
  have hRMd : dist R M = dist R N := dist_eq_of_bisector hOMN hRσ'
  have ht : τ = (b + c) * κ / (2 * (1 + κ)) := by
    have hsq : dist R M ^ 2 - dist R N ^ 2 = 0 := by rw [hRMd]; ring
    have hform := RM_sq_minus_RN_sq (A := A) (M := M) (N := N) (R := R) (u := u) (v := v)
      (t := τ) (b := b) (c := c) (κ := κ) hMform hNform hRτ' hu hv hκdef
    rw [hform] at hsq
    have hprod : (c - b) * κ ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hcb) (ne_of_gt hκpos)
    have hzero := (mul_eq_zero.mp hsq).resolve_left hprod
    have hden : 2 * (1 + κ) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linarith
  -- X: the foot of the internal angle bisector at A on BC
  let X0 : Plane := (b / (b + c)) • B + (c / (b + c)) • C
  have hXseg : onSegment B C X0 := by
    refine ⟨c / (b + c), ?_, ?_, ?_⟩
    · positivity
    · rw [div_le_one (by positivity)]
      linarith
    · have h1 : 1 - c / (b + c) = b / (b + c) := by
        field_simp
        ring
      rw [h1]
  have hXaff : X0 = A + (b * c / (b + c)) • (u + v) := by
    change (b / (b + c)) • B + (c / (b + c)) • C
      = A + (b * c / (b + c)) • (u + v)
    rw [hBeq, hCeq]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hsum_dot : dot (u + v) (u + v) = 2 * (1 + κ) := by
    simp only [dot_add_left, dot_add_right, hu, hv, ← hκdef]
    rw [dot_comm v u]
    ring
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp [dot] at hu
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h] at hv
    simp [dot] at hv
  have hind_u : cross u (u + v) ≠ 0 := by
    rw [cross_add_right, cross_self, zero_add]
    exact hcross_uv
  have hind_v : cross v (u + v) ≠ 0 := by
    rw [cross_add_right, cross_self, add_zero, cross_comm]
    exact neg_ne_zero.mpr hcross_uv
  have hξpos : 0 < b * c / (b + c) := by positivity
  have hcbκ : c ≠ b * κ := by
    intro h
    apply hMneB
    rw [hMform, ← h, ← hBeq]
  have hbcκ : b ≠ c * κ := by
    intro h
    apply hNneC
    rw [hNform, ← h, ← hCeq]
  have hpow1 : (b * κ) * c * dot u u
      = (b * c / (b + c)) * τ * dot (u + v) (u + v) := by
    rw [hu, hsum_dot, ht]
    field_simp
  have hpow2 : (c * κ) * b * dot v v
      = (b * c / (b + c)) * τ * dot (u + v) (u + v) := by
    rw [hv, hsum_dot, ht]
    field_simp
  have hc1 : concyclic4 X0 B M R :=
    concyclic4_of_secants (A := A) (B := B) (M := M) (X := X0) (R := R)
      (u := u) (w := u + v) (μ := b * κ) (β := c) (ξ := b * c / (b + c)) (ρ := τ)
      hBeq hMform hXaff hRτ' hξpos hu_ne hind_u hcbκ hpow1
  have hc2 : concyclic4 X0 C N R :=
    concyclic4_of_secants (A := A) (B := C) (M := N) (X := X0) (R := R)
      (u := v) (w := u + v) (μ := c * κ) (β := b) (ξ := b * c / (b + c)) (ρ := τ)
      hCeq hNform hXaff hRτ' hξpos hv_ne hind_v hbcκ hpow2
  exact ⟨X0, hXseg, hc1, hc2⟩

end Imo2004P1
