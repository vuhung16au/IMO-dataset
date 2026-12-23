/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2008/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2008P1` -> `Imo2008P1`; `public theorem main`
-> `public theorem imo_2008_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

namespace Imo2008P1

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar dot product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Three points are collinear when the cross product of two side vectors
vanishes. -/
@[expose] public def collinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) = 0

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- A non-degenerate triangle is acute when the dot product of the two side
vectors at each vertex is positive. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0 ∧
    0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
    0 < dot (A - C) (B - C)

/-- `H` is the orthocentre of the non-degenerate triangle `ABC`: it lies on
each of the three altitudes, i.e. the lines through a vertex perpendicular to
the opposite side. -/
@[expose] public def isOrthocenter (A B C H : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0 ∧
    dot (H - A) (B - C) = 0 ∧
    dot (H - B) (C - A) = 0 ∧
    dot (H - C) (A - B) = 0

/-- Six points are concyclic when some circle of positive radius passes
through all six. -/
@[expose] public noncomputable def concyclic6
    (A₁ A₂ B₁ B₂ C₁ C₂ : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧
      dist O A₁ = r ∧ dist O A₂ = r ∧
      dist O B₁ = r ∧ dist O B₂ = r ∧
      dist O C₁ = r ∧ dist O C₂ = r

/-- Complete statement of IMO 2008 Problem 1.

`ABC` is an acute triangle and `H` its orthocentre. The point `A₁` (resp.
`A₂`) is a point of the line `BC` at distance from the midpoint of `BC` equal
to the distance from the midpoint to `H`; together with `A₁ ≠ A₂` this says
that `A₁,A₂` are the two intersections of the line `BC` with the circle
centred at the midpoint of `BC` through `H`. The same condition is imposed on
`B₁,B₂` on `CA` and on `C₁,C₂` on `AB`. The conclusion is that all six points
lie on one circle. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C H : Plane,
    acuteTriangle A B C →
    isOrthocenter A B C H →
    ∀ A₁ A₂ B₁ B₂ C₁ C₂ : Plane,
      A₁ ≠ A₂ →
      collinear B C A₁ →
      collinear B C A₂ →
      dist A₁ (midpoint B C) = dist H (midpoint B C) →
      dist A₂ (midpoint B C) = dist H (midpoint B C) →
      B₁ ≠ B₂ →
      collinear C A B₁ →
      collinear C A B₂ →
      dist B₁ (midpoint C A) = dist H (midpoint C A) →
      dist B₂ (midpoint C A) = dist H (midpoint C A) →
      C₁ ≠ C₂ →
      collinear A B C₁ →
      collinear A B C₂ →
      dist C₁ (midpoint A B) = dist H (midpoint A B) →
      dist C₂ (midpoint A B) = dist H (midpoint A B) →
      concyclic6 A₁ A₂ B₁ B₂ C₁ C₂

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

private lemma dist_sq_eq_dot (x y : Plane) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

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

private lemma dot_eq_zero_of_cross_eq_zero {w u z : Plane} (hw : w ≠ 0)
    (hcross : cross w u = 0) (hdot : dot z w = 0) : dot z u = 0 := by
  have hw0_or : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h
    apply hw
    have h0 : w 0 = 0 := by
      by_contra h0; exact h (Or.inl h0)
    have h1 : w 1 = 0 := by
      by_contra h1; exact h (Or.inr h1)
    ext i; fin_cases i <;> simp [h0, h1]
  simp only [dot, cross] at hcross hdot ⊢
  rcases hw0_or with hw0 | hw1
  · have hu1 : u 1 = w 1 * u 0 / w 0 := by
      field_simp [hw0]; nlinarith
    have hz0 : z 0 = -(z 1 * w 1) / w 0 := by
      field_simp [hw0]; nlinarith
    rw [hu1, hz0]
    field_simp [hw0]
    ring
  · have hu0 : u 0 = w 0 * u 1 / w 1 := by
      field_simp [hw1]; nlinarith
    have hz1 : z 1 = -(z 0 * w 0) / w 1 := by
      field_simp [hw1]; nlinarith
    rw [hu0, hz1]
    field_simp [hw1]
    ring

private lemma side_key {A B C H O X : Plane}
    (hnc : cross (B - A) (C - A) ≠ 0)
    (hOAB : dot (O - A) (O - A) = dot (O - B) (O - B))
    (hOAC : dot (O - A) (O - A) = dot (O - C) (O - C))
    (hH : isOrthocenter A B C H)
    (hX : collinear B C X)
    (hd : dist X (midpoint B C) = dist H (midpoint B C)) :
    dot (O - X) (O - X) = (dot (O - H) (O - H) + dot (O - A) (O - A)) / 2 := by
  let a : Plane := O - A
  let b : Plane := O - B
  let c : Plane := O - C
  let h : Plane := O - H
  let x : Plane := O - X
  let m : Plane := O - midpoint B C
  change dot x x = (dot h h + dot a a) / 2
  have hb_eq : dot a a = dot b b := by simpa [a, b] using hOAB
  have hc_eq : dot a a = dot c c := by simpa [a, c] using hOAC
  have hbc_eq : dot b b = dot c c := by linarith
  obtain ⟨_, hHA, hHB, _⟩ := hH
  have hHA' : dot (a - h) (c - b) = 0 := by
    have e1 : a - h = H - A := by dsimp [a, h]; abel
    have e2 : c - b = B - C := by dsimp [b, c]; abel
    rw [e1, e2]; exact hHA
  have hHB' : dot (b - h) (a - c) = 0 := by
    have e1 : b - h = H - B := by dsimp [b, h]; abel
    have e2 : a - c = C - A := by dsimp [a, c]; abel
    rw [e1, e2]; exact hHB
  let f : Plane := h - a - b - c
  have hfcb : dot f (c - b) = 0 := by
    have hf_eq : f = -(a - h) - (b + c) := by dsimp [f]; abel
    rw [hf_eq, dot_sub_left, dot_neg_left, hHA']
    have hbc0 : dot (b + c) (c - b) = 0 := by
      simp only [dot_add_left, dot_sub_right]
      rw [dot_comm c b]
      nlinarith
    rw [hbc0, sub_zero, neg_zero]
  have hfac : dot f (a - c) = 0 := by
    have hf_eq : f = -(b - h) - (a + c) := by dsimp [f]; abel
    rw [hf_eq, dot_sub_left, dot_neg_left, hHB']
    have hac0 : dot (a + c) (a - c) = 0 := by
      simp only [dot_add_left, dot_sub_right]
      rw [dot_comm c a]
      nlinarith
    rw [hac0, sub_zero, neg_zero]
  have hnc' : cross (a - b) (a - c) ≠ 0 := by
    have e1 : a - b = B - A := by dsimp [a, b]; abel
    have e2 : a - c = C - A := by dsimp [a, c]; abel
    rw [e1, e2]; exact hnc
  have hcross_cb : cross (c - b) (a - c) ≠ 0 := by
    have e : c - b = (a - b) - (a - c) := by abel
    rw [e, cross_sub_left, cross_self, sub_zero]
    exact hnc'
  have hf_zero : f = 0 := eq_zero_of_dot_eq_zero_of_cross_ne_zero hcross_cb hfcb hfac
  have h_eq : h = a + b + c := by
    have h1 : h - a - b - c = 0 := by simpa [f] using hf_zero
    calc h = a + b + c + (h - a - b - c) := by abel
      _ = a + b + c := by rw [h1, add_zero]
  have hm_eq : m = ((1 : ℝ) / 2) • (b + c) := by
    dsimp [m, b, c, midpoint]
    module
  have hbc2 : b + c = (2 : ℝ) • m := by
    rw [hm_eq]; module
  have h_eq_m : h = a + (2 : ℝ) • m := by
    rw [h_eq, ← hbc2]; abel
  have hmbc : dot m (b - c) = 0 := by
    rw [hm_eq]
    simp only [dot_smul_left, dot_add_left, dot_sub_right]
    rw [dot_comm c b]
    nlinarith
  have e1 : b - c = C - B := by dsimp [b, c]; abel
  have e2 : b - x = X - B := by dsimp [b, x]; abel
  have hcrossX : cross (b - c) (b - x) = 0 := by
    rw [e1, e2]; exact hX
  have hwne : b - c ≠ 0 := by
    intro hzero
    apply hcross_cb
    rw [show c - b = -(b - c) by abel, hzero]
    simp [cross]
  have hm_bx : dot m (b - x) = 0 :=
    dot_eq_zero_of_cross_eq_zero hwne hcrossX hmbc
  have hm_xb : dot m (x - b) = 0 := by
    rw [show x - b = -(b - x) by abel, dot_neg_right, hm_bx, neg_zero]
  have hbm : b - m = ((1 : ℝ) / 2) • (b - c) := by
    rw [hm_eq]; module
  have hm_bm : dot m (b - m) = 0 := by
    rw [hbm, dot_smul_right, hmbc, mul_zero]
  have hm_xm : dot m (x - m) = 0 := by
    have hsplit : x - m = (x - b) + (b - m) := by abel
    rw [hsplit, dot_add_right, hm_xb, hm_bm, add_zero]
  have hx_sq : dot x x = dot m m + dot (x - m) (x - m) := by
    have hsplit : x = m + (x - m) := by abel
    calc dot x x = dot (m + (x - m)) (m + (x - m)) := by
          conv_lhs => rw [hsplit]
      _ = dot m m + dot (x - m) (x - m) := by
        simp only [dot_add_left, dot_add_right]
        rw [dot_comm (x - m) m, hm_xm]
        ring
  have hd_eq : dot (x - m) (x - m) = dot (h - m) (h - m) := by
    have h2 : dist X (midpoint B C) ^ 2 = dist H (midpoint B C) ^ 2 := by rw [hd]
    have eX : X - midpoint B C = m - x := by dsimp [x, m]; abel
    have eH : H - midpoint B C = m - h := by dsimp [h, m]; abel
    rw [dist_sq_eq_dot, dist_sq_eq_dot, eX, eH] at h2
    have eX' : m - x = -(x - m) := by abel
    have eH' : m - h = -(h - m) := by abel
    rw [eX', eH'] at h2
    simp only [dot_neg_left, dot_neg_right, neg_neg] at h2
    exact h2
  have hm2 : dot (h - m) (h - m) + dot m m = (dot h h + dot a a) / 2 := by
    have hhm : h - m = a + m := by
      rw [h_eq_m]; module
    have hexp : dot (a + m) (a + m) = dot a a + 2 * dot a m + dot m m := by
      simp only [dot_add_left, dot_add_right]
      rw [dot_comm m a]
      ring
    have hexp2 : dot (a + (2 : ℝ) • m) (a + (2 : ℝ) • m) =
        dot a a + 4 * dot a m + 4 * dot m m := by
      simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
      rw [dot_comm m a]
      ring
    rw [hhm, hexp]
    rw [h_eq_m, hexp2]
    ring
  calc dot x x = dot m m + dot (x - m) (x - m) := hx_sq
    _ = dot m m + dot (h - m) (h - m) := by rw [hd_eq]
    _ = (dot h h + dot a a) / 2 := by rw [add_comm]; exact hm2

private lemma lagrange (u v : Plane) :
    dot u u * dot v v - dot u v ^ 2 = cross u v ^ 2 := by
  simp [dot, cross]; ring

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
  rw [circ_offset_eq A B C]
  have hC : circumcenter A B C - C = offset (B - A) (C - A) - (C - A) := by
    simp [circumcenter]; abel
  rw [hC]
  have hww : dot (offset (B - A) (C - A) - (C - A))
      (offset (B - A) (C - A) - (C - A)) =
      dot (offset (B - A) (C - A)) (offset (B - A) (C - A)) -
        2 * dot (offset (B - A) (C - A)) (C - A) + dot (C - A) (C - A) := by
    simp only [dot_sub_left, dot_sub_right, dot_comm (C - A)]
    ring
  rw [hww, h2]
  ring


public theorem imo_2008_p1 : statement := by
  intro A B C H hAcute hOrth A1 A2 B1 B2 C1 C2
    hA12 hA1 hA2 hdA1 hdA2 hB12 hB1 hB2 hdB1 hdB2 hC12 hC1 hC2 hdC1 hdC2
  let O : Plane := circumcenter A B C
  have hnc : cross (B - A) (C - A) ≠ 0 := hAcute.1
  have hOAB : dot (O - A) (O - A) = dot (O - B) (O - B) := by
    dsimp [O]; exact circ_sq_AB A B C hnc
  have hOAC : dot (O - A) (O - A) = dot (O - C) (O - C) := by
    dsimp [O]; exact circ_sq_AC A B C hnc
  have hOBC : dot (O - B) (O - B) = dot (O - C) (O - C) := by linarith
  have hOBA : dot (O - B) (O - B) = dot (O - A) (O - A) := by linarith
  have hOCA : dot (O - C) (O - C) = dot (O - A) (O - A) := by linarith
  have hOCB : dot (O - C) (O - C) = dot (O - B) (O - B) := by linarith
  have hnc_B : cross (C - B) (A - B) ≠ 0 := by
    have e1 : C - B = (C - A) - (B - A) := by abel
    have e2 : A - B = -(B - A) := by abel
    rw [e1, e2, cross_neg_right, cross_sub_left, cross_self, sub_zero, cross_comm, neg_neg]
    exact hnc
  have hnc_C : cross (A - C) (B - C) ≠ 0 := by
    have e1 : A - C = -(C - A) := by abel
    have e2 : B - C = (B - A) - (C - A) := by abel
    rw [e1, e2]
    have hneg : cross (-(C - A)) ((B - A) - (C - A)) =
        -(cross (C - A) ((B - A) - (C - A))) := by
      simp [cross]; ring
    rw [hneg, cross_sub_right, cross_self, sub_zero, cross_comm, neg_neg]
    exact hnc
  have hOrthB : isOrthocenter B C A H :=
    ⟨hnc_B, hOrth.2.2.1, hOrth.2.2.2, hOrth.2.1⟩
  have hOrthC : isOrthocenter C A B H :=
    ⟨hnc_C, hOrth.2.2.2, hOrth.2.1, hOrth.2.2.1⟩
  let K : ℝ := (dot (O - H) (O - H) + dot (O - A) (O - A)) / 2
  have hA1K : dot (O - A1) (O - A1) = K :=
    side_key hnc hOAB hOAC hOrth hA1 hdA1
  have hA2K : dot (O - A2) (O - A2) = K :=
    side_key hnc hOAB hOAC hOrth hA2 hdA2
  have hB1K : dot (O - B1) (O - B1) = K := by
    have h := side_key hnc_B hOBC hOBA hOrthB hB1 hdB1
    dsimp [K]
    rw [hOBA] at h
    exact h
  have hB2K : dot (O - B2) (O - B2) = K := by
    have h := side_key hnc_B hOBC hOBA hOrthB hB2 hdB2
    dsimp [K]
    rw [hOBA] at h
    exact h
  have hC1K : dot (O - C1) (O - C1) = K := by
    have h := side_key hnc_C hOCA hOCB hOrthC hC1 hdC1
    dsimp [K]
    have hOCA' : dot (O - C) (O - C) = dot (O - A) (O - A) := hOCA
    rw [hOCA'] at h
    exact h
  have hC2K : dot (O - C2) (O - C2) = K := by
    have h := side_key hnc_C hOCA hOCB hOrthC hC2 hdC2
    dsimp [K]
    rw [hOCA] at h
    exact h
  let r : ℝ := dist O A1
  have hA1dist : dist O A1 = r := rfl
  have hA2dist : dist O A2 = r := by
    have hsq : dist O A2 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq_dot, hA2K]
      dsimp [r]
      rw [dist_sq_eq_dot, hA1K]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hB1dist : dist O B1 = r := by
    have hsq : dist O B1 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq_dot, hB1K]
      dsimp [r]
      rw [dist_sq_eq_dot, hA1K]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hB2dist : dist O B2 = r := by
    have hsq : dist O B2 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq_dot, hB2K]
      dsimp [r]
      rw [dist_sq_eq_dot, hA1K]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hC1dist : dist O C1 = r := by
    have hsq : dist O C1 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq_dot, hC1K]
      dsimp [r]
      rw [dist_sq_eq_dot, hA1K]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hC2dist : dist O C2 = r := by
    have hsq : dist O C2 ^ 2 = r ^ 2 := by
      rw [dist_sq_eq_dot, hC2K]
      dsimp [r]
      rw [dist_sq_eq_dot, hA1K]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hrpos : 0 < r := by
    have hrne : r ≠ 0 := by
      intro hr0
      have hOA1 : O = A1 := dist_eq_zero.mp (by dsimp [r] at hr0; exact hr0)
      have hOA2 : O = A2 := dist_eq_zero.mp (by rw [hA2dist, hr0])
      exact hA12 (hOA1.symm.trans hOA2)
    exact lt_of_le_of_ne dist_nonneg (Ne.symm hrne)
  exact ⟨O, r, hrpos, hA1dist, hA2dist, hB1dist, hB2dist, hC1dist, hC2dist⟩

end Imo2008P1
