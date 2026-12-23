/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1989/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1989P2` -> `Imo1989P2`; `public theorem main`
-> `public theorem imo_1989_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Imo1989P2

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar inner product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `X` and `Y` lie on the same strict side of the line through `P` and `Q`. -/
@[expose] public def sameSide (P Q X Y : Plane) : Prop :=
  0 < cross (Q - P) (X - P) * cross (Q - P) (Y - P)

/-- `X` and `Y` lie on opposite strict sides of the line through `P` and `Q`. -/
@[expose] public def oppositeSide (P Q X Y : Plane) : Prop :=
  cross (Q - P) (X - P) * cross (Q - P) (Y - P) < 0

/-- `ABC` is an acute-angled triangle: the dot products at all three vertices
are positive. For a non-collinear triangle this is equivalent to all three
angles being acute. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
      0 < dot (A - C) (B - C)

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- The unit vector in the direction of `v`. -/
@[expose] public noncomputable def unit (v : Plane) : Plane :=
  (‖v‖⁻¹) • v

/-- `Z` lies on the external angle bisector of the angle `XVY` at the vertex
`V`. The external bisector direction is `unit (X - V) - unit (Y - V)`, which is
perpendicular to the internal bisector direction `unit (X - V) + unit (Y - V)`.
-/
@[expose] public noncomputable def onExternalBisector
    (V X Y Z : Plane) : Prop :=
  Z ≠ V ∧ cross (Z - V) (unit (X - V) - unit (Y - V)) = 0

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `X` is `A_1`: the second intersection of the circumcircle of `ABC` with
the internal bisector of angle `A`. It is the midpoint of the arc `BC` not
containing `A`, characterized by being on the circumcircle, equidistant from
`B` and `C`, and lying on the opposite side of `BC` from `A`. -/
@[expose] public noncomputable def isA1 (A B C O X : Plane) : Prop :=
  dist O X = dist O A ∧ dist X B = dist X C ∧ oppositeSide B C A X

/-- `X` is `B_1`, the second intersection with the internal bisector at `B`:
on the circumcircle, equidistant from `C` and `A`, and on the opposite side of
`CA` from `B`. -/
@[expose] public noncomputable def isB1 (A B C O X : Plane) : Prop :=
  dist O X = dist O B ∧ dist X C = dist X A ∧ oppositeSide C A B X

/-- `X` is `C_1`, the second intersection with the internal bisector at `C`:
on the circumcircle, equidistant from `A` and `B`, and on the opposite side of
`AB` from `C`. -/
@[expose] public noncomputable def isC1 (A B C O X : Plane) : Prop :=
  dist O X = dist O C ∧ dist X A = dist X B ∧ oppositeSide A B C X

/-- `X` is `A_0`: it lies on the line `AA_1` and on the external bisectors of
angles `B` and `C`. -/
@[expose] public noncomputable def isA0 (A B C A1 X : Plane) : Prop :=
  onLine A A1 X ∧
    onExternalBisector B A C X ∧
      onExternalBisector C A B X

/-- `X` is `B_0`: on the line `BB_1` and on the external bisectors of angles
`A` and `C`. -/
@[expose] public noncomputable def isB0 (A B C B1 X : Plane) : Prop :=
  onLine B B1 X ∧
    onExternalBisector A B C X ∧
      onExternalBisector C A B X

/-- `X` is `C_0`: on the line `CC_1` and on the external bisectors of angles
`A` and `B`. -/
@[expose] public noncomputable def isC0 (A B C C1 X : Plane) : Prop :=
  onLine C C1 X ∧
    onExternalBisector A B C X ∧
      onExternalBisector B A C X

/-- The area of the triangle `XYZ`. -/
@[expose] public noncomputable def areaTri (X Y Z : Plane) : ℝ :=
  |cross (Y - X) (Z - X)| / 2

/-- The area of the hexagon with vertices `A, C1, B, A1, C, B1` in that cyclic
order, computed by the shoelace formula. -/
@[expose] public noncomputable def areaHex
    (A C1 B A1 C B1 : Plane) : ℝ :=
  |cross A C1 + cross C1 B + cross B A1 + cross A1 C +
      cross C B1 + cross B1 A| / 2

/-- Complete statement of IMO 1989 Problem 2, both parts.

`ABC` is acute with circumcentre `O`; `A1`, `B1`, `C1` are the second
intersections of the internal angle bisectors with the circumcircle (encoded
by the arc-midpoint characterizations above); `A0`, `B0`, `C0` are the
intersections of `AA1`, `BB1`, `CC1` with the external bisectors at the other
two vertices. Part (i) states
`area(A0B0C0) = 2 * area(AC1BA1CB1)`; part (ii) states
`area(A0B0C0) ≥ 4 * area(ABC)`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C O A1 B1 C1 A0 B0 C0 : Plane,
    acuteTriangle A B C →
      isCircumcenter O A B C →
        isA1 A B C O A1 →
          isB1 A B C O B1 →
            isC1 A B C O C1 →
              isA0 A B C A1 A0 →
                isB0 A B C B1 B0 →
                  isC0 A B C C1 C0 →
                    areaTri A0 B0 C0 = 2 * areaHex A C1 B A1 C B1 ∧
                      areaTri A0 B0 C0 ≥ 4 * areaTri A B C

/-! ### Proof -/

private lemma norm_sq_plane (v : Plane) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  simp

private lemma cross_sub_add_cross (u v w : Plane) :
    cross (v - u) (w - u) = cross u v + cross v w + cross w u := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_sub_swap (P Q R : Plane) :
    cross (Q - P) (R - P) = cross (R - Q) (P - Q) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_sq_add_dot_sq (u v : Plane) :
    cross u v ^ 2 + dot u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [cross, dot, norm_sq_plane]
  ring

private lemma heron_cross_sq (P Q R : Plane) :
    4 * cross (Q - P) (R - P) ^ 2 =
      (dist Q R + dist R P + dist P Q) *
      (dist R P + dist P Q - dist Q R) *
      (dist P Q + dist Q R - dist R P) *
      (dist Q R + dist R P - dist P Q) := by
  have h1 : dist Q R ^ 2 = (Q 0 - R 0) ^ 2 + (Q 1 - R 1) ^ 2 := dist_sq_plane Q R
  have h2 : dist R P ^ 2 = (R 0 - P 0) ^ 2 + (R 1 - P 1) ^ 2 := dist_sq_plane R P
  have h3 : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := dist_sq_plane P Q
  have h4 : (dist Q R + dist R P + dist P Q) *
      (dist R P + dist P Q - dist Q R) *
      (dist P Q + dist Q R - dist R P) *
      (dist Q R + dist R P - dist P Q) =
      2 * dist Q R ^ 2 * dist R P ^ 2 + 2 * dist R P ^ 2 * dist P Q ^ 2 +
      2 * dist P Q ^ 2 * dist Q R ^ 2 -
      dist Q R ^ 4 - dist R P ^ 4 - dist P Q ^ 4 := by ring
  rw [h4]
  have h5 : dist Q R ^ 4 = (dist Q R ^ 2) ^ 2 := by ring
  have h6 : dist R P ^ 4 = (dist R P ^ 2) ^ 2 := by ring
  have h7 : dist P Q ^ 4 = (dist P Q ^ 2) ^ 2 := by ring
  rw [h5, h6, h7, h1, h2, h3]
  simp only [cross, PiLp.sub_apply]
  ring

private lemma circumradius_sq_cross_sq
    (O P Q R : Plane)
    (hOPQ : dist O P = dist O Q)
    (hOQR : dist O Q = dist O R) :
    4 * dist O P ^ 2 * cross (Q - P) (R - P) ^ 2 =
      dist Q R ^ 2 * dist R P ^ 2 * dist P Q ^ 2 := by
  set u := P - O
  set v := Q - O
  set w := R - O
  have hu : u 0 ^ 2 + u 1 ^ 2 = dist O P ^ 2 := by
    rw [dist_comm, dist_eq_norm, norm_sq_plane]
  have hv : v 0 ^ 2 + v 1 ^ 2 = dist O P ^ 2 := by
    rw [hOPQ, dist_comm, dist_eq_norm, norm_sq_plane]
  have hw : w 0 ^ 2 + w 1 ^ 2 = dist O P ^ 2 := by
    rw [hOPQ, hOQR, dist_comm, dist_eq_norm, norm_sq_plane]
  have ha : dist Q R ^ 2 = 2 * dist O P ^ 2 - 2 * dot v w := by
    rw [dist_sq_plane]
    have h0 : Q 0 - R 0 = v 0 - w 0 := by simp [v, w]
    have h1 : Q 1 - R 1 = v 1 - w 1 := by simp [v, w]
    simp only [dot, h0, h1]
    linarith [hv, hw]
  have hb : dist R P ^ 2 = 2 * dist O P ^ 2 - 2 * dot w u := by
    rw [dist_sq_plane]
    have h0 : R 0 - P 0 = w 0 - u 0 := by simp [w, u]
    have h1 : R 1 - P 1 = w 1 - u 1 := by simp [w, u]
    simp only [dot, h0, h1]
    linarith [hw, hu]
  have hc : dist P Q ^ 2 = 2 * dist O P ^ 2 - 2 * dot u v := by
    rw [dist_sq_plane]
    have h0 : P 0 - Q 0 = u 0 - v 0 := by simp [u, v]
    have h1 : P 1 - Q 1 = u 1 - v 1 := by simp [u, v]
    simp only [dot, h0, h1]
    linarith [hu, hv]
  have hgram :
      dot u u * (dot v v * dot w w - dot v w ^ 2) -
      dot u v * (dot u v * dot w w - dot v w * dot w u) +
      dot w u * (dot u v * dot v w - dot v v * dot w u) = 0 := by
    simp only [dot]
    ring
  have hduu : dot u u = dist O P ^ 2 := by simp only [dot]; linarith [hu]
  have hdvv : dot v v = dist O P ^ 2 := by simp only [dot]; linarith [hv]
  have hdww : dot w w = dist O P ^ 2 := by simp only [dot]; linarith [hw]
  have hvw : dot v w = dist O P ^ 2 - dist Q R ^ 2 / 2 := by linarith
  have hwu : dot w u = dist O P ^ 2 - dist R P ^ 2 / 2 := by linarith
  have huv : dot u v = dist O P ^ 2 - dist P Q ^ 2 / 2 := by linarith
  rw [hduu, hdvv, hdww, hvw, hwu, huv] at hgram
  have hheron := heron_cross_sq P Q R
  have hpoly :
      (dist Q R + dist R P + dist P Q) *
      (dist R P + dist P Q - dist Q R) *
      (dist P Q + dist Q R - dist R P) *
      (dist Q R + dist R P - dist P Q) =
      2 * dist Q R ^ 2 * dist R P ^ 2 + 2 * dist R P ^ 2 * dist P Q ^ 2 +
      2 * dist P Q ^ 2 * dist Q R ^ 2 -
      dist Q R ^ 4 - dist R P ^ 4 - dist P Q ^ 4 := by ring
  rw [hpoly] at hheron
  nlinarith [hgram, hheron]

private lemma cross_mul_cross_sub_sameSide
    (O P Q R : Plane)
    (hOPQ : dist O P = dist O Q)
    (hOQR : dist O Q = dist O R) :
    cross (P - O) (Q - O) * cross (Q - P) (R - P) =
      (dist P Q ^ 2 / 2) * dot (P - R) (Q - R) := by
  set u := P - O
  set v := Q - O
  set w := R - O
  have hu : u 0 ^ 2 + u 1 ^ 2 = dist O P ^ 2 := by
    rw [dist_comm, dist_eq_norm, norm_sq_plane]
  have hv : v 0 ^ 2 + v 1 ^ 2 = dist O P ^ 2 := by
    rw [hOPQ, dist_comm, dist_eq_norm, norm_sq_plane]
  have hw : w 0 ^ 2 + w 1 ^ 2 = dist O P ^ 2 := by
    rw [hOPQ, hOQR, dist_comm, dist_eq_norm, norm_sq_plane]
  have hc : dist P Q ^ 2 / 2 = dist O P ^ 2 - dot u v := by
    rw [dist_sq_plane]
    have h0 : P 0 - Q 0 = u 0 - v 0 := by simp [u, v]
    have h1 : P 1 - Q 1 = u 1 - v 1 := by simp [u, v]
    simp only [dot, h0, h1]
    linarith [hu, hv]
  have hpr : P - R = u - w := by simp [u, w]
  have hqr : Q - R = v - w := by simp [v, w]
  have hqp : Q - P = v - u := by simp [v, u]
  have hrp : R - P = w - u := by simp [w, u]
  rw [hc, hpr, hqr, hqp, hrp]
  have hu' : dot u u = dist O P ^ 2 := by simp only [dot]; linarith [hu]
  have hv' : dot v v = dist O P ^ 2 := by simp only [dot]; linarith [hv]
  have hw' : dot w w = dist O P ^ 2 := by simp only [dot]; linarith [hw]
  have h1 : cross u v * cross (v - u) (w - u) =
      cross u v ^ 2 + cross u v * cross v w + cross u v * cross w u := by
    simp only [cross, PiLp.sub_apply]; ring
  have h2 : cross u v ^ 2 = dot u u * dot v v - dot u v ^ 2 := by
    simp only [cross, dot]; ring
  have h3 : cross u v * cross v w = dot u v * dot v w - dot v v * dot u w := by
    simp only [cross, dot]; ring
  have h4 : cross u v * cross w u = dot u w * dot u v - dot u u * dot v w := by
    simp only [cross, dot]; ring
  have h5 : dot (u - w) (v - w) = dot u v - dot u w - dot v w + dot w w := by
    simp only [dot, PiLp.sub_apply]; ring
  rw [h1, h2, h3, h4, h5, hu', hv', hw']
  ring

private lemma arc_midpoint_cross
    (O P Q R X : Plane)
    (hD : cross (Q - P) (R - P) ≠ 0)
    (hOPQ : dist O P = dist O Q)
    (hOQR : dist O Q = dist O R)
    (hOX : dist O X = dist O P)
    (hXPQ : dist X P = dist X Q)
    (hOpp : oppositeSide P Q R X)
    (hAcute : 0 < dot (P - R) (Q - R)) :
    cross (P - O) (X - O) + cross (X - O) (Q - O) =
      if 0 < cross (Q - P) (R - P) then dist O P * dist P Q else -(dist O P * dist P Q) := by
  set u := P - O
  set v := Q - O
  set x := X - O
  have hne : P ≠ Q := by
    intro h
    apply hD
    simp [h, cross]
  have hc_pos : 0 < dist P Q := dist_pos.mpr hne
  have hsameside : 0 < cross u v * cross (Q - P) (R - P) := by
    rw [cross_mul_cross_sub_sameSide O P Q R hOPQ hOQR]
    positivity
  have hdot : dot x (u - v) = 0 := by
    have h1 : dist X P ^ 2 = dist X Q ^ 2 := by rw [hXPQ]
    rw [dist_sq_plane, dist_sq_plane] at h1
    have hx : x 0 ^ 2 + x 1 ^ 2 = dist O P ^ 2 := by
      rw [← hOX, dist_comm, dist_eq_norm, norm_sq_plane]
    have hu : u 0 ^ 2 + u 1 ^ 2 = dist O P ^ 2 := by
      rw [dist_comm, dist_eq_norm, norm_sq_plane]
    have hv : v 0 ^ 2 + v 1 ^ 2 = dist O P ^ 2 := by
      rw [hOPQ, dist_comm, dist_eq_norm, norm_sq_plane]
    have hp0 : X 0 - P 0 = x 0 - u 0 := by simp [x, u]
    have hp1 : X 1 - P 1 = x 1 - u 1 := by simp [x, u]
    have hq0 : X 0 - Q 0 = x 0 - v 0 := by simp [x, v]
    have hq1 : X 1 - Q 1 = x 1 - v 1 := by simp [x, v]
    rw [hp0, hp1, hq0, hq1] at h1
    simp only [dot, PiLp.sub_apply]
    linarith [hx, hu, hv, h1]
  have hcross_sq : cross (v - u) x ^ 2 = dist O P ^ 2 * dist P Q ^ 2 := by
    have h := cross_sq_add_dot_sq (v - u) x
    have hdot' : dot (v - u) x = 0 := by
      simp only [dot, PiLp.sub_apply] at hdot ⊢
      linarith
    rw [hdot', zero_pow (by norm_num), add_zero] at h
    have hvu : ‖v - u‖ ^ 2 = dist P Q ^ 2 := by
      have hvu_eq : v - u = Q - P := by simp [u, v]
      rw [hvu_eq, ← dist_eq_norm, dist_comm]
    have hx : ‖x‖ ^ 2 = dist O P ^ 2 := by
      rw [← hOX, dist_comm, dist_eq_norm]
    rw [hvu, hx] at h
    nlinarith
  have hsum : cross (P - O) (X - O) + cross (X - O) (Q - O) = - cross (v - u) x := by
    simp only [u, v, x, cross, PiLp.sub_apply]
    ring
  rw [hsum]
  have hopp_eq : cross (Q - P) (X - P) = cross (v - u) x + cross u v := by
    simp only [u, v, x, cross, PiLp.sub_apply]
    ring
  have hOpp' : cross (Q - P) (R - P) * (cross (v - u) x + cross u v) < 0 := by
    rw [← hopp_eq]
    exact hOpp
  have hR_nonneg : 0 ≤ dist O P := dist_nonneg
  have hsq_eq : cross (v - u) x = dist O P * dist P Q ∨ cross (v - u) x = -(dist O P * dist P Q) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    linarith [hcross_sq]
  split_ifs with hpos
  · have huv_pos : 0 < cross u v := by
      by_contra hle
      push Not at hle
      have : cross u v * cross (Q - P) (R - P) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hpos.le
      linarith
    have hvx_neg : cross (v - u) x < 0 := by
      by_contra hle
      push Not at hle
      have : 0 < cross (Q - P) (R - P) * (cross (v - u) x + cross u v) :=
        mul_pos hpos (by linarith)
      linarith
    rcases hsq_eq with h1 | h1
    · exfalso; have : 0 ≤ dist O P * dist P Q := mul_nonneg hR_nonneg hc_pos.le; linarith
    · linarith
  · have hneg : cross (Q - P) (R - P) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hD
    have huv_neg : cross u v < 0 := by
      by_contra hle
      push Not at hle
      have : cross u v * cross (Q - P) (R - P) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hle hneg.le
      linarith
    have hvx_pos : 0 < cross (v - u) x := by
      by_contra hle
      push Not at hle
      have : 0 < cross (Q - P) (R - P) * (cross (v - u) x + cross u v) :=
        mul_pos_of_neg_of_neg hneg (by linarith)
      linarith
    rcases hsq_eq with h1 | h1
    · linarith
    · exfalso; have : 0 ≤ dist O P * dist P Q := mul_nonneg hR_nonneg hc_pos.le; linarith

private lemma areaHex_sub (O A C1 B A1 C B1 : Plane) :
    areaHex A C1 B A1 C B1 =
      |cross (A - O) (C1 - O) + cross (C1 - O) (B - O) +
       cross (B - O) (A1 - O) + cross (A1 - O) (C - O) +
       cross (C - O) (B1 - O) + cross (B1 - O) (A - O)| / 2 := by
  simp only [areaHex, cross, PiLp.sub_apply]
  ring_nf

private lemma cross_basis_decomp (p q v : Plane) :
    cross p q • v = cross v q • p + cross p v • q := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) :
    cross u (c • v) = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_sub_right (u v w : Plane) :
    cross u (v - w) = cross u v - cross u w := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_add_left (u v w : Plane) :
    cross (u + v) w = cross u w + cross v w := by
  simp only [cross, PiLp.add_apply]
  ring

private lemma cross_sub_left (u v w : Plane) :
    cross (u - v) w = cross u w - cross v w := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) :
    cross (c • u) v = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]
  ring

private lemma sides_pos_of_noncollinear
    (P Q R : Plane) (hD : cross (Q - P) (R - P) ≠ 0) :
    0 < dist Q R ∧ 0 < dist R P ∧ 0 < dist P Q ∧
      0 < dist R P + dist P Q - dist Q R := by
  have hPQ : P ≠ Q := by intro h; apply hD; simp [h, cross]
  have hQR : Q ≠ R := by intro h; apply hD; simp [h, cross, PiLp.sub_apply]; ring
  have hRP : R ≠ P := by intro h; apply hD; simp [h, cross]
  have ha : 0 < dist Q R := dist_pos.mpr hQR
  have hb : 0 < dist R P := dist_pos.mpr hRP
  have hc : 0 < dist P Q := dist_pos.mpr hPQ
  have htri : dist Q R ≤ dist R P + dist P Q := by
    calc dist Q R = dist R Q := dist_comm Q R
      _ ≤ dist R P + dist P Q := dist_triangle R P Q
  have hheron := heron_cross_sq P Q R
  have hD2 : 0 < 4 * cross (Q - P) (R - P) ^ 2 := by positivity
  have hsa_ne : dist R P + dist P Q - dist Q R ≠ 0 := by
    intro h0
    rw [h0] at hheron
    linarith
  exact ⟨ha, hb, hc, lt_of_le_of_ne (sub_nonneg.mpr htri) hsa_ne.symm⟩

private lemma onExternalBisector_symm
    (V X Y Z : Plane) (h : onExternalBisector V X Y Z) :
    onExternalBisector V Y X Z := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  simp only [cross, PiLp.sub_apply] at h1 ⊢
  linarith

private lemma excenter_eq
    (P Q R X : Plane)
    (hD : cross (Q - P) (R - P) ≠ 0)
    (hQ : onExternalBisector Q P R X)
    (hR : onExternalBisector R P Q X) :
    X = P + (dist R P / (dist R P + dist P Q - dist Q R)) • (Q - P) +
            (dist P Q / (dist R P + dist P Q - dist Q R)) • (R - P) := by
  obtain ⟨ha, hb, hc, hsa⟩ := sides_pos_of_noncollinear P Q R hD
  set D := cross (Q - P) (R - P)
  set l := cross (X - P) (R - P) / D
  set m := cross (Q - P) (X - P) / D
  have hdecomp : X - P = l • (Q - P) + m • (R - P) := by
    have hcb := cross_basis_decomp (Q - P) (R - P) (X - P)
    apply smul_right_injective Plane hD
    calc D • (X - P)
        = cross (X - P) (R - P) • (Q - P) + cross (Q - P) (X - P) • (R - P) := hcb
      _ = (D * l) • (Q - P) + (D * m) • (R - P) := by
            simp [l, m, mul_div_cancel₀ _ hD]
      _ = D • (l • (Q - P) + m • (R - P)) := by
            simp only [smul_add, smul_smul]
  have hQ_eq : cross (X - Q) (unit (P - Q) - unit (R - Q)) = 0 := hQ.2
  have hR_eq : cross (X - R) (unit (P - R) - unit (Q - R)) = 0 := hR.2
  have hPQ_norm : ‖P - Q‖ = dist P Q := by rw [← dist_eq_norm]
  have hRQ_norm : ‖R - Q‖ = dist Q R := by rw [← dist_eq_norm, dist_comm]
  have hPR_norm : ‖P - R‖ = dist R P := by rw [← dist_eq_norm, dist_comm]
  have hQR_norm : ‖Q - R‖ = dist Q R := by rw [← dist_eq_norm]
  have hQ_lin : dist P Q * l + (dist P Q - dist Q R) * m = dist P Q := by
    have h1 : (dist P Q * dist Q R) * cross (X - Q) (unit (P - Q) - unit (R - Q)) = 0 := by
      rw [hQ_eq, mul_zero]
    have hXQ : X - Q = (l - 1) • (Q - P) + m • (R - P) := by
      calc X - Q = (X - P) - (Q - P) := by abel
        _ = (l • (Q - P) + m • (R - P)) - (Q - P) := by rw [hdecomp]
        _ = (l - 1) • (Q - P) + m • (R - P) := by
              rw [sub_smul, one_smul]; abel
    have huQ : (dist P Q * dist Q R) • (unit (P - Q) - unit (R - Q)) =
        (dist P Q - dist Q R) • (Q - P) - dist P Q • (R - P) := by
      have hc0 : dist P Q ≠ 0 := hc.ne'
      have ha0 : dist Q R ≠ 0 := ha.ne'
      ext i
      fin_cases i <;>
        simp only [unit, hPQ_norm, hRQ_norm, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp <;> ring
    have hcrossQ : (dist P Q * dist Q R) * cross (X - Q) (unit (P - Q) - unit (R - Q)) =
        ((l - 1) * (- dist P Q) - m * (dist P Q - dist Q R)) * D := by
      rw [← cross_smul_right, huQ, hXQ]
      simp only [D, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcrossQ] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hD
  have hR_lin : (dist R P - dist Q R) * l + dist R P * m = dist R P := by
    have h1 : (dist R P * dist Q R) * cross (X - R) (unit (P - R) - unit (Q - R)) = 0 := by
      rw [hR_eq, mul_zero]
    have hXR : X - R = l • (Q - P) + (m - 1) • (R - P) := by
      calc X - R = (X - P) - (R - P) := by abel
        _ = (l • (Q - P) + m • (R - P)) - (R - P) := by rw [hdecomp]
        _ = l • (Q - P) + (m - 1) • (R - P) := by
              rw [sub_smul, one_smul]; abel
    have huR : (dist R P * dist Q R) • (unit (P - R) - unit (Q - R)) =
        - dist R P • (Q - P) + (dist R P - dist Q R) • (R - P) := by
      have hb0 : dist R P ≠ 0 := hb.ne'
      have ha0 : dist Q R ≠ 0 := ha.ne'
      ext i
      fin_cases i <;>
        simp only [unit, hPR_norm, hQR_norm, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul] <;>
        field_simp <;> ring
    have hcrossR : (dist R P * dist Q R) * cross (X - R) (unit (P - R) - unit (Q - R)) =
        (l * (dist R P - dist Q R) - (m - 1) * (- dist R P)) * D := by
      rw [← cross_smul_right, huR, hXR]
      simp only [D, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hcrossR] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · linarith
    · exact absurd h2 hD
  have hdet : dist Q R * (dist R P + dist P Q - dist Q R) ≠ 0 :=
    (mul_pos ha hsa).ne'
  have hl : l = dist R P / (dist R P + dist P Q - dist Q R) := by
    have hsys : dist Q R * (dist R P + dist P Q - dist Q R) * l =
        dist Q R * dist R P := by
      nlinarith [hQ_lin, hR_lin]
    field_simp
    nlinarith [hsys]
  have hm : m = dist P Q / (dist R P + dist P Q - dist Q R) := by
    have hsys : dist Q R * (dist R P + dist P Q - dist Q R) * m =
        dist Q R * dist P Q := by
      nlinarith [hQ_lin, hR_lin]
    field_simp
    nlinarith [hsys]
  calc X = P + (X - P) := by abel
    _ = P + (l • (Q - P) + m • (R - P)) := by rw [hdecomp]
    _ = P + l • (Q - P) + m • (R - P) := by abel
    _ = P + (dist R P / (dist R P + dist P Q - dist Q R)) • (Q - P) +
            (dist P Q / (dist R P + dist P Q - dist Q R)) • (R - P) := by rw [hl, hm]

public theorem imo_1989_p2 : statement := by
  intro A B C O A1 B1 C1 A0 B0 C0 hAcute hCirc hA1 hB1 hC1 hA0 hB0 hC0
  rcases hCirc with ⟨hD, hOAB, hOBC⟩
  rcases hAcute with ⟨hAcA, hAcB, hAcC⟩
  rcases hA1 with ⟨hOA1, hA1BC, hOppA1⟩
  rcases hB1 with ⟨hOB1, hB1CA, hOppB1⟩
  rcases hC1 with ⟨hOC1, hC1AB, hOppC1⟩
  rcases hA0 with ⟨_, hA0B, hA0C⟩
  rcases hB0 with ⟨_, hB0A, hB0C⟩
  rcases hC0 with ⟨_, hC0A, hC0B⟩
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set R := dist O A
  set D := cross (B - A) (C - A)
  have hD_AB : cross (C - B) (A - B) = D := (cross_sub_swap A B C).symm
  have hD_CA : cross (A - C) (B - C) = D := cross_sub_swap C A B
  have hD_BC : cross (C - B) (A - B) ≠ 0 := by rw [hD_AB]; exact hD
  have hD_CA' : cross (A - C) (B - C) ≠ 0 := by rw [hD_CA]; exact hD
  obtain ⟨ha_pos, hb_pos, hc_pos, hsa_pos⟩ := sides_pos_of_noncollinear A B C hD
  obtain ⟨_, _, _, hsb_pos⟩ := sides_pos_of_noncollinear B C A hD_BC
  obtain ⟨_, _, _, hsc_pos⟩ := sides_pos_of_noncollinear C A B hD_CA'
  have hR_pos : 0 < R := by
    by_contra hle
    push Not at hle
    have hR0 : R = 0 := le_antisymm hle dist_nonneg
    have hOA : O = A := dist_eq_zero.mp hR0
    have hOB : O = B := dist_eq_zero.mp (hOAB.symm.trans hR0)
    have hAB : A = B := hOA.symm.trans hOB
    apply hD
    simp [hAB, cross]
  -- Step 1: areaHex A C1 B A1 C B1 = R * (a + b + c) / 2
  have hC1_cross := arc_midpoint_cross O A B C C1 hD hOAB hOBC (hOC1.trans (hOAB.trans hOBC).symm)
    hC1AB hOppC1 hAcC
  have hA1_cross := arc_midpoint_cross O B C A A1 hD_BC hOBC (hOBC.symm.trans hOAB.symm)
    (hOA1.trans hOAB) hA1BC hOppA1 hAcA
  have hAcB' : 0 < dot (C - B) (A - B) := by
    have hsymm : dot (C - B) (A - B) = dot (A - B) (C - B) := by
      simp only [dot]; ring
    linarith
  have hB1_cross := arc_midpoint_cross O C A B B1 hD_CA' (hOAB.trans hOBC).symm hOAB
    (hOB1.trans hOBC) hB1CA hOppB1 hAcB'
  rw [hD_AB] at hA1_cross
  rw [hD_CA] at hB1_cross
  have hOAC : dist O B = R := hOAB.symm
  have hOBC' : dist O C = R := (hOAB.trans hOBC).symm
  have hHex : areaHex A C1 B A1 C B1 = R * (a + b + c) / 2 := by
    rw [areaHex_sub O A C1 B A1 C B1]
    have hsum :
        (cross (A - O) (C1 - O) + cross (C1 - O) (B - O)) +
        (cross (B - O) (A1 - O) + cross (A1 - O) (C - O)) +
        (cross (C - O) (B1 - O) + cross (B1 - O) (A - O)) =
        if 0 < D then R * (a + b + c) else -(R * (a + b + c)) := by
      rw [hC1_cross, hA1_cross, hB1_cross, hOAC, hOBC']
      split_ifs <;> ring
    have hreassoc :
        cross (A - O) (C1 - O) + cross (C1 - O) (B - O) +
        cross (B - O) (A1 - O) + cross (A1 - O) (C - O) +
        cross (C - O) (B1 - O) + cross (B1 - O) (A - O) =
        (cross (A - O) (C1 - O) + cross (C1 - O) (B - O)) +
        (cross (B - O) (A1 - O) + cross (A1 - O) (C - O)) +
        (cross (C - O) (B1 - O) + cross (B1 - O) (A - O)) := by ring
    rw [hreassoc, hsum]
    split_ifs
    · rw [abs_of_pos (by positivity)]
    · rw [abs_neg, abs_of_pos (by positivity)]
  -- Step 2: excenters A0, B0, C0
  have hA0_eq := excenter_eq A B C A0 hD hA0B hA0C
  have hB0_eq := excenter_eq B C A B0 hD_BC (onExternalBisector_symm C A B B0 hB0C) hB0A
  have hC0_eq := excenter_eq C A B C0 hD_CA' (onExternalBisector_symm A B C C0 hC0A)
    (onExternalBisector_symm B A C C0 hC0B)
  set sa := b + c - a
  set sb := c + a - b
  set sc := a + b - c
  have hA0_sub : A0 - A = (b / sa) • (B - A) + (c / sa) • (C - A) := by
    rw [hA0_eq]; abel
  have hB0_sub : B0 - A = (-b / sb) • (B - A) + (c / sb) • (C - A) := by
    have h1 : B0 = B + (c / sb) • (C - B) + (a / sb) • (A - B) := hB0_eq
    have hsb_ne : sb ≠ 0 := hsb_pos.ne'
    have hCB : C - B = (C - A) - (B - A) := by abel
    have hAB : A - B = -(B - A) := by abel
    calc B0 - A = (B - A) + (c / sb) • (C - B) + (a / sb) • (A - B) := by
          rw [h1]; abel
      _ = (B - A) + (c / sb) • ((C - A) - (B - A)) + (a / sb) • (-(B - A)) := by
          rw [hCB, hAB]
      _ = (1 - c / sb - a / sb) • (B - A) + (c / sb) • (C - A) := by
          simp only [smul_sub, smul_neg, sub_smul, one_smul]; abel
      _ = (-b / sb) • (B - A) + (c / sb) • (C - A) := by
          congr 2; field_simp; ring
  have hC0_sub : C0 - A = (b / sc) • (B - A) + (-c / sc) • (C - A) := by
    have h1 : C0 = C + (a / sc) • (A - C) + (b / sc) • (B - C) := hC0_eq
    have hsc_ne : sc ≠ 0 := hsc_pos.ne'
    have hAC : A - C = -(C - A) := by abel
    have hBC : B - C = (B - A) - (C - A) := by abel
    calc C0 - A = (C - A) + (a / sc) • (A - C) + (b / sc) • (B - C) := by
          rw [h1]; abel
      _ = (C - A) + (a / sc) • (-(C - A)) + (b / sc) • ((B - A) - (C - A)) := by
          rw [hAC, hBC]
      _ = (b / sc) • (B - A) + (1 - a / sc - b / sc) • (C - A) := by
          simp only [smul_sub, smul_neg, sub_smul, one_smul]; abel
      _ = (b / sc) • (B - A) + (-c / sc) • (C - A) := by
          congr 2; field_simp; ring
  have hExCross : cross (B0 - A0) (C0 - A0) =
      (4 * a * b * c / (sa * sb * sc)) * D := by
    have hBA : B0 - A0 = (B0 - A) - (A0 - A) := by abel
    have hCA : C0 - A0 = (C0 - A) - (A0 - A) := by abel
    rw [hBA, hCA, hA0_sub, hB0_sub, hC0_sub]
    have hsa_ne : sa ≠ 0 := hsa_pos.ne'
    have hsb_ne : sb ≠ 0 := hsb_pos.ne'
    have hsc_ne : sc ≠ 0 := hsc_pos.ne'
    simp only [D, cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hExArea : areaTri A0 B0 C0 =
      (4 * a * b * c / (sa * sb * sc)) * areaTri A B C := by
    rw [areaTri, areaTri, hExCross, abs_mul]
    have hpos : 0 < 4 * a * b * c / (sa * sb * sc) := by positivity
    rw [abs_of_pos hpos]
    ring
  -- Step 3: relate R, |D|, a, b, c
  have hRD : 2 * R * |D| = a * b * c := by
    have h1 := circumradius_sq_cross_sq O A B C hOAB hOBC
    have h2 : (2 * R * |D|) ^ 2 = (a * b * c) ^ 2 := by
      calc (2 * R * |D|) ^ 2 = 4 * R ^ 2 * D ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
        _ = a ^ 2 * b ^ 2 * c ^ 2 := h1
        _ = (a * b * c) ^ 2 := by ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h2
  have hHeron : 4 * |D| ^ 2 = (a + b + c) * sa * sb * sc := by
    rw [sq_abs]
    exact heron_cross_sq A B C
  -- Step 4: prove both parts
  refine ⟨?_, ?_⟩
  · rw [hExArea, hHex, areaTri]
    have hsa_ne : sa ≠ 0 := hsa_pos.ne'
    have hsb_ne : sb ≠ 0 := hsb_pos.ne'
    have hsc_ne : sc ≠ 0 := hsc_pos.ne'
    have hD_ne : |D| ≠ 0 := (abs_pos.mpr hD).ne'
    change 4 * a * b * c / (sa * sb * sc) * (|D| / 2) = 2 * (R * (a + b + c) / 2)
    field_simp
    calc 4 * a * b * c * |D|
        = 2 * (a * b * c) * (2 * |D|) := by ring
      _ = 2 * (2 * R * |D|) * (2 * |D|) := by rw [← hRD]
      _ = 2 * R * (4 * |D| ^ 2) := by ring
      _ = 2 * R * ((a + b + c) * sa * sb * sc) := by rw [hHeron]
      _ = sa * sb * sc * 2 * R * (a + b + c) := by ring
  · rw [hExArea]
    have hineq : sa * sb * sc ≤ a * b * c := by
      have hdiff : 8 * (a * b * c - sa * sb * sc) =
          sa * (sb - sc) ^ 2 + sb * (sc - sa) ^ 2 + sc * (sa - sb) ^ 2 := by
        simp only [sa, sb, sc]; ring
      have hnn : 0 ≤ sa * (sb - sc) ^ 2 + sb * (sc - sa) ^ 2 + sc * (sa - sb) ^ 2 := by
        positivity
      linarith
    have hratio : 4 ≤ 4 * a * b * c / (sa * sb * sc) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hTri_nn : 0 ≤ areaTri A B C := by
      rw [areaTri]; positivity
    exact mul_le_mul_of_nonneg_right hratio hTri_nn

end Imo1989P2
