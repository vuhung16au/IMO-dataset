/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1971/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1971P4` -> `Imo1971P4`; `public theorem main`
-> `public theorem imo_1971_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

namespace Imo1971P4

/-- Three-dimensional Euclidean space. -/
public abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate dot product in three-space. -/
@[expose] public def dot (u v : Space3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The scalar triple product of three vectors. -/
@[expose] public def det3 (u v w : Space3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The triangle `PQR` is acute-angled: the dot products at all three vertices
are positive. This also implies that the three points are non-collinear. -/
@[expose] public def acuteFace (P Q R : Space3) : Prop :=
  dot (Q - P) (R - P) > 0 ∧
    dot (P - Q) (R - Q) > 0 ∧
      dot (P - R) (Q - R) > 0

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt A D B` is `∠DAB`, `angleAt C B D` is `∠BCD`,
`angleAt D C A` is `∠CDA`, and `angleAt B A C` is `∠ABC`. -/
@[expose] public noncomputable def angleAt (V X Y : Space3) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The four vertices form a tetrahedron (they are affinely independent) and
all four faces are acute-angled triangles. -/
@[expose] public def acuteTetrahedron (A B C D : Space3) : Prop :=
  acuteFace A B C ∧ acuteFace A B D ∧ acuteFace A C D ∧ acuteFace B C D ∧
    det3 (B - A) (C - A) (D - A) ≠ 0

/-- `X` is an interior point of the segment `PQ`. -/
@[expose] public def onOpenSegment (P Q X : Space3) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • P + t • Q

/-- A path `XYZTX` is admissible when `X, Y, Z, T` lie in the interiors of the
edges `AB, BC, CD, DA`, respectively. The four points are encoded as
`p 0 = X`, `p 1 = Y`, `p 2 = Z`, `p 3 = T`. -/
@[expose] public def validPath (A B C D : Space3)
    (p : Fin 4 → Space3) : Prop :=
  onOpenSegment A B (p 0) ∧ onOpenSegment B C (p 1) ∧
    onOpenSegment C D (p 2) ∧ onOpenSegment D A (p 3)

/-- The length of the closed polygonal path `XYZTX`. -/
@[expose] public noncomputable def pathLength (p : Fin 4 → Space3) : ℝ :=
  dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 3) + dist (p 3) (p 0)

/-- The left-hand side of the angle comparison in the official statement:
`∠DAB + ∠BCD`. -/
@[expose] public noncomputable def angleLeft (A B C D : Space3) : ℝ :=
  angleAt A D B + angleAt C B D

/-- The right-hand side of the angle comparison: `∠CDA + ∠ABC`. -/
@[expose] public noncomputable def angleRight (A B C D : Space3) : ℝ :=
  angleAt D C A + angleAt B A C

/-- The angle `α = ∠BAC + ∠CAD + ∠DAB` from part (b). -/
@[expose] public noncomputable def alphaAngle (A B C D : Space3) : ℝ :=
  angleAt A B C + angleAt A C D + angleAt A D B

/-- Complete statement of IMO 1971 Problem 4.

For every tetrahedron whose four faces are acute:

(a) if `∠DAB + ∠BCD ≠ ∠CDA + ∠ABC`, there is no admissible path whose length
is at most the length of every admissible path;

(b) if `∠DAB + ∠BCD = ∠CDA + ∠ABC`, the number
`L = 2 · AC · sin(α/2)` is a lower bound for every admissible path length,
and infinitely many admissible paths have length exactly `L`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Space3,
    acuteTetrahedron A B C D →
      (angleLeft A B C D ≠ angleRight A B C D →
        ¬ ∃ p : Fin 4 → Space3,
          validPath A B C D p ∧
            ∀ q : Fin 4 → Space3, validPath A B C D q →
              pathLength p ≤ pathLength q) ∧
        (angleLeft A B C D = angleRight A B C D →
          let L : ℝ := 2 * dist A C * Real.sin (alphaAngle A B C D / 2)
          (∀ p : Fin 4 → Space3, validPath A B C D p → L ≤ pathLength p) ∧
            Set.Infinite {p : Fin 4 → Space3 |
              validPath A B C D p ∧ pathLength p = L})

private lemma dot_eq_inner (u v : Space3) : dot u v = inner ℝ u v := by
  simp [dot, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma dot_self_eq_norm_sq (u : Space3) : dot u u = ‖u‖ ^ 2 := by
  rw [dot_eq_inner, real_inner_self_eq_norm_sq]

private lemma dot_comm (u v : Space3) : dot u v = dot v u := by
  simp [dot, mul_comm]

private lemma acuteFace_swap23 {P Q R : Space3} (h : acuteFace P Q R) : acuteFace P R Q :=
  ⟨by rw [dot_comm]; exact h.1, h.2.2, h.2.1⟩

private lemma acuteFace_rot {P Q R : Space3} (h : acuteFace P Q R) : acuteFace Q R P :=
  ⟨by rw [dot_comm]; exact h.2.1, by rw [dot_comm]; exact h.2.2, h.1⟩

private lemma acuteFace_ne {P Q R : Space3} (h : acuteFace P Q R) :
    P ≠ Q ∧ Q ≠ R ∧ P ≠ R := by
  rcases h with ⟨hP, hQ, hR⟩
  have hPQ : 0 < ‖Q - P‖ ^ 2 := by
    rw [← dot_self_eq_norm_sq]
    have : dot (Q - P) (Q - P) = dot (Q - P) (R - P) + dot (P - Q) (R - Q) := by
      simp [dot]; ring
    linarith
  have hQR : 0 < ‖R - Q‖ ^ 2 := by
    rw [← dot_self_eq_norm_sq]
    have : dot (R - Q) (R - Q) = dot (P - Q) (R - Q) + dot (P - R) (Q - R) := by
      simp [dot]; ring
    linarith
  have hPR : 0 < ‖R - P‖ ^ 2 := by
    rw [← dot_self_eq_norm_sq]
    have : dot (R - P) (R - P) = dot (Q - P) (R - P) + dot (P - R) (Q - R) := by
      simp [dot]; ring
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro heq; subst heq; simp at hPQ
  · intro heq; subst heq; simp at hQR
  · intro heq; subst heq; simp at hPR

private lemma acuteFace_angle_bounds {P Q R : Space3} (h : acuteFace P Q R) :
    0 < angleAt P Q R ∧ angleAt P Q R < Real.pi / 2 := by
  have ⟨hPQ, _, hPR⟩ := acuteFace_ne h
  have hQ_ne : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  have hR_ne : R - P ≠ 0 := sub_ne_zero.mpr hPR.symm
  have hcos : 0 < Real.cos (angleAt P Q R) := by
    rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner]
    exact div_pos h.1 (mul_pos (norm_pos_iff.mpr hQ_ne) (norm_pos_iff.mpr hR_ne))
  have hle : angleAt P Q R ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hge : 0 ≤ angleAt P Q R := InnerProductGeometry.angle_nonneg _ _
  have hlt_pi2 : angleAt P Q R < Real.pi / 2 := by
    by_contra hge_pi2
    push Not at hge_pi2
    have hcos_le : Real.cos (angleAt P Q R) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge_pi2 (by linarith)
    linarith
  have hpos : 0 < angleAt P Q R := by
    refine lt_of_le_of_ne hge ?_
    intro h0
    have hcos1 : Real.cos (angleAt P Q R) = 1 := by rw [← h0, Real.cos_zero]
    rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner] at hcos1
    have hmul_pos : 0 < ‖Q - P‖ * ‖R - P‖ :=
      mul_pos (norm_pos_iff.mpr hQ_ne) (norm_pos_iff.mpr hR_ne)
    have hdot_eq : dot (Q - P) (R - P) = ‖Q - P‖ * ‖R - P‖ :=
      (div_eq_one_iff_eq hmul_pos.ne').mp hcos1
    have hnorm0 : ‖‖R - P‖ • (Q - P) - ‖Q - P‖ • (R - P)‖ ^ 2 = 0 := by
      rw [← dot_self_eq_norm_sq]
      have hexp : dot (‖R - P‖ • (Q - P) - ‖Q - P‖ • (R - P))
          (‖R - P‖ • (Q - P) - ‖Q - P‖ • (R - P)) =
          ‖R - P‖ ^ 2 * dot (Q - P) (Q - P) - 2 * ‖R - P‖ * ‖Q - P‖ * dot (Q - P) (R - P)
          + ‖Q - P‖ ^ 2 * dot (R - P) (R - P) := by
        simp [dot]; ring
      rw [hexp, dot_self_eq_norm_sq, dot_self_eq_norm_sq, hdot_eq]
      ring
    have hvec : ‖R - P‖ • (Q - P) = ‖Q - P‖ • (R - P) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
    set c : ℝ := ‖Q - P‖ / ‖R - P‖
    have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hQ_ne) (norm_pos_iff.mpr hR_ne)
    have hQP_eq : Q - P = c • (R - P) := by
      have hr : ‖R - P‖ ≠ 0 := norm_ne_zero_iff.mpr hR_ne
      calc Q - P = (‖R - P‖⁻¹ * ‖R - P‖) • (Q - P) := by rw [inv_mul_cancel₀ hr, one_smul]
        _ = ‖R - P‖⁻¹ • (‖R - P‖ • (Q - P)) := by rw [smul_smul]
        _ = ‖R - P‖⁻¹ • (‖Q - P‖ • (R - P)) := by rw [hvec]
        _ = c • (R - P) := by rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    rcases le_or_gt c 1 with hc1 | hc1
    · have hRQ : R - Q = (1 - c) • (R - P) := by
        calc R - Q = (R - P) - (Q - P) := by abel
          _ = (R - P) - c • (R - P) := by rw [hQP_eq]
          _ = (1 - c) • (R - P) := by rw [sub_smul, one_smul]
      have hPQ' : P - Q = (-c) • (R - P) := by
        calc P - Q = -(Q - P) := by abel
          _ = -(c • (R - P)) := by rw [hQP_eq]
          _ = (-c) • (R - P) := by rw [neg_smul]
      have hbad : dot (P - Q) (R - Q) ≤ 0 := by
        rw [hPQ', hRQ]
        have : dot ((-c) • (R - P)) ((1 - c) • (R - P)) = -c * (1 - c) * dot (R - P) (R - P) := by
          simp [dot]; ring
        rw [this, dot_self_eq_norm_sq]
        have hnn : 0 ≤ c * (1 - c) * ‖R - P‖ ^ 2 :=
          mul_nonneg (mul_nonneg hc_pos.le (sub_nonneg.mpr hc1)) (sq_nonneg _)
        linarith
      linarith [h.2.1]
    · have hQR' : Q - R = (c - 1) • (R - P) := by
        calc Q - R = (Q - P) - (R - P) := by abel
          _ = c • (R - P) - (R - P) := by rw [hQP_eq]
          _ = (c - 1) • (R - P) := by rw [sub_smul, one_smul]
      have hPR' : P - R = (-1 : ℝ) • (R - P) := by
        calc P - R = -(R - P) := by abel
          _ = (-1 : ℝ) • (R - P) := by rw [neg_one_smul]
      have hbad : dot (P - R) (Q - R) ≤ 0 := by
        rw [hPR', hQR']
        have : dot ((-1 : ℝ) • (R - P)) ((c - 1) • (R - P)) = -(c - 1) * dot (R - P) (R - P) := by
          simp [dot]; ring
        rw [this, dot_self_eq_norm_sq]
        have hnn : 0 ≤ (c - 1) * ‖R - P‖ ^ 2 :=
          mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg _)
        linarith
      linarith [h.2.2]
  exact ⟨hpos, hlt_pi2⟩

private lemma acuteFace_line_ne_openSegment {P Q R X Y : Space3}
    (h : acuteFace P Q R) (t s : ℝ) (hX : X = (1 - t) • P + t • Q)
    (hs0 : 0 < s) (hY : Y = (1 - s) • Q + s • R) : X ≠ Y := by
  intro heq
  have hdiff : (1 - t) • (P - Q) = s • (R - Q) := by
    have : X - Q = Y - Q := congrArg (· - Q) heq
    rw [hX, hY] at this
    calc (1 - t) • (P - Q) = ((1 - t) • P + t • Q) - Q := by module
      _ = ((1 - s) • Q + s • R) - Q := this
      _ = s • (R - Q) := by module
  have hdot : dot (P - Q) ((1 - t) • (P - Q)) = dot (P - Q) (s • (R - Q)) := by
    rw [hdiff]
  have h1 : (1 - t) * ‖P - Q‖ ^ 2 = s * dot (P - Q) (R - Q) := by
    have hl : dot (P - Q) ((1 - t) • (P - Q)) = (1 - t) * dot (P - Q) (P - Q) := by
      simp [dot]; ring
    have hr : dot (P - Q) (s • (R - Q)) = s * dot (P - Q) (R - Q) := by
      simp [dot]; ring
    rw [hl, hr, dot_self_eq_norm_sq] at hdot
    exact hdot
  have hPQ_ne : P - Q ≠ 0 := sub_ne_zero.mpr (acuteFace_ne h).1
  have hnorm_pos : 0 < ‖P - Q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPQ_ne)
  have h1t_pos : 0 < 1 - t := by
    have hr : 0 < s * dot (P - Q) (R - Q) := mul_pos hs0 h.2.1
    nlinarith
  have hRQ : R - Q = ((1 - t) / s) • (P - Q) := by
    calc R - Q = (s⁻¹ * s) • (R - Q) := by rw [inv_mul_cancel₀ hs0.ne', one_smul]
      _ = s⁻¹ • (s • (R - Q)) := by rw [smul_smul]
      _ = s⁻¹ • ((1 - t) • (P - Q)) := by rw [← hdiff]
      _ = ((1 - t) / s) • (P - Q) := by rw [smul_smul]; ring_nf
  have hang0 : angleAt Q P R = 0 := by
    rw [angleAt, hRQ, InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos h1t_pos hs0),
      InnerProductGeometry.angle_self hPQ_ne]
  have hpos : 0 < angleAt Q P R := (acuteFace_angle_bounds (acuteFace_swap23 (acuteFace_rot h))).1
  linarith

private lemma dist_hasDerivAt {P Q Z : Space3} {t₀ : ℝ}
    (hne : (1 - t₀) • P + t₀ • Q ≠ Z) :
    HasDerivAt (fun t : ℝ => dist ((1 - t) • P + t • Q) Z)
      (inner ℝ (Q - P) (((1 - t₀) • P + t₀ • Q) - Z) /
        ‖((1 - t₀) • P + t₀ • Q) - Z‖) t₀ := by
  set X₀ : Space3 := (1 - t₀) • P + t₀ • Q
  set w : Space3 := X₀ - Z
  set v : Space3 := Q - P
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  set g : ℝ → ℝ := fun t => ‖w‖ ^ 2 + 2 * inner ℝ v w * (t - t₀) + ‖v‖ ^ 2 * (t - t₀) ^ 2
  have hg_eq : ∀ t : ℝ, dist ((1 - t) • P + t • Q) Z = (g t) ^ (1 / 2 : ℝ) := by
    intro t
    rw [dist_eq_norm, ← Real.sqrt_eq_rpow]
    have hdiff : ((1 - t) • P + t • Q) - Z = w + (t - t₀) • v := by
      simp only [w, v, X₀]; module
    have hsq : ‖w + (t - t₀) • v‖ ^ 2 = g t := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm]
      simp only [g]; ring
    rw [hdiff, ← Real.sqrt_sq (norm_nonneg _), hsq]
  have hg_deriv : HasDerivAt g (2 * inner ℝ v w) t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => ‖w‖ ^ 2 + 2 * inner ℝ v w * (t - t₀))
        (2 * inner ℝ v w) t₀ := by
      have := ((hasDerivAt_id t₀).sub_const t₀).const_mul (2 * inner ℝ v w) |>.const_add (‖w‖ ^ 2)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => ‖v‖ ^ 2 * (t - t₀) ^ 2) 0 t₀ := by
      have hsub := (hasDerivAt_id t₀).sub_const t₀
      have hsq' : HasDerivAt (fun t : ℝ => (t - t₀) * (t - t₀)) ((1 : ℝ) * (t₀ - t₀) + (t₀ - t₀) * 1) t₀ :=
        hsub.mul hsub
      have hmul := hsq'.const_mul (‖v‖ ^ 2)
      simp only [sub_self, mul_zero, zero_mul, add_zero] at hmul
      simpa only [sq] using hmul
    simpa only [g, add_zero] using h1.fun_add h2
  have hg0 : g t₀ = ‖w‖ ^ 2 := by simp [g]
  have hrpow : HasDerivAt (fun x : ℝ => x ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (‖w‖ ^ 2) ^ ((1 / 2 : ℝ) - 1)) (g t₀) := by
    rw [hg0]
    exact Real.hasDerivAt_rpow_const (Or.inl (sq_pos_of_pos hw_pos).ne')
  have hcomp := hrpow.comp t₀ hg_deriv
  have hval : (1 / 2 : ℝ) * (‖w‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) * (2 * inner ℝ v w) =
      inner ℝ v w / ‖w‖ := by
    have hpow : (‖w‖ ^ 2) ^ ((1 / 2 : ℝ) - 1) = ‖w‖⁻¹ := by
      have : (1 / 2 : ℝ) - 1 = (-1 / 2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le]
      norm_num
      exact Real.rpow_neg_one ‖w‖
    rw [hpow]
    ring
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)

private lemma local_min_angle_eq {P Q Y T : Space3} {t₀ : ℝ}
    (ht0 : 0 < t₀) (ht1 : t₀ < 1) (hPQ : P ≠ Q)
    (hmin : ∀ t : ℝ, 0 < t → t < 1 →
      dist ((1 - t₀) • P + t₀ • Q) Y + dist ((1 - t₀) • P + t₀ • Q) T ≤
        dist ((1 - t) • P + t • Q) Y + dist ((1 - t) • P + t • Q) T)
    (hY : (1 - t₀) • P + t₀ • Q ≠ Y) (hT : (1 - t₀) • P + t₀ • Q ≠ T) :
    angleAt ((1 - t₀) • P + t₀ • Q) P T = angleAt ((1 - t₀) • P + t₀ • Q) Q Y := by
  set X₀ : Space3 := (1 - t₀) • P + t₀ • Q
  have hloc : IsLocalMin (fun t : ℝ => dist ((1 - t) • P + t • Q) Y + dist ((1 - t) • P + t • Q) T) t₀ := by
    refine Filter.Eventually.mono (Ioo_mem_nhds ht0 ht1) ?_
    intro t ht
    exact hmin t ht.1 ht.2
  have hderiv := (dist_hasDerivAt hY).add (dist_hasDerivAt hT)
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  have hPQ_ne : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  have hPQ_pos : 0 < ‖Q - P‖ := norm_pos_iff.mpr hPQ_ne
  have hcos_eq : Real.cos (InnerProductGeometry.angle (Q - P) (Y - X₀)) =
      Real.cos (InnerProductGeometry.angle (P - Q) (T - X₀)) := by
    rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
    have h1 : inner ℝ (Q - P) (Y - X₀) = - inner ℝ (Q - P) (X₀ - Y) := by
      rw [← neg_sub X₀ Y, inner_neg_right]
    have h2 : inner ℝ (P - Q) (T - X₀) = inner ℝ (Q - P) (X₀ - T) := by
      rw [← neg_sub Q P, ← neg_sub X₀ T, inner_neg_neg]
    have hn1 : ‖Y - X₀‖ = ‖X₀ - Y‖ := norm_sub_rev Y X₀
    have hn2 : ‖T - X₀‖ = ‖X₀ - T‖ := norm_sub_rev T X₀
    have hn3 : ‖P - Q‖ = ‖Q - P‖ := norm_sub_rev P Q
    rw [h1, h2, hn1, hn2, hn3]
    have hzero' : inner ℝ (Q - P) (X₀ - Y) / ‖X₀ - Y‖ = - (inner ℝ (Q - P) (X₀ - T) / ‖X₀ - T‖) := by
      linarith
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
    simp only [neg_div]
    rw [hzero']
    ring
  have hang_eq : InnerProductGeometry.angle (Q - P) (Y - X₀) =
      InnerProductGeometry.angle (P - Q) (T - X₀) :=
    Real.strictAntiOn_cos.injOn
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
      hcos_eq
  have hQX : Q - X₀ = (1 - t₀) • (Q - P) := by simp only [X₀]; module
  have hPX : P - X₀ = t₀ • (P - Q) := by simp only [X₀]; module
  rw [angleAt, angleAt, hPX, hQX,
    InnerProductGeometry.angle_smul_left_of_pos _ _ ht0,
    InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr ht1),
    hang_eq]

private lemma angleAt_comm (V X Y : Space3) : angleAt V X Y = angleAt V Y X :=
  InnerProductGeometry.angle_comm _ _

private lemma part_a (A B C D : Space3) (h : acuteTetrahedron A B C D)
    (hne : angleLeft A B C D ≠ angleRight A B C D) :
    ¬ ∃ p : Fin 4 → Space3,
      validPath A B C D p ∧
        ∀ q : Fin 4 → Space3, validPath A B C D q →
          pathLength p ≤ pathLength q := by
  rintro ⟨p, hp_valid, hp_min⟩
  rcases hp_valid with ⟨⟨t₀, ht00, ht01, hX⟩, ⟨t₁, ht10, ht11, hY⟩,
    ⟨t₂, ht20, ht21, hZ⟩, ⟨t₃, ht30, ht31, hT⟩⟩
  have hAB : A ≠ B := (acuteFace_ne h.1).1
  have hBC : B ≠ C := (acuteFace_ne h.1).2.1
  have hCD : C ≠ D := (acuteFace_ne h.2.2.1).2.1
  have hDA : D ≠ A := (acuteFace_ne h.2.1).2.2.symm
  have hXY : p 0 ≠ p 1 := acuteFace_line_ne_openSegment h.1 t₀ t₁ hX ht10 hY
  have hYZ : p 1 ≠ p 2 := acuteFace_line_ne_openSegment h.2.2.2.1 t₁ t₂ hY ht20 hZ
  have hZT : p 2 ≠ p 3 := acuteFace_line_ne_openSegment (acuteFace_rot h.2.2.1) t₂ t₃ hZ ht30 hT
  have hTX : p 3 ≠ p 0 :=
    acuteFace_line_ne_openSegment (acuteFace_rot (acuteFace_rot h.2.1)) t₃ t₀ hT ht00 hX
  have hAXT : angleAt (p 0) A (p 3) = angleAt (p 0) B (p 1) := by
    rw [hX]
    refine local_min_angle_eq ht00 ht01 hAB ?_ (by rw [← hX]; exact hXY) (by rw [← hX]; exact hTX.symm)
    intro t ht0 ht1
    let q : Fin 4 → Space3 := fun i => if i = 0 then (1 - t) • A + t • B else p i
    have hq_valid : validPath A B C D q :=
      ⟨⟨t, ht0, ht1, rfl⟩, ⟨t₁, ht10, ht11, hY⟩, ⟨t₂, ht20, ht21, hZ⟩, ⟨t₃, ht30, ht31, hT⟩⟩
    have hle := hp_min q hq_valid
    simp only [pathLength, q] at hle
    norm_num at hle
    rw [dist_comm (p 3) (p 0), dist_comm (p 3) ((1 - t) • A + t • B)] at hle
    rw [← hX]
    linarith
  have hBYX : angleAt (p 1) B (p 0) = angleAt (p 1) C (p 2) := by
    rw [hY]
    refine local_min_angle_eq ht10 ht11 hBC ?_ (by rw [← hY]; exact hYZ) (by rw [← hY]; exact hXY.symm)
    intro t ht0 ht1
    let q : Fin 4 → Space3 := fun i => if i = 1 then (1 - t) • B + t • C else p i
    have hq_valid : validPath A B C D q :=
      ⟨⟨t₀, ht00, ht01, hX⟩, ⟨t, ht0, ht1, rfl⟩, ⟨t₂, ht20, ht21, hZ⟩, ⟨t₃, ht30, ht31, hT⟩⟩
    have hle := hp_min q hq_valid
    simp only [pathLength, q] at hle
    norm_num at hle
    rw [dist_comm (p 0) (p 1), dist_comm (p 0) ((1 - t) • B + t • C)] at hle
    rw [← hY]
    linarith
  have hCZY : angleAt (p 2) C (p 1) = angleAt (p 2) D (p 3) := by
    rw [hZ]
    refine local_min_angle_eq ht20 ht21 hCD ?_ (by rw [← hZ]; exact hZT) (by rw [← hZ]; exact hYZ.symm)
    intro t ht0 ht1
    let q : Fin 4 → Space3 := fun i => if i = 2 then (1 - t) • C + t • D else p i
    have hq_valid : validPath A B C D q :=
      ⟨⟨t₀, ht00, ht01, hX⟩, ⟨t₁, ht10, ht11, hY⟩, ⟨t, ht0, ht1, rfl⟩, ⟨t₃, ht30, ht31, hT⟩⟩
    have hle := hp_min q hq_valid
    simp only [pathLength, q] at hle
    norm_num at hle
    rw [dist_comm (p 1) (p 2), dist_comm (p 1) ((1 - t) • C + t • D)] at hle
    rw [← hZ]
    linarith
  have hDTZ : angleAt (p 3) D (p 2) = angleAt (p 3) A (p 0) := by
    rw [hT]
    refine local_min_angle_eq ht30 ht31 hDA ?_ (by rw [← hT]; exact hTX) (by rw [← hT]; exact hZT.symm)
    intro t ht0 ht1
    let q : Fin 4 → Space3 := fun i => if i = 3 then (1 - t) • D + t • A else p i
    have hq_valid : validPath A B C D q :=
      ⟨⟨t₀, ht00, ht01, hX⟩, ⟨t₁, ht10, ht11, hY⟩, ⟨t₂, ht20, ht21, hZ⟩, ⟨t, ht0, ht1, rfl⟩⟩
    have hle := hp_min q hq_valid
    simp only [pathLength, q] at hle
    norm_num at hle
    rw [dist_comm (p 2) (p 3), dist_comm (p 2) ((1 - t) • D + t • A)] at hle
    rw [← hT]
    linarith
  have hX_ne_A : p 0 ≠ A := by
    intro heq
    have : p 0 - A = t₀ • (B - A) := by rw [hX]; module
    rw [heq, sub_self] at this
    rcases smul_eq_zero.mp this.symm with h0 | h0
    · linarith
    · exact hAB (sub_eq_zero.mp h0).symm
  have hY_ne_B : p 1 ≠ B := by
    intro heq
    have : p 1 - B = t₁ • (C - B) := by rw [hY]; module
    rw [heq, sub_self] at this
    rcases smul_eq_zero.mp this.symm with h0 | h0
    · linarith
    · exact hBC (sub_eq_zero.mp h0).symm
  have hZ_ne_C : p 2 ≠ C := by
    intro heq
    have : p 2 - C = t₂ • (D - C) := by rw [hZ]; module
    rw [heq, sub_self] at this
    rcases smul_eq_zero.mp this.symm with h0 | h0
    · linarith
    · exact hCD (sub_eq_zero.mp h0).symm
  have hT_ne_D : p 3 ≠ D := by
    intro heq
    have : p 3 - D = t₃ • (A - D) := by rw [hT]; module
    rw [heq, sub_self] at this
    rcases smul_eq_zero.mp this.symm with h0 | h0
    · linarith
    · exact hDA (sub_eq_zero.mp h0).symm
  have hsum1 : angleAt (p 0) A (p 3) + angleAt (p 3) (p 0) A + angleAt A (p 3) (p 0) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p 3) hX_ne_A
  have hsum2 : angleAt (p 1) B (p 0) + angleAt (p 0) (p 1) B + angleAt B (p 0) (p 1) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p 0) hY_ne_B
  have hsum3 : angleAt (p 2) C (p 1) + angleAt (p 1) (p 2) C + angleAt C (p 1) (p 2) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p 1) hZ_ne_C
  have hsum4 : angleAt (p 3) D (p 2) + angleAt (p 2) (p 3) D + angleAt D (p 2) (p 3) = Real.pi :=
    EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p 2) hT_ne_D
  have hA_eq : angleAt A (p 3) (p 0) = angleAt A D B := by
    have h1 : p 3 - A = (1 - t₃) • (D - A) := by rw [hT]; module
    have h2 : p 0 - A = t₀ • (B - A) := by rw [hX]; module
    rw [angleAt, angleAt, h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr ht31),
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht00]
  have hB_eq : angleAt B (p 0) (p 1) = angleAt B A C := by
    have h1 : p 0 - B = (1 - t₀) • (A - B) := by rw [hX]; module
    have h2 : p 1 - B = t₁ • (C - B) := by rw [hY]; module
    rw [angleAt, angleAt, h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr ht01),
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht10]
  have hC_eq : angleAt C (p 1) (p 2) = angleAt C B D := by
    have h1 : p 1 - C = (1 - t₁) • (B - C) := by rw [hY]; module
    have h2 : p 2 - C = t₂ • (D - C) := by rw [hZ]; module
    rw [angleAt, angleAt, h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr ht11),
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht20]
  have hD_eq : angleAt D (p 2) (p 3) = angleAt D C A := by
    have h1 : p 2 - D = (1 - t₂) • (C - D) := by rw [hZ]; module
    have h2 : p 3 - D = t₃ • (A - D) := by rw [hT]; module
    rw [angleAt, angleAt, h1, h2,
      InnerProductGeometry.angle_smul_left_of_pos _ _ (sub_pos.mpr ht21),
      InnerProductGeometry.angle_smul_right_of_pos _ _ ht30]
  rw [hA_eq] at hsum1
  rw [hB_eq] at hsum2
  rw [hC_eq] at hsum3
  rw [hD_eq] at hsum4
  rw [angleAt_comm (p 0) (p 1) B] at hsum2
  rw [angleAt_comm (p 1) (p 2) C] at hsum3
  rw [angleAt_comm (p 2) (p 3) D] at hsum4
  rw [angleAt_comm (p 3) (p 0) A] at hsum1
  apply hne
  simp only [angleLeft, angleRight]
  linarith

private lemma det3_gram_sq (u v w : Space3) :
    (det3 u v w) ^ 2 =
      dot u u * dot v v * dot w w + 2 * dot u v * dot v w * dot u w -
        dot u u * (dot v w) ^ 2 - dot v v * (dot u w) ^ 2 - dot w w * (dot u v) ^ 2 := by
  simp only [det3, dot]
  ring

private lemma det3_smul_left (c : ℝ) (u v w : Space3) :
    det3 (c • u) v w = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_smul_mid (c : ℝ) (u v w : Space3) :
    det3 u (c • v) w = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma det3_smul_right (c : ℝ) (u v w : Space3) :
    det3 u v (c • w) = c * det3 u v w := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma trihedral_ineq (A B C D : Space3) (h : acuteTetrahedron A B C D) :
    angleAt A B C < angleAt A C D + angleAt A D B ∧
      angleAt A C D < angleAt A B C + angleAt A D B ∧
      angleAt A D B < angleAt A B C + angleAt A C D := by
  have hAB : B - A ≠ 0 := sub_ne_zero.mpr (acuteFace_ne h.1).1.symm
  have hAC : C - A ≠ 0 := sub_ne_zero.mpr (acuteFace_ne h.1).2.2.symm
  have hAD : D - A ≠ 0 := sub_ne_zero.mpr (acuteFace_ne h.2.1).2.2.symm
  set u : Space3 := ‖B - A‖⁻¹ • (B - A)
  set v : Space3 := ‖C - A‖⁻¹ • (C - A)
  set w : Space3 := ‖D - A‖⁻¹ • (D - A)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAB)]
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAC)]
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hAD)]
  have huu : dot u u = 1 := by rw [dot_self_eq_norm_sq, hu_norm, one_pow]
  have hvv : dot v v = 1 := by rw [dot_self_eq_norm_sq, hv_norm, one_pow]
  have hww : dot w w = 1 := by rw [dot_self_eq_norm_sq, hw_norm, one_pow]
  have huv : dot u v = Real.cos (angleAt A B C) := by
    rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner]
    have h1 : dot u v = (‖B - A‖⁻¹ * ‖C - A‖⁻¹) * dot (B - A) (C - A) := by
      simp only [u, v, dot, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1]
    ring
  have hvw : dot v w = Real.cos (angleAt A C D) := by
    rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner]
    have h1 : dot v w = (‖C - A‖⁻¹ * ‖D - A‖⁻¹) * dot (C - A) (D - A) := by
      simp only [v, w, dot, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1]
    ring
  have huw : dot u w = Real.cos (angleAt A D B) := by
    rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner]
    have h1 : dot u w = (‖B - A‖⁻¹ * ‖D - A‖⁻¹) * dot (B - A) (D - A) := by
      simp only [u, w, dot, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h1]
    rw [dot_comm (D - A) (B - A)]
    ring
  have hdet_ne : det3 u v w ≠ 0 := by
    simp only [u, v, w, det3_smul_left, det3_smul_mid, det3_smul_right]
    apply mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hAD))
    apply mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hAC))
    apply mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hAB))
    exact h.2.2.2.2
  have hgram : 0 < (det3 u v w) ^ 2 := sq_pos_iff.mpr hdet_ne
  rw [det3_gram_sq, huu, hvv, hww, huv, hvw, huw] at hgram
  set α₁ := angleAt A B C
  set α₃ := angleAt A C D
  set α₄ := angleAt A D B
  have hα₁ := acuteFace_angle_bounds h.1
  have hα₃ := acuteFace_angle_bounds h.2.2.1
  have hα₄ : 0 < angleAt A D B ∧ angleAt A D B < Real.pi / 2 := by
    simpa only [angleAt_comm A D B] using acuteFace_angle_bounds h.2.1
  have hs1 : 0 < Real.sin α₁ := Real.sin_pos_of_pos_of_lt_pi hα₁.1 (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sin α₃ := Real.sin_pos_of_pos_of_lt_pi hα₃.1 (by linarith [Real.pi_pos])
  have hsq_lt : (Real.cos α₄ - Real.cos α₁ * Real.cos α₃) ^ 2 < (Real.sin α₁ * Real.sin α₃) ^ 2 := by
    have hs1sq : Real.sin α₁ ^ 2 = 1 - Real.cos α₁ ^ 2 := Real.sin_sq α₁
    have hs3sq : Real.sin α₃ ^ 2 = 1 - Real.cos α₃ ^ 2 := Real.sin_sq α₃
    nlinarith
  have habs : |Real.cos α₄ - Real.cos α₁ * Real.cos α₃| < Real.sin α₁ * Real.sin α₃ := by
    have hlt := sq_lt_sq.mp hsq_lt
    rwa [abs_of_pos (mul_pos hs1 hs3)] at hlt
  have hlow : Real.cos (α₁ + α₃) < Real.cos α₄ := by
    rw [Real.cos_add]
    linarith [(abs_lt.mp habs).1]
  have hhigh : Real.cos α₄ < Real.cos |α₁ - α₃| := by
    rw [Real.cos_abs, Real.cos_sub]
    linarith [(abs_lt.mp habs).2]
  have h_a4_lt : α₄ < α₁ + α₃ :=
    (Real.strictAntiOn_cos.lt_iff_gt
      ⟨by linarith [hα₁.1, hα₃.1], by linarith [hα₁.2, hα₃.2]⟩
      ⟨hα₄.1.le, by linarith [Real.pi_pos]⟩).mp hlow
  have h_abs_lt : |α₁ - α₃| < α₄ :=
    (Real.strictAntiOn_cos.lt_iff_gt
      ⟨hα₄.1.le, by linarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hα₁.1, hα₃.2], by linarith [hα₁.2, hα₃.1]⟩⟩).mp hhigh
  rcases abs_lt.mp h_abs_lt with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith, h_a4_lt⟩

private lemma dist_seg_eq_complex {P Q R : Space3} {p q r : ℂ}
    (hpq : ‖q - p‖ = dist P Q) (hpr : ‖r - p‖ = dist P R)
    (hdot : (q - p).re * (r - p).re + (q - p).im * (r - p).im = dot (Q - P) (R - P))
    (t s : ℝ) :
    dist ((1 - t) • P + t • Q) ((1 - s) • P + s • R) =
      dist ((1 - (t : ℂ)) * p + (t : ℂ) * q) ((1 - (s : ℂ)) * p + (s : ℂ) * r) := by
  have h1 : 0 ≤ dist ((1 - t) • P + t • Q) ((1 - s) • P + s • R) := dist_nonneg
  have h2 : 0 ≤ dist ((1 - (t : ℂ)) * p + (t : ℂ) * q) ((1 - (s : ℂ)) * p + (s : ℂ) * r) :=
    dist_nonneg
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
  congr 1
  have hsp : ((1 - t) • P + t • Q) - ((1 - s) • P + s • R) = t • (Q - P) - s • (R - P) := by
    module
  have hcp : ((1 - (t : ℂ)) * p + (t : ℂ) * q) - ((1 - (s : ℂ)) * p + (s : ℂ) * r) =
      (t : ℂ) * (q - p) - (s : ℂ) * (r - p) := by
    ring
  rw [dist_eq_norm, hsp, ← dot_self_eq_norm_sq, dist_eq_norm, hcp]
  have hsp_sq : dot (t • (Q - P) - s • (R - P)) (t • (Q - P) - s • (R - P)) =
      t ^ 2 * (dist P Q) ^ 2 - 2 * t * s * dot (Q - P) (R - P) + s ^ 2 * (dist P R) ^ 2 := by
    rw [dist_eq_norm P Q, dist_eq_norm P R, norm_sub_rev P Q, norm_sub_rev P R,
      ← dot_self_eq_norm_sq (Q - P), ← dot_self_eq_norm_sq (R - P)]
    simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hcp_sq : ‖(t : ℂ) * (q - p) - (s : ℂ) * (r - p)‖ ^ 2 =
      t ^ 2 * ‖q - p‖ ^ 2 - 2 * t * s * ((q - p).re * (r - p).re + (q - p).im * (r - p).im) +
        s ^ 2 * ‖r - p‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring
  rw [hsp_sq, hcp_sq, hpq, hpr, hdot]

private lemma complex_exp_dot (r₁ r₂ θ₁ θ₂ : ℝ) :
    ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)).re *
        ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)).re +
      ((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)).im *
        ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)).im =
      r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  rw [Real.cos_sub]
  ring

private lemma dot_sub_triangle (P Q R : Space3) :
    dot (P - Q) (R - Q) = dist P Q ^ 2 - dot (Q - P) (R - P) := by
  rw [dist_eq_norm P Q, norm_sub_rev P Q, ← dot_self_eq_norm_sq (Q - P)]
  simp only [dot, PiLp.sub_apply]
  ring

private lemma dot_eq_dist_mul_cos {P Q R : Space3} (hPQ : P ≠ Q) (hPR : P ≠ R) :
    dot (Q - P) (R - P) = dist P Q * dist P R * Real.cos (angleAt P Q R) := by
  rw [angleAt, InnerProductGeometry.cos_angle, ← dot_eq_inner, dist_eq_norm P Q, dist_eq_norm P R,
    norm_sub_rev P Q, norm_sub_rev P R]
  have hQ : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPQ.symm)
  have hR : ‖R - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hPR.symm)
  field_simp

private lemma dist_sq_law_of_cosines (P Q R : Space3) :
    dist Q R ^ 2 = dist P Q ^ 2 - 2 * dot (Q - P) (R - P) + dist P R ^ 2 := by
  rw [dist_eq_norm Q R, dist_eq_norm P Q, dist_eq_norm P R, norm_sub_rev Q R, norm_sub_rev P Q,
    norm_sub_rev P R, ← dot_self_eq_norm_sq (R - Q), ← dot_self_eq_norm_sq (Q - P),
    ← dot_self_eq_norm_sq (R - P)]
  simp only [dot, PiLp.sub_apply]
  ring

private lemma sin_law_from_acute {P Q R : Space3} (h : acuteFace P Q R) :
    dist P R * Real.sin (angleAt P Q R) = dist Q R * Real.sin (angleAt Q P R) := by
  have ⟨hPQ, hQR, hPR⟩ := acuteFace_ne h
  have h1 := acuteFace_angle_bounds h
  have h2 := acuteFace_angle_bounds (acuteFace_swap23 (acuteFace_rot h))
  have hs1 : 0 < Real.sin (angleAt P Q R) :=
    Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (angleAt Q P R) :=
    Real.sin_pos_of_pos_of_lt_pi h2.1 (by linarith [Real.pi_pos])
  have hPQ_pos : 0 < dist P Q := dist_pos.mpr hPQ
  have hPR_pos : 0 < dist P R := dist_pos.mpr hPR
  have hQR_pos : 0 < dist Q R := dist_pos.mpr hQR
  have hcos_rel : dist Q R * Real.cos (angleAt Q P R) =
      dist P Q - dist P R * Real.cos (angleAt P Q R) := by
    have hre := dot_sub_triangle P Q R
    rw [dot_eq_dist_mul_cos hPQ.symm hQR, dot_eq_dist_mul_cos hPQ hPR, dist_comm Q P] at hre
    nlinarith
  have hsq_loc : dist Q R ^ 2 =
      dist P Q ^ 2 - 2 * (dist P Q * dist P R * Real.cos (angleAt P Q R)) + dist P R ^ 2 := by
    rw [dist_sq_law_of_cosines P Q R, dot_eq_dist_mul_cos hPQ hPR]
  have hsq_im : (dist P R * Real.sin (angleAt P Q R)) ^ 2 =
      (dist Q R * Real.sin (angleAt Q P R)) ^ 2 := by
    have hs1sq := Real.sin_sq_add_cos_sq (angleAt P Q R)
    have hs2sq := Real.sin_sq_add_cos_sq (angleAt Q P R)
    have h_a : (dist P R * Real.sin (angleAt P Q R)) ^ 2 =
        dist P R ^ 2 - (dist P R * Real.cos (angleAt P Q R)) ^ 2 := by
      nlinarith [sq_nonneg (dist P R)]
    have h_b : (dist Q R * Real.sin (angleAt Q P R)) ^ 2 =
        dist Q R ^ 2 - (dist Q R * Real.cos (angleAt Q P R)) ^ 2 := by
      nlinarith [sq_nonneg (dist Q R)]
    rw [h_a, h_b, hsq_loc, hcos_rel]
    ring
  exact (sq_eq_sq₀ (mul_pos hPR_pos hs1).le (mul_pos hQR_pos hs2).le).mp hsq_im

private lemma complex_exp_norm (r : ℝ) (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

set_option maxHeartbeats 400000 in
private lemma part_b (A B C D : Space3) (h : acuteTetrahedron A B C D)
    (heq : angleLeft A B C D = angleRight A B C D) :
    let L : ℝ := 2 * dist A C * Real.sin (alphaAngle A B C D / 2)
    (∀ p : Fin 4 → Space3, validPath A B C D p → L ≤ pathLength p) ∧
      Set.Infinite {p : Fin 4 → Space3 | validPath A B C D p ∧ pathLength p = L} := by
  intro L
  set α₁ := angleAt A B C
  set α₃ := angleAt A C D
  set α₄ := angleAt A D B
  set β₁ := angleAt B A C
  set γ₂ := angleAt C B D
  set δ₃ := angleAt D C A
  have hα₁ := acuteFace_angle_bounds h.1
  have hα₃ := acuteFace_angle_bounds h.2.2.1
  have hα₄ : 0 < α₄ ∧ α₄ < Real.pi / 2 := by
    simpa only [α₄, angleAt_comm A D B] using acuteFace_angle_bounds h.2.1
  have hβ₁ : 0 < β₁ ∧ β₁ < Real.pi / 2 := by
    simpa only [β₁, angleAt_comm B A C] using acuteFace_angle_bounds (acuteFace_rot h.1)
  have hγ₂ : 0 < γ₂ ∧ γ₂ < Real.pi / 2 := by
    simpa only [γ₂, angleAt_comm C B D] using acuteFace_angle_bounds (acuteFace_rot h.2.2.2.1)
  have hδ₃ : 0 < δ₃ ∧ δ₃ < Real.pi / 2 := by
    simpa only [δ₃, angleAt_comm D C A] using
      acuteFace_angle_bounds (acuteFace_rot (acuteFace_rot h.2.2.1))
  have htri := trihedral_ineq A B C D h
  have hsigma : α₄ + γ₂ = δ₃ + β₁ := by
    simpa only [angleLeft, angleRight] using heq
  have hAB_pos : 0 < dist A B := dist_pos.mpr (acuteFace_ne h.1).1
  have hBC_pos : 0 < dist B C := dist_pos.mpr (acuteFace_ne h.1).2.1
  have hAC_pos : 0 < dist A C := dist_pos.mpr (acuteFace_ne h.1).2.2
  have hAD_pos : 0 < dist A D := dist_pos.mpr (acuteFace_ne h.2.1).2.2
  have hCD_pos : 0 < dist C D := dist_pos.mpr (acuteFace_ne h.2.2.1).2.1
  set A₀ : ℂ := 0
  set B₀ : ℂ := (dist A B : ℂ)
  set C₀ : ℂ := (dist A C : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)
  set D' : ℂ := C₀ + (dist C D : ℂ) * Complex.exp (((γ₂ - β₁ : ℝ) : ℂ) * Complex.I)
  set D'' : ℂ := (dist A D : ℂ) * Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I)
  set C' : ℂ := (dist A C : ℂ) * Complex.exp (((-(α₄ + α₃) : ℝ) : ℂ) * Complex.I)
  have hC0B0 : C₀ - B₀ = (dist B C : ℂ) * Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) := by
    have hcos_b1 : dist B C * Real.cos β₁ = dist A B - dist A C * Real.cos α₁ := by
      have hre := dot_sub_triangle A B C
      rw [dot_eq_dist_mul_cos (acuteFace_ne h.1).1.symm (acuteFace_ne h.1).2.1,
        dot_eq_dist_mul_cos (acuteFace_ne h.1).1 (acuteFace_ne h.1).2.2, dist_comm B A] at hre
      nlinarith
    have him : dist A C * Real.sin α₁ = dist B C * Real.sin β₁ := sin_law_from_acute h.1
    apply Complex.ext
    · simp only [C₀, B₀, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
      rw [Real.cos_pi_sub]
      linarith
    · simp only [C₀, B₀, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
      rw [Real.sin_pi_sub]
      linarith
  have hD''C' : D'' - C' = (dist C D : ℂ) * Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
    have hcos_d3 : dist C D * Real.cos δ₃ = dist A D - dist A C * Real.cos α₃ := by
      have hre := dot_sub_triangle A D C
      rw [dot_eq_dist_mul_cos (acuteFace_ne h.2.1).2.2.symm (acuteFace_ne h.2.2.1).2.1.symm,
        dot_eq_dist_mul_cos (acuteFace_ne h.2.1).2.2 (acuteFace_ne h.1).2.2,
        dist_comm D A, dist_comm D C] at hre
      have hda_eq : angleAt D A C = δ₃ := angleAt_comm D A C
      have had_eq : angleAt A D C = α₃ := angleAt_comm A D C
      rw [hda_eq, had_eq] at hre
      nlinarith
    have him : dist A C * Real.sin α₃ = dist C D * Real.sin δ₃ := by
      have hs := sin_law_from_acute (acuteFace_swap23 h.2.2.1)
      have had_eq : angleAt A D C = α₃ := angleAt_comm A D C
      have hda_eq : angleAt D A C = δ₃ := angleAt_comm D A C
      rw [had_eq, hda_eq, dist_comm D C] at hs
      exact hs
    have hw : (dist A D : ℂ) - (dist A C : ℂ) * Complex.exp (((-α₃ : ℝ) : ℂ) * Complex.I) =
        (dist C D : ℂ) * Complex.exp ((δ₃ : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
        rw [Real.cos_neg]
        linarith
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [Real.sin_neg]
        linarith
    calc D'' - C'
        = Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) *
            ((dist A D : ℂ) - (dist A C : ℂ) * Complex.exp (((-α₃ : ℝ) : ℂ) * Complex.I)) := by
          simp only [D'', C']
          have hexp : Complex.exp (((-(α₄ + α₃) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((-α₃ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; ring
      _ = Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) *
            ((dist C D : ℂ) * Complex.exp ((δ₃ : ℂ) * Complex.I)) := by rw [hw]
      _ = (dist C D : ℂ) * Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
          have hexp : Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) * Complex.exp ((δ₃ : ℂ) * Complex.I) =
              Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [mul_left_comm, hexp]
  have hpara : D' - C₀ = D'' - C' := by
    have hg : γ₂ - β₁ = δ₃ - α₄ := by linarith
    rw [hD''C']
    simp only [D', add_sub_cancel_left, hg]
  have hC_dist : dist C' C₀ = L := by
    have hα_pos : 0 < alphaAngle A B C D := by
      simp only [alphaAngle]; linarith [hα₁.1, hα₃.1, hα₄.1]
    have hα_lt : alphaAngle A B C D < 2 * Real.pi := by
      simp only [alphaAngle]; linarith [hα₁.2, hα₃.2, hα₄.2]
    have hsin_pos : 0 < Real.sin (alphaAngle A B C D / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hdiff : C' - C₀ = (dist A C : ℂ) *
        Complex.exp ((((α₁ - α₃ - α₄) / 2 : ℝ) : ℂ) * Complex.I) *
        (- (2 : ℂ) * Complex.I * (Real.sin (alphaAngle A B C D / 2) : ℂ)) := by
      simp only [C', C₀, alphaAngle]
      have h1 : Complex.exp (((-(α₄ + α₃) : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((((α₁ - α₃ - α₄) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-((α₁ + α₃ + α₄) / 2 : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((α₁ : ℂ) * Complex.I) =
          Complex.exp ((((α₁ - α₃ - α₄) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((α₁ + α₃ + α₄) / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h3 : Complex.exp (((-((α₁ + α₃ + α₄) / 2 : ℝ) : ℂ)) * Complex.I) -
            Complex.exp ((((α₁ + α₃ + α₄) / 2 : ℝ) : ℂ) * Complex.I) =
          -(2 : ℂ) * Complex.I * (Real.sin ((α₁ + α₃ + α₄) / 2) : ℂ) := by
        simp only [Complex.exp_mul_I]
        push_cast
        rw [Complex.cos_neg, Complex.sin_neg]
        ring
      rw [← mul_sub, h1, h2, ← mul_sub, h3]
      ring
    rw [dist_eq_norm, hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hAC_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hnorm2 : ‖-(2 : ℂ) * Complex.I * (Real.sin (alphaAngle A B C D / 2) : ℂ)‖ =
        2 * Real.sin (alphaAngle A B C D / 2) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hsin_pos.le]
    rw [hnorm2]
    simp only [L]
    ring
  have hseg1 : ∀ t₀ t₁ : ℝ,
      dist ((1 - t₀) • A + t₀ • B) ((1 - t₁) • B + t₁ • C) =
        dist ((1 - (t₀ : ℂ)) * A₀ + (t₀ : ℂ) * B₀) ((1 - (t₁ : ℂ)) * B₀ + (t₁ : ℂ) * C₀) := by
    intro t₀ t₁
    have heq1 : (1 - t₀) • A + t₀ • B = (1 - (1 - t₀)) • B + (1 - t₀) • A := by module
    have heq2 : (1 - (t₀ : ℂ)) * A₀ + (t₀ : ℂ) * B₀ =
        (1 - ((1 - t₀ : ℝ) : ℂ)) * B₀ + ((1 - t₀ : ℝ) : ℂ) * A₀ := by
      push_cast; ring
    rw [heq1, heq2]
    refine dist_seg_eq_complex ?_ ?_ ?_ (1 - t₀) t₁
    · simp only [A₀, B₀, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hAB_pos.le,
        dist_comm B A]
    · rw [hC0B0, complex_exp_norm _ hBC_pos.le]
    · have hA0B0 : A₀ - B₀ = (dist B A : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        simp only [A₀, B₀, Complex.exp_pi_mul_I, dist_comm B A]; ring
      rw [hA0B0, hC0B0, complex_exp_dot]
      have : Real.pi - (Real.pi - β₁) = β₁ := by ring
      rw [this, ← dot_eq_dist_mul_cos (acuteFace_ne h.1).1.symm (acuteFace_ne h.1).2.1]
  have hseg2 : ∀ t₁ t₂ : ℝ,
      dist ((1 - t₁) • B + t₁ • C) ((1 - t₂) • C + t₂ • D) =
        dist ((1 - (t₁ : ℂ)) * B₀ + (t₁ : ℂ) * C₀) ((1 - (t₂ : ℂ)) * C₀ + (t₂ : ℂ) * D') := by
    intro t₁ t₂
    have heq1 : (1 - t₁) • B + t₁ • C = (1 - (1 - t₁)) • C + (1 - t₁) • B := by module
    have heq2 : (1 - (t₁ : ℂ)) * B₀ + (t₁ : ℂ) * C₀ =
        (1 - ((1 - t₁ : ℝ) : ℂ)) * C₀ + ((1 - t₁ : ℝ) : ℂ) * B₀ := by
      push_cast; ring
    rw [heq1, heq2]
    have hB0C0 : B₀ - C₀ = (dist C B : ℂ) * Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
      rw [← neg_sub C₀ B₀, hC0B0, dist_comm C B]
      have hexp : -Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
        have hpi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
        calc -Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I)
            = (-1 : ℂ) * Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) := by ring
          _ = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) := by rw [hpi]
          _ = Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              have : ((Real.pi : ℂ) * Complex.I + ((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) =
                  ((-β₁ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
                push_cast; ring
              rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [← mul_neg, hexp]
    refine dist_seg_eq_complex ?_ ?_ ?_ (1 - t₁) t₂
    · rw [hB0C0, complex_exp_norm _ (by rw [dist_comm]; exact hBC_pos.le)]
    · simp only [D', add_sub_cancel_left]
      exact complex_exp_norm _ hCD_pos.le _
    · have hDC0 : D' - C₀ = (dist C D : ℂ) * Complex.exp (((γ₂ - β₁ : ℝ) : ℂ) * Complex.I) := by
        simp [D']
      rw [hB0C0, hDC0, complex_exp_dot]
      have : -β₁ - (γ₂ - β₁) = -γ₂ := by ring
      rw [this, Real.cos_neg,
        ← dot_eq_dist_mul_cos (acuteFace_ne h.1).2.1.symm (acuteFace_ne h.2.2.1).2.1]
  have hseg3 : ∀ t₂ t₃ : ℝ,
      dist ((1 - t₂) • C + t₂ • D) ((1 - t₃) • D + t₃ • A) =
        dist ((1 - (t₂ : ℂ)) * C' + (t₂ : ℂ) * D'') ((1 - (t₃ : ℂ)) * D'' + (t₃ : ℂ) * A₀) := by
    intro t₂ t₃
    have heq1 : (1 - t₂) • C + t₂ • D = (1 - (1 - t₂)) • D + (1 - t₂) • C := by module
    have heq2 : (1 - (t₂ : ℂ)) * C' + (t₂ : ℂ) * D'' =
        (1 - ((1 - t₂ : ℝ) : ℂ)) * D'' + ((1 - t₂ : ℝ) : ℂ) * C' := by
      push_cast; ring
    rw [heq1, heq2]
    have hC'D'' : C' - D'' = (dist D C : ℂ) * Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
      rw [← neg_sub D'' C', hD''C', dist_comm D C]
      have hexp : -Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
        calc -Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I)
            = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.exp_pi_mul_I]; ring
          _ = Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_neg, hexp]
    have hA0D'' : A₀ - D'' = (dist D A : ℂ) * Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
      simp only [A₀, D'', zero_sub, dist_comm D A]
      have hexp : -Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
        calc -Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I)
            = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) := by
              rw [Complex.exp_pi_mul_I]; ring
          _ = Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_neg, hexp]
    refine dist_seg_eq_complex ?_ ?_ ?_ (1 - t₂) t₃
    · rw [hC'D'', complex_exp_norm _ (by rw [dist_comm]; exact hCD_pos.le)]
    · rw [hA0D'', complex_exp_norm _ (by rw [dist_comm]; exact hAD_pos.le)]
    · rw [hC'D'', hA0D'', complex_exp_dot]
      have : (Real.pi + δ₃ - α₄) - (Real.pi - α₄) = δ₃ := by ring
      rw [this, ← dot_eq_dist_mul_cos (acuteFace_ne h.2.2.1).2.1.symm (acuteFace_ne h.2.1).2.2.symm]
  have hseg4 : ∀ t₃ t₀ : ℝ,
      dist ((1 - t₃) • D + t₃ • A) ((1 - t₀) • A + t₀ • B) =
        dist ((1 - (t₃ : ℂ)) * D'' + (t₃ : ℂ) * A₀) ((1 - (t₀ : ℂ)) * A₀ + (t₀ : ℂ) * B₀) := by
    intro t₃ t₀
    have heq1 : (1 - t₃) • D + t₃ • A = (1 - (1 - t₃)) • A + (1 - t₃) • D := by module
    have heq2 : (1 - (t₃ : ℂ)) * D'' + (t₃ : ℂ) * A₀ =
        (1 - ((1 - t₃ : ℝ) : ℂ)) * A₀ + ((1 - t₃ : ℝ) : ℂ) * D'' := by
      push_cast; ring
    rw [heq1, heq2]
    refine dist_seg_eq_complex ?_ ?_ ?_ (1 - t₃) t₀
    · simp only [A₀, sub_zero, D'']; exact complex_exp_norm _ hAD_pos.le _
    · simp only [A₀, B₀, sub_zero, Complex.norm_real, Real.norm_of_nonneg hAB_pos.le]
    · have hD0 : D'' - A₀ = (dist A D : ℂ) * Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) := by
        simp only [D'', A₀, sub_zero]
      have hB0 : B₀ - A₀ = (dist A B : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
        simp only [B₀, A₀, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [hD0, hB0, complex_exp_dot]
      have : -α₄ - 0 = -α₄ := by ring
      rw [this, Real.cos_neg,
        ← dot_eq_dist_mul_cos (acuteFace_ne h.2.1).2.2 (acuteFace_ne h.1).1]
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hp with ⟨⟨t₀, _, _, hX⟩, ⟨t₁, _, _, hY⟩, ⟨t₂, _, _, hZ⟩, ⟨t₃, _, _, hT⟩⟩
    set X₀ : ℂ := (1 - (t₀ : ℂ)) * A₀ + (t₀ : ℂ) * B₀
    set Y₀ : ℂ := (1 - (t₁ : ℂ)) * B₀ + (t₁ : ℂ) * C₀
    set Z' : ℂ := (1 - (t₂ : ℂ)) * C₀ + (t₂ : ℂ) * D'
    set Z'' : ℂ := (1 - (t₂ : ℂ)) * C' + (t₂ : ℂ) * D''
    set T' : ℂ := (1 - (t₃ : ℂ)) * D'' + (t₃ : ℂ) * A₀
    have hlen : pathLength p = dist Z' Y₀ + dist Y₀ X₀ + dist X₀ T' + dist T' Z'' := by
      simp only [pathLength]
      rw [hX, hY, hZ, hT, hseg1, hseg2, hseg3, hseg4]
      rw [dist_comm X₀ Y₀, dist_comm Y₀ Z', dist_comm T' X₀, dist_comm Z'' T']
      ring
    have hZ_dist : dist Z' Z'' = L := by
      have hdiff : Z'' - Z' = C' - C₀ := by
        simp only [Z'', Z']
        calc (1 - (t₂ : ℂ)) * C' + (t₂ : ℂ) * D'' - ((1 - (t₂ : ℂ)) * C₀ + (t₂ : ℂ) * D')
            = (1 - (t₂ : ℂ)) * (C' - C₀) + (t₂ : ℂ) * ((D'' - C') - (D' - C₀)) +
                (t₂ : ℂ) * (C' - C₀) := by ring
          _ = C' - C₀ := by rw [hpara]; ring
      rw [dist_comm, dist_eq_norm, hdiff, ← dist_eq_norm, hC_dist]
    have htri1 : dist Z' Z'' ≤ dist Z' Y₀ + dist Y₀ Z'' := dist_triangle Z' Y₀ Z''
    have htri2 : dist Y₀ Z'' ≤ dist Y₀ X₀ + dist X₀ Z'' := dist_triangle Y₀ X₀ Z''
    have htri3 : dist X₀ Z'' ≤ dist X₀ T' + dist T' Z'' := dist_triangle X₀ T' Z''
    linarith
  · -- Infinite family of paths attaining L
    set α := alphaAngle A B C D
    set φ : ℝ := α₁ + (Real.pi - α) / 2
    have hφ_pos : 0 < φ := by
      simp only [φ, α, alphaAngle]
      linarith [hα₁.1, hα₃.1, hα₄.1, htri.1]
    have hφ_lt : φ < Real.pi / 2 := by
      simp only [φ, α, alphaAngle]
      linarith [htri.1]
    set y : ℂ → ℝ := fun z => -(z * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)).im
    set x : ℂ → ℝ := fun z => (z * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)).re
    have hy_add : ∀ z₁ z₂ : ℂ, y (z₁ + z₂) = y z₁ + y z₂ := by
      intro z₁ z₂; simp only [y, add_mul, Complex.add_im]; ring
    have hy_sub : ∀ z₁ z₂ : ℂ, y (z₁ - z₂) = y z₁ - y z₂ := by
      intro z₁ z₂; simp only [y, sub_mul, Complex.sub_im]; ring
    have hy_smul : ∀ (r : ℝ) (z : ℂ), y ((r : ℂ) * z) = r * y z := by
      intro r z
      simp only [y, mul_assoc, Complex.im_ofReal_mul]
      ring
    have hy_exp : ∀ (r θ : ℝ), y ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        r * Real.sin (φ - θ) := by
      intro r θ
      simp only [y]
      have : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) =
          (r : ℂ) * Complex.exp (((θ - φ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have : Real.sin (θ - φ) = -Real.sin (φ - θ) := by
        rw [← Real.sin_neg]; congr 1; ring
      rw [this]; ring
    have hyA0 : y A₀ = 0 := by simp [y, A₀]
    have hyB0 : 0 < y B₀ := by
      have : B₀ = (dist A B : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp [B₀]
      rw [this, hy_exp, sub_zero]
      exact mul_pos hAB_pos (Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith [Real.pi_pos]))
    have hyC0_lt_B0 : y C₀ < y B₀ := by
      have hdiff : y C₀ - y B₀ = y (C₀ - B₀) := (hy_sub C₀ B₀).symm
      rw [hC0B0, hy_exp (dist B C) (Real.pi - β₁)] at hdiff
      have hsin : 0 < Real.sin (β₁ + φ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ₁.1]) (by linarith [hβ₁.2])
      have hsin_eq : Real.sin (φ - (Real.pi - β₁)) = -Real.sin (β₁ + φ) := by
        rw [← Real.sin_pi_sub (β₁ + φ), ← Real.sin_neg]
        congr 1; ring
      rw [hsin_eq] at hdiff
      nlinarith
    have hyD''_pos : 0 < y D'' := by
      simp only [D'']
      rw [hy_exp]
      have hsin : 0 < Real.sin (φ + α₄) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hα₄.1]) (by linarith [hα₄.2])
      have : φ - -α₄ = φ + α₄ := by ring
      rw [this]
      exact mul_pos hAD_pos hsin
    have hyC0_lt_D' : y C₀ < y D' := by
      have hdiff : y D' - y C₀ = y (D' - C₀) := (hy_sub D' C₀).symm
      have hD'C0 : D' - C₀ = (dist C D : ℂ) * Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
        rw [hpara, hD''C']
      rw [hD'C0, hy_exp (dist C D) (δ₃ - α₄)] at hdiff
      have h1 : 0 < φ - (δ₃ - α₄) := by
        simp only [φ, α, alphaAngle]
        linarith [hδ₃.2, htri.2.1]
      have h2 : φ - (δ₃ - α₄) < Real.pi := by
        linarith [hα₄.2, hδ₃.1]
      have hsin : 0 < Real.sin (φ - (δ₃ - α₄)) := Real.sin_pos_of_pos_of_lt_pi h1 h2
      nlinarith
    have hyD'_eq_D'' : y D' = y D'' := by
      have h1 : y D'' - y D' = y (D'' - D') := (hy_sub D'' D').symm
      have h2 : D'' - D' = C' - C₀ := by
        calc D'' - D' = (D'' - C') - (D' - C₀) + (C' - C₀) := by ring
          _ = C' - C₀ := by rw [hpara]; ring
      have h3 : y C' = y C₀ := by
        have hC' : y C' = dist A C * Real.sin (φ - -(α₄ + α₃)) := by
          simp only [C']; rw [hy_exp]
        have hC0 : y C₀ = dist A C * Real.sin (φ - α₁) := by
          simp only [C₀]; rw [hy_exp]
        rw [hC', hC0]
        have hsin : Real.sin (φ - -(α₄ + α₃)) = Real.sin (φ - α₁) := by
          rw [← Real.sin_pi_sub (φ - α₁)]
          congr 1
          simp only [φ, α, alphaAngle]
          ring
        rw [hsin]
      rw [h2, hy_sub, h3, sub_self] at h1
      linarith
    set m : ℝ := max (y A₀) (y C₀)
    set M : ℝ := min (y B₀) (y D')
    have hm_lt_M : m < M := by
      simp only [m, M, lt_min_iff, max_lt_iff]
      refine ⟨⟨?_, hyC0_lt_B0⟩, ⟨?_, hyC0_lt_D'⟩⟩ <;> linarith
    have hx_sub : ∀ z₁ z₂ : ℂ, x (z₁ - z₂) = x z₁ - x z₂ := by
      intro z₁ z₂; simp only [x, sub_mul, Complex.sub_re]
    have hy_conj : ∀ z w : ℂ, y z = y w →
        z - w = ((x z - x w : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      intro z w hyzw
      have him : ((z - w) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)).im = 0 := by
        have := (hy_sub z w).symm
        simp only [y] at this hyzw
        linarith only [this, hyzw]
      have hre : ((z - w) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)).re = x z - x w := by
        rw [← hx_sub]
      have hprod : (z - w) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) = ((x z - x w : ℝ) : ℂ) :=
        Complex.ext hre him
      calc z - w = (z - w) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ : ℂ) * Complex.I) := by
            rw [mul_assoc, ← Complex.exp_add]
            have : ((-φ : ℝ) : ℂ) * Complex.I + (φ : ℂ) * Complex.I = 0 := by push_cast; ring
            rw [this, Complex.exp_zero, mul_one]
        _ = ((x z - x w : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by rw [hprod]
    have hx_im_id : ∀ z₁ z₂ w : ℂ, y z₁ = y z₂ →
        ((z₂ - z₁) * starRingEnd ℂ w).im = (x z₂ - x z₁) * y w := by
      intro z₁ z₂ w hy12
      rw [hy_conj z₂ z₁ hy12.symm]
      simp only [y, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, sub_zero, Complex.conj_re, Complex.conj_im,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rw [Real.cos_neg, Real.sin_neg]
      ring
    -- Define the infinite family indexed by n : ℕ
    let u : ℕ → ℝ := fun n => m + (M - m) / (n + 2 : ℝ)
    have hu_bounds : ∀ n : ℕ, m < u n ∧ u n < M := by
      intro n
      have hn : (0 : ℝ) < n + 2 := by positivity
      have h1 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (M - m) / (n + 2 : ℝ) := div_pos (sub_pos.mpr hm_lt_M) hn
      have hdiv_lt : (M - m) / (n + 2 : ℝ) < M - m :=
        div_lt_self (sub_pos.mpr hm_lt_M) h1
      exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    let t₀ : ℕ → ℝ := fun n => (u n - y A₀) / (y B₀ - y A₀)
    let t₁ : ℕ → ℝ := fun n => (u n - y B₀) / (y C₀ - y B₀)
    let t₂ : ℕ → ℝ := fun n => (u n - y C₀) / (y D' - y C₀)
    let t₃ : ℕ → ℝ := fun n => (u n - y D'') / (y A₀ - y D'')
    have ht_bounds : ∀ n : ℕ,
        (0 < t₀ n ∧ t₀ n < 1) ∧ (0 < t₁ n ∧ t₁ n < 1) ∧
        (0 < t₂ n ∧ t₂ n < 1) ∧ (0 < t₃ n ∧ t₃ n < 1) := by
      intro n
      have ⟨hum, huM⟩ := hu_bounds n
      have huA : y A₀ < u n := lt_of_le_of_lt (le_max_left _ _) hum
      have huC : y C₀ < u n := lt_of_le_of_lt (le_max_right _ _) hum
      have huB : u n < y B₀ := lt_of_lt_of_le huM (min_le_left _ _)
      have huD' : u n < y D' := lt_of_lt_of_le huM (min_le_right _ _)
      have huD'' : u n < y D'' := by linarith
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact div_pos (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith
      · exact div_pos (by linarith) (by linarith)
      · rw [div_lt_one (by linarith)]; linarith
      · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rw [div_lt_one_of_neg (by linarith)]; linarith
    let p_fam : ℕ → Fin 4 → Space3 := fun n i =>
      if i = 0 then (1 - t₀ n) • A + t₀ n • B
      else if i = 1 then (1 - t₁ n) • B + t₁ n • C
      else if i = 2 then (1 - t₂ n) • C + t₂ n • D
      else (1 - t₃ n) • D + t₃ n • A
    have hp_valid : ∀ n : ℕ, validPath A B C D (p_fam n) := by
      intro n
      have ht := ht_bounds n
      refine ⟨⟨t₀ n, ht.1.1, ht.1.2, ?_⟩, ⟨t₁ n, ht.2.1.1, ht.2.1.2, ?_⟩,
        ⟨t₂ n, ht.2.2.1.1, ht.2.2.1.2, ?_⟩, ⟨t₃ n, ht.2.2.2.1, ht.2.2.2.2, ?_⟩⟩ <;>
        simp [p_fam]
    have hp_len : ∀ n : ℕ, pathLength (p_fam n) = L := by
      intro n
      have ht := ht_bounds n
      set X₀ : ℂ := (1 - (t₀ n : ℂ)) * A₀ + (t₀ n : ℂ) * B₀
      set Y₀ : ℂ := (1 - (t₁ n : ℂ)) * B₀ + (t₁ n : ℂ) * C₀
      set Z' : ℂ := (1 - (t₂ n : ℂ)) * C₀ + (t₂ n : ℂ) * D'
      set Z'' : ℂ := (1 - (t₂ n : ℂ)) * C' + (t₂ n : ℂ) * D''
      set T' : ℂ := (1 - (t₃ n : ℂ)) * D'' + (t₃ n : ℂ) * A₀
      have hy_aff : ∀ (z₁ z₂ : ℂ) (t : ℝ),
          y ((1 - (t : ℂ)) * z₁ + (t : ℂ) * z₂) = (1 - t) * y z₁ + t * y z₂ := by
        intro z₁ z₂ t
        rw [hy_add, ← Complex.ofReal_one, ← Complex.ofReal_sub, hy_smul, hy_smul]
      have hyX : y X₀ = u n := by
        dsimp [X₀]; rw [hy_aff]; dsimp [t₀]
        have hne : y B₀ - y A₀ ≠ 0 := by linarith
        field_simp; ring
      have hyY : y Y₀ = u n := by
        dsimp [Y₀]; rw [hy_aff]; dsimp [t₁]
        have hne : y C₀ - y B₀ ≠ 0 := by linarith
        field_simp; ring
      have hyZ' : y Z' = u n := by
        dsimp [Z']; rw [hy_aff]; dsimp [t₂]
        have hne : y D' - y C₀ ≠ 0 := by linarith
        field_simp; ring
      have hyT' : y T' = u n := by
        dsimp [T']; rw [hy_aff]; dsimp [t₃]
        have hne : y A₀ - y D'' ≠ 0 := by linarith
        field_simp; ring
      have hyZ'' : y Z'' = u n := by
        have h1 : y Z'' - y Z' = y (Z'' - Z') := (hy_sub Z'' Z').symm
        have h2 : Z'' - Z' = C' - C₀ := by
          simp only [Z'', Z']
          calc (1 - (t₂ n : ℂ)) * C' + (t₂ n : ℂ) * D'' - ((1 - (t₂ n : ℂ)) * C₀ + (t₂ n : ℂ) * D')
              = (1 - (t₂ n : ℂ)) * (C' - C₀) + (t₂ n : ℂ) * ((D'' - C') - (D' - C₀)) +
                  (t₂ n : ℂ) * (C' - C₀) := by ring
            _ = C' - C₀ := by rw [hpara]; ring
        have h3 : y C' = y C₀ := by
          have hC' : y C' = dist A C * Real.sin (φ - -(α₄ + α₃)) := by
            simp only [C']; rw [hy_exp]
          have hC0 : y C₀ = dist A C * Real.sin (φ - α₁) := by
            simp only [C₀]; rw [hy_exp]
          rw [hC', hC0]
          have hsin : Real.sin (φ - -(α₄ + α₃)) = Real.sin (φ - α₁) := by
            rw [← Real.sin_pi_sub (φ - α₁)]
            congr 1
            simp only [φ, α, alphaAngle]
            ring
          rw [hsin]
        rw [h2, hy_sub, h3, sub_self] at h1
        linarith
      -- Check ordering: x Z'' < x T' < x X₀ < x Y₀ < x Z'
      have hx_im_mul : ∀ (r₁ r₂ θ₁ θ₂ : ℝ),
          (((r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)) *
            starRingEnd ℂ ((r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))).im =
          r₁ * r₂ * Real.sin (θ₁ - θ₂) := by
        intro r₁ r₂ θ₁ θ₂
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
        rw [Real.sin_sub]
        ring
      have h_X_Y : x X₀ < x Y₀ := by
        have hLHS : ((Y₀ - B₀) * starRingEnd ℂ (X₀ - B₀)).im = (x Y₀ - x X₀) * y (X₀ - B₀) := by
          have : Y₀ - B₀ = (Y₀ - X₀) + (X₀ - B₀) := by ring
          rw [this, add_mul, Complex.add_im]
          have him0 : ((X₀ - B₀) * starRingEnd ℂ (X₀ - B₀)).im = 0 := by
            rw [Complex.mul_conj]; simp
          rw [him0, add_zero]
          exact hx_im_id X₀ Y₀ (X₀ - B₀) (by linarith)
        have hRHS : ((Y₀ - B₀) * starRingEnd ℂ (X₀ - B₀)).im < 0 := by
          have hYB : Y₀ - B₀ = (t₁ n : ℂ) * (C₀ - B₀) := by dsimp [Y₀]; ring
          have hXB : X₀ - B₀ = ((1 - t₀ n : ℝ) : ℂ) * (A₀ - B₀) := by dsimp [X₀]; push_cast; ring
          have hA0B0 : A₀ - B₀ = (dist B A : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
            simp only [A₀, B₀, Complex.exp_pi_mul_I, dist_comm B A]; ring
          rw [hYB, hXB, hC0B0, hA0B0]
          have h1 : (t₁ n : ℂ) * ((dist B C : ℂ) * Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I)) =
              ((t₁ n * dist B C : ℝ) : ℂ) * Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          have h2 : ((1 - t₀ n : ℝ) : ℂ) * ((dist B A : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I)) =
              (((1 - t₀ n) * dist B A : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, h2, hx_im_mul]
          have hsin : Real.sin (Real.pi - β₁ - Real.pi) = -Real.sin β₁ := by
            rw [← Real.sin_neg]; congr 1; ring
          rw [hsin]
          have hs : 0 < Real.sin β₁ := Real.sin_pos_of_pos_of_lt_pi hβ₁.1 (by linarith [Real.pi_pos])
          have hpos : 0 < t₁ n * dist B C * ((1 - t₀ n) * dist B A) * Real.sin β₁ :=
            mul_pos (mul_pos (mul_pos ht.2.1.1 hBC_pos) (mul_pos (sub_pos.mpr ht.1.2) (by rw [dist_comm]; exact hAB_pos))) hs
          linarith
        have hyXB : y (X₀ - B₀) < 0 := by
          rw [hy_sub, hyX]
          exact sub_neg.mpr (lt_of_lt_of_le (hu_bounds n).2 (min_le_left _ _))
        nlinarith only [hLHS, hRHS, hyXB]
      have h_T_X : x T' < x X₀ := by
        have hLHS : ((X₀ - A₀) * starRingEnd ℂ (T' - A₀)).im = (x X₀ - x T') * y (T' - A₀) := by
          have : X₀ - A₀ = (X₀ - T') + (T' - A₀) := by ring
          rw [this, add_mul, Complex.add_im]
          have him0 : ((T' - A₀) * starRingEnd ℂ (T' - A₀)).im = 0 := by
            rw [Complex.mul_conj]; simp
          rw [him0, add_zero]
          exact hx_im_id T' X₀ (T' - A₀) (by linarith)
        have hRHS : 0 < ((X₀ - A₀) * starRingEnd ℂ (T' - A₀)).im := by
          have hXA : X₀ - A₀ = (t₀ n : ℂ) * (B₀ - A₀) := by dsimp [X₀]; ring
          have hTA : T' - A₀ = ((1 - t₃ n : ℝ) : ℂ) * (D'' - A₀) := by dsimp [T']; push_cast; ring
          have hB0A0 : B₀ - A₀ = (dist A B : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
            simp only [B₀, A₀, sub_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
          have hD''A0 : D'' - A₀ = (dist A D : ℂ) * Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) := by
            simp only [D'', A₀, sub_zero]
          rw [hXA, hTA, hB0A0, hD''A0]
          have h1 : (t₀ n : ℂ) * ((dist A B : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I)) =
              ((t₀ n * dist A B : ℝ) : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          have h2 : ((1 - t₃ n : ℝ) : ℂ) * ((dist A D : ℂ) * Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I)) =
              (((1 - t₃ n) * dist A D : ℝ) : ℂ) * Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, h2, hx_im_mul]
          have : (0 : ℝ) - -α₄ = α₄ := by ring
          rw [this]
          have hs : 0 < Real.sin α₄ := Real.sin_pos_of_pos_of_lt_pi hα₄.1 (by linarith [Real.pi_pos])
          exact mul_pos (mul_pos (mul_pos ht.1.1 hAB_pos) (mul_pos (sub_pos.mpr ht.2.2.2.2) hAD_pos)) hs
        have hyTA : 0 < y (T' - A₀) := by
          rw [hy_sub, hyT', hyA0, sub_zero]
          have hm_ge : y A₀ ≤ m := le_max_left _ _
          linarith only [hm_ge, hyA0, (hu_bounds n).1]
        nlinarith only [hLHS, hRHS, hyTA]
      have h_Y_Z' : x Y₀ < x Z' := by
        have hLHS : ((Z' - C₀) * starRingEnd ℂ (Y₀ - C₀)).im = (x Z' - x Y₀) * y (Y₀ - C₀) := by
          have : Z' - C₀ = (Z' - Y₀) + (Y₀ - C₀) := by ring
          rw [this, add_mul, Complex.add_im]
          have him0 : ((Y₀ - C₀) * starRingEnd ℂ (Y₀ - C₀)).im = 0 := by
            rw [Complex.mul_conj]; simp
          rw [him0, add_zero]
          exact hx_im_id Y₀ Z' (Y₀ - C₀) (by linarith)
        have hRHS : 0 < ((Z' - C₀) * starRingEnd ℂ (Y₀ - C₀)).im := by
          have hZC : Z' - C₀ = (t₂ n : ℂ) * (D' - C₀) := by dsimp [Z']; ring
          have hYC : Y₀ - C₀ = ((1 - t₁ n : ℝ) : ℂ) * (B₀ - C₀) := by dsimp [Y₀]; push_cast; ring
          have hD'C0 : D' - C₀ = (dist C D : ℂ) * Complex.exp (((γ₂ - β₁ : ℝ) : ℂ) * Complex.I) := by
            simp [D']
          have hB0C0 : B₀ - C₀ = (dist C B : ℂ) * Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
            rw [← neg_sub C₀ B₀, hC0B0, dist_comm C B]
            have hexp : -Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) =
                Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
              calc -Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I)
                  = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                      Complex.exp (((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) := by
                    rw [Complex.exp_pi_mul_I]; ring
                _ = Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
                    rw [← Complex.exp_add]
                    have : ((Real.pi : ℂ) * Complex.I + ((Real.pi - β₁ : ℝ) : ℂ) * Complex.I) =
                        ((-β₁ : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
                      push_cast; ring
                    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            rw [← mul_neg, hexp]
          rw [hZC, hYC, hD'C0, hB0C0]
          have h1 : (t₂ n : ℂ) * ((dist C D : ℂ) * Complex.exp (((γ₂ - β₁ : ℝ) : ℂ) * Complex.I)) =
              ((t₂ n * dist C D : ℝ) : ℂ) * Complex.exp (((γ₂ - β₁ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          have h2 : ((1 - t₁ n : ℝ) : ℂ) * ((dist C B : ℂ) * Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I)) =
              (((1 - t₁ n) * dist C B : ℝ) : ℂ) * Complex.exp (((-β₁ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, h2, hx_im_mul]
          have : (γ₂ - β₁) - -β₁ = γ₂ := by ring
          rw [this]
          have hs : 0 < Real.sin γ₂ := Real.sin_pos_of_pos_of_lt_pi hγ₂.1 (by linarith [Real.pi_pos])
          exact mul_pos (mul_pos (mul_pos ht.2.2.1.1 hCD_pos)
            (mul_pos (sub_pos.mpr ht.2.1.2) (by rw [dist_comm]; exact hBC_pos))) hs
        have hyYC : 0 < y (Y₀ - C₀) := by
          rw [hy_sub, hyY]
          exact sub_pos.mpr (lt_of_le_of_lt (le_max_right _ _) (hu_bounds n).1)
        nlinarith only [hLHS, hRHS, hyYC]
      have h_Z''_T' : x Z'' < x T' := by
        have hLHS : ((Z'' - D'') * starRingEnd ℂ (T' - D'')).im = (x Z'' - x T') * y (T' - D'') := by
          have : Z'' - D'' = (Z'' - T') + (T' - D'') := by ring
          rw [this, add_mul, Complex.add_im]
          have him0 : ((T' - D'') * starRingEnd ℂ (T' - D'')).im = 0 := by
            rw [Complex.mul_conj]; simp
          rw [him0, add_zero]
          exact hx_im_id T' Z'' (T' - D'') (by linarith)
        have hRHS : 0 < ((Z'' - D'') * starRingEnd ℂ (T' - D'')).im := by
          have hZD : Z'' - D'' = ((1 - t₂ n : ℝ) : ℂ) * (C' - D'') := by
            dsimp [Z'']; push_cast; ring
          have hTD : T' - D'' = (t₃ n : ℂ) * (A₀ - D'') := by dsimp [T']; ring
          have hC'D'' : C' - D'' = (dist D C : ℂ) * Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
            rw [← neg_sub D'' C', hD''C', dist_comm D C]
            have hexp : -Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) =
                Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
              calc -Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I)
                  = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                      Complex.exp (((δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
                    rw [Complex.exp_pi_mul_I]; ring
                _ = Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
                    rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [← mul_neg, hexp]
          have hA0D'' : A₀ - D'' = (dist D A : ℂ) * Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
            simp only [A₀, D'', zero_sub, dist_comm D A]
            have hexp : -Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) =
                Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
              calc -Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I)
                  = Complex.exp ((Real.pi : ℂ) * Complex.I) *
                      Complex.exp (((-α₄ : ℝ) : ℂ) * Complex.I) := by
                    rw [Complex.exp_pi_mul_I]; ring
                _ = Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
                    rw [← Complex.exp_add]; congr 1; push_cast; ring
            rw [← mul_neg, hexp]
          rw [hZD, hTD, hC'D'', hA0D'']
          have h1 : ((1 - t₂ n : ℝ) : ℂ) * ((dist D C : ℂ) * Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I)) =
              (((1 - t₂ n) * dist D C : ℝ) : ℂ) * Complex.exp (((Real.pi + δ₃ - α₄ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          have h2 : (t₃ n : ℂ) * ((dist D A : ℂ) * Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I)) =
              ((t₃ n * dist D A : ℝ) : ℂ) * Complex.exp (((Real.pi - α₄ : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, h2, hx_im_mul]
          have : (Real.pi + δ₃ - α₄) - (Real.pi - α₄) = δ₃ := by ring
          rw [this]
          have hs : 0 < Real.sin δ₃ := Real.sin_pos_of_pos_of_lt_pi hδ₃.1 (by linarith [Real.pi_pos])
          exact mul_pos (mul_pos (mul_pos (sub_pos.mpr ht.2.2.1.2) (by rw [dist_comm]; exact hCD_pos))
            (mul_pos ht.2.2.2.1 (by rw [dist_comm]; exact hAD_pos))) hs
        have hyTD : y (T' - D'') < 0 := by
          rw [hy_sub, hyT']
          have : u n < y D' := lt_of_lt_of_le (hu_bounds n).2 (min_le_right _ _)
          linarith
        nlinarith only [hLHS, hRHS, hyTD]
      have hdist_x : ∀ z₁ z₂ : ℂ, y z₁ = y z₂ → x z₁ ≤ x z₂ → dist z₁ z₂ = x z₂ - x z₁ := by
        intro z₁ z₂ hy12 hx12
        rw [dist_comm, dist_eq_norm, hy_conj z₂ z₁ hy12.symm, complex_exp_norm _ (sub_nonneg.mpr hx12)]
      have hZ_dist : dist Z'' Z' = L := by
        have hdiff : Z'' - Z' = C' - C₀ := by
          simp only [Z'', Z']
          calc (1 - (t₂ n : ℂ)) * C' + (t₂ n : ℂ) * D'' - ((1 - (t₂ n : ℂ)) * C₀ + (t₂ n : ℂ) * D')
              = (1 - (t₂ n : ℂ)) * (C' - C₀) + (t₂ n : ℂ) * ((D'' - C') - (D' - C₀)) +
                  (t₂ n : ℂ) * (C' - C₀) := by ring
            _ = C' - C₀ := by rw [hpara]; ring
        rw [dist_eq_norm, hdiff, ← dist_eq_norm, hC_dist]
      have hlen : pathLength (p_fam n) = dist X₀ Y₀ + dist Y₀ Z' + dist Z'' T' + dist T' X₀ := by
        simp only [pathLength, p_fam]
        norm_num
        rw [hseg1, hseg2, hseg3, hseg4]
      have h1x : dist X₀ Y₀ = x Y₀ - x X₀ := hdist_x X₀ Y₀ (by linarith only [hyX, hyY]) h_X_Y.le
      have h2x : dist Y₀ Z' = x Z' - x Y₀ := hdist_x Y₀ Z' (by linarith only [hyY, hyZ']) h_Y_Z'.le
      have h3x : dist Z'' T' = x T' - x Z'' := hdist_x Z'' T' (by linarith only [hyZ'', hyT']) h_Z''_T'.le
      have h4x : dist T' X₀ = x X₀ - x T' := hdist_x T' X₀ (by linarith only [hyT', hyX]) h_T_X.le
      have hZx : dist Z'' Z' = x Z' - x Z'' :=
        hdist_x Z'' Z' (by linarith only [hyZ'', hyZ'])
          (by linarith only [h_Z''_T', h_T_X, h_X_Y, h_Y_Z'])
      linarith only [hlen, h1x, h2x, h3x, h4x, hZx, hZ_dist]
    have hinj : Function.Injective p_fam := by
      intro m₁ m₂ hpm
      have h0 : (1 - t₀ m₁) • A + t₀ m₁ • B = (1 - t₀ m₂) • A + t₀ m₂ • B := by
        have h0' := congrFun hpm 0
        change (1 - t₀ m₁) • A + t₀ m₁ • B = (1 - t₀ m₂) • A + t₀ m₂ • B at h0'
        exact h0'
      have hdiff : (t₀ m₁ - t₀ m₂) • (B - A) = 0 := by
        have : ((1 - t₀ m₁) • A + t₀ m₁ • B) - ((1 - t₀ m₂) • A + t₀ m₂ • B) = 0 :=
          sub_eq_zero.mpr h0
        calc (t₀ m₁ - t₀ m₂) • (B - A) = ((1 - t₀ m₁) • A + t₀ m₁ • B) - ((1 - t₀ m₂) • A + t₀ m₂ • B) := by
              module
          _ = 0 := this
      rcases smul_eq_zero.mp hdiff with hts | hBA
      · have hu_eq : u m₁ = u m₂ := by
          dsimp [t₀] at hts
          have hne : y B₀ - y A₀ ≠ 0 := by linarith only [hyA0, hyB0]
          have h1 : (u m₁ - y A₀) / (y B₀ - y A₀) = (u m₂ - y A₀) / (y B₀ - y A₀) := by linarith only [hts]
          have h2 : u m₁ - y A₀ = u m₂ - y A₀ := (div_left_inj₀ hne).mp h1
          linarith only [h2]
        dsimp [u] at hu_eq
        have hM_ne : M - m ≠ 0 := (sub_pos.mpr hm_lt_M).ne'
        have hm1 : (m₁ + 2 : ℝ) ≠ 0 := by positivity
        have hm2 : (m₂ + 2 : ℝ) ≠ 0 := by positivity
        have hdiv : (m₁ + 2 : ℝ) = (m₂ + 2 : ℝ) := by
          have h1 : (M - m) / (m₁ + 2 : ℝ) = (M - m) / (m₂ + 2 : ℝ) := by linarith only [hu_eq]
          have h2 : (M - m) * (m₂ + 2 : ℝ) = (M - m) * (m₁ + 2 : ℝ) := (div_eq_div_iff hm1 hm2).mp h1
          have h3 := mul_left_cancel₀ hM_ne h2
          linarith only [h3]
        exact Nat.cast_injective (by linarith only [hdiv] : (m₁ : ℝ) = m₂)
      · exact absurd (sub_eq_zero.mp hBA).symm (acuteFace_ne h.1).1
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro p ⟨n, rfl⟩
    exact ⟨hp_valid n, hp_len n⟩

public theorem imo_1971_p4 : statement := by
  intro A B C D h
  refine ⟨fun hne => part_a A B C D h hne, fun heq => part_b A B C D h heq⟩

end Imo1971P4
