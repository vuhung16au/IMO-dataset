/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1964/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1964P3` -> `Imo1964P3`; `public theorem main`
-> `public theorem imo_1964_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

namespace Imo1964P3

/-- The Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The signed area determinant of two planar vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from a point `X` to the line through `P` and `Q`
(assumed distinct). -/
@[expose] public noncomputable def distToLine (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / ‖Q - P‖

/-- `X` and `Y` lie strictly on the same side of the line through `P` and `Q`. -/
@[expose] public def sameSide (P Q X Y : Plane) : Prop :=
  0 < cross (Q - P) (X - P) * cross (Q - P) (Y - P)

/-- `X` lies strictly inside the triangle with vertices `A`, `B`, `C`: it is on
the same side of each side line as the opposite vertex. -/
@[expose] public def insideTriangle (A B C X : Plane) : Prop :=
  sameSide A B X C ∧ sameSide B C X A ∧ sameSide C A X B

/-- The circle with centre `I` and radius `r` is inscribed in triangle `ABC`:
it has positive radius, its centre lies strictly inside the triangle, and the
distance from `I` to each of the three side lines equals `r`. -/
@[expose] public noncomputable def inscribedCircle
    (A B C I : Plane) (r : ℝ) : Prop :=
  0 < r ∧ insideTriangle A B C I ∧
    distToLine A B I = r ∧ distToLine B C I = r ∧ distToLine C A I = r

/-- `X` lies strictly on the open segment `AB`. -/
@[expose] public def onOpenSegment (A B X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = A + t • (B - A)

/-- The tangent to the incircle of `△VXY` parallel to `XY` (on the side of the
incentre opposite to `XY`) cuts off the corner triangle `VPQ` at `V`: `P` lies
strictly on `VX`, `Q` lies strictly on `VY`, the line `PQ` is parallel to
`XY`, and `PQ` is tangent to the incircle. -/
@[expose] public noncomputable def cutOff
    (V X Y I : Plane) (r : ℝ) (P Q : Plane) : Prop :=
  inscribedCircle V X Y I r ∧
    onOpenSegment V X P ∧ onOpenSegment V Y Q ∧
      P ≠ Q ∧ cross (Q - P) (Y - X) = 0 ∧ distToLine P Q I = r

/-- The claimed sum of the areas of the four inscribed circles, in terms of
the side lengths of `ABC`. With `a = BC`, `b = CA`, `c = AB` and
`s = (a+b+c)/2`, the formula is
`π (s-a)(s-b)(s-c) (s² + (s-a)² + (s-b)² + (s-c)²) / s³`.
By Heron's formula this equals
`π r² (1 + ((s-a)² + (s-b)² + (s-c)²)/s²)` for the inradius `r`. -/
@[expose] public noncomputable def areaFormula (A B C : Plane) : ℝ :=
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let s := (a + b + c) / 2
  Real.pi * ((s - a) * (s - b) * (s - c) / s ^ 3) *
    (s ^ 2 + (s - a) ^ 2 + (s - b) ^ 2 + (s - c) ^ 2)

/-- Complete statement of IMO 1964 Problem 3.

For every nondegenerate triangle `ABC` with incentre `I` and inradius `r`,
let the three tangents to the incircle parallel to the sides cut off the
corner triangles `A P_A Q_A`, `B P_B Q_B`, `C P_C Q_C` as specified by
`cutOff`. For any incircles of these three corner triangles, with radii
`r_A, r_B, r_C`, the sum of the areas of the four inscribed circles equals
`areaFormula A B C`. The four circles are the incircle of `ABC` and the
incircles of the three cut-off triangles. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C I : Plane, ∀ r : ℝ,
    noncollinear A B C →
    inscribedCircle A B C I r →
      ∀ (P_A Q_A P_B Q_B P_C Q_C : Plane),
        cutOff A B C I r P_A Q_A →
        cutOff B C A I r P_B Q_B →
        cutOff C A B I r P_C Q_C →
          ∀ (I_A I_B I_C : Plane) (r_A r_B r_C : ℝ),
            inscribedCircle A P_A Q_A I_A r_A →
            inscribedCircle B P_B Q_B I_B r_B →
            inscribedCircle C P_C Q_C I_C r_C →
              Real.pi * (r ^ 2 + r_A ^ 2 + r_B ^ 2 + r_C ^ 2) =
                areaFormula A B C

private lemma cross_sub_right (u v w : Plane) :
    cross u (v - w) = cross u v - cross u w := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_sub_left (u v w : Plane) :
    cross (u - v) w = cross u w - cross v w := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_smul_left (t : ℝ) (u v : Plane) :
    cross (t • u) v = t * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_smul_right (t : ℝ) (u v : Plane) :
    cross u (t • v) = t * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_add_right (u v w : Plane) :
    cross u (v + w) = cross u v + cross u w := by
  simp only [cross, PiLp.add_apply]
  ring

private lemma cross_cyclic_sum (V X Y I : Plane) :
    cross (X - V) (I - V) + cross (Y - X) (I - X) + cross (V - Y) (I - Y) =
      cross (X - V) (Y - V) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_cyclic_eq₁ (V X Y : Plane) :
    cross (Y - X) (V - X) = cross (X - V) (Y - V) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma cross_cyclic_eq₂ (V X Y : Plane) :
    cross (V - Y) (X - Y) = cross (X - V) (Y - V) := by
  simp only [cross, PiLp.sub_apply]
  ring

private lemma norm_sub_ne_zero_of_distToLine_pos {P Q I : Plane} {r : ℝ}
    (hr : 0 < r) (hd : distToLine P Q I = r) : ‖Q - P‖ ≠ 0 := by
  intro h0
  rw [distToLine, h0, div_zero] at hd
  linarith

private lemma abs_cross_of_distToLine {P Q I : Plane} {r : ℝ}
    (hr : 0 < r) (hd : distToLine P Q I = r) :
    |cross (Q - P) (I - P)| = r * ‖Q - P‖ := by
  have hne := norm_sub_ne_zero_of_distToLine_pos hr hd
  rw [distToLine, div_eq_iff hne] at hd
  exact hd

private lemma inscribedCircle_radius_mul_perim {V X Y I : Plane} {r : ℝ}
    (hI : inscribedCircle V X Y I r) :
    r * (dist X Y + dist Y V + dist V X) = |cross (X - V) (Y - V)| := by
  rcases hI with ⟨hr, ⟨hs₁, hs₂, hs₃⟩, hd₁, hd₂, hd₃⟩
  have he₁ := abs_cross_of_distToLine hr hd₁
  have he₂ := abs_cross_of_distToLine hr hd₂
  have he₃ := abs_cross_of_distToLine hr hd₃
  rw [sameSide, cross_cyclic_eq₁ V X Y] at hs₂
  rw [sameSide, cross_cyclic_eq₂ V X Y] at hs₃
  rw [sameSide] at hs₁
  have hsum := cross_cyclic_sum V X Y I
  set a₁ := cross (X - V) (I - V)
  set a₂ := cross (Y - X) (I - X)
  set a₃ := cross (V - Y) (I - Y)
  set D := cross (X - V) (Y - V)
  change 0 < a₁ * D at hs₁
  change 0 < a₂ * D at hs₂
  change 0 < a₃ * D at hs₃
  have habs : |a₁| + |a₂| + |a₃| = |D| := by
    rcases lt_trichotomy D 0 with hD | hD | hD
    · have ha₁ : a₁ < 0 := by nlinarith
      have ha₂ : a₂ < 0 := by nlinarith
      have ha₃ : a₃ < 0 := by nlinarith
      rw [abs_of_neg ha₁, abs_of_neg ha₂, abs_of_neg ha₃, abs_of_neg hD]
      linarith
    · rw [hD, mul_zero] at hs₁
      linarith
    · have ha₁ : 0 < a₁ := by nlinarith
      have ha₂ : 0 < a₂ := by nlinarith
      have ha₃ : 0 < a₃ := by nlinarith
      rw [abs_of_pos ha₁, abs_of_pos ha₂, abs_of_pos ha₃, abs_of_pos hD]
      linarith
  have hd_xy : dist X Y = ‖Y - X‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hd_yv : dist Y V = ‖V - Y‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hd_vx : dist V X = ‖X - V‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [hd_xy, hd_yv, hd_vx]
  linarith

private lemma cutOff_radius {V X Y I P Q I_V : Plane} {r r_V : ℝ}
    (hcut : cutOff V X Y I r P Q) (hIV : inscribedCircle V P Q I_V r_V) :
    r_V =
      ((dist X Y + dist Y V + dist V X) / 2 - dist X Y) /
        ((dist X Y + dist Y V + dist V X) / 2) * r := by
  rcases hcut with ⟨hI, ⟨t₁, ht₁_pos, ht₁_lt, hP⟩, ⟨t₂, ht₂_pos, ht₂_lt, hQ⟩,
    _, hpar, hdist⟩
  have hI_copy := hI
  rcases hI with ⟨hr, ⟨hs₁, hs₂, hs₃⟩, hd₁, hd₂, hd₃⟩
  have hD_ne : cross (X - V) (Y - V) ≠ 0 := by
    intro h0
    rw [sameSide, h0, mul_zero] at hs₁
    linarith
  have ht_eq : t₂ = t₁ := by
    have hprod : (t₁ - t₂) * cross (X - V) (Y - V) = 0 := by
      rw [hP, hQ] at hpar
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hpar ⊢
      linarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exact absurd h hD_ne
  rw [ht_eq] at hQ ht₂_pos ht₂_lt
  set t := t₁
  have hQP : Q - P = t • (Y - X) := by
    rw [hP, hQ]
    simp only [smul_sub]
    abel
  have h_abs_QP : |cross (Q - P) (I - P)| = r * ‖Q - P‖ :=
    abs_cross_of_distToLine hr hdist
  have h_norm_QP : ‖Q - P‖ = t * ‖Y - X‖ := by
    rw [hQP, norm_smul, Real.norm_of_nonneg ht₁_pos.le]
  have h_cross_QP : cross (Q - P) (I - P) = t * cross (Y - X) (I - P) := by
    rw [hQP, cross_smul_left]
  rw [h_cross_QP, abs_mul, abs_of_pos ht₁_pos, h_norm_QP] at h_abs_QP
  have h_abs_IP : |cross (Y - X) (I - P)| = r * ‖Y - X‖ := by
    exact mul_left_cancel₀ ht₁_pos.ne' (by linarith)
  have hIP : cross (Y - X) (I - P) =
      cross (Y - X) (I - X) - (1 - t) * cross (X - V) (Y - V) := by
    have h1 : I - P = (I - X) + (1 - t) • (X - V) := by
      rw [hP]
      simp only [sub_smul, one_smul]
      abel
    have h2 : cross (Y - X) (X - V) = - cross (X - V) (Y - V) := by
      simp only [cross, PiLp.sub_apply]; ring
    rw [h1, cross_add_right, cross_smul_right, h2]
    ring
  have h_abs_IX : |cross (Y - X) (I - X)| = r * ‖Y - X‖ :=
    abs_cross_of_distToLine hr hd₂
  set u := cross (Y - X) (I - X)
  set D := cross (X - V) (Y - V)
  have hsq : (u - (1 - t) * D) ^ 2 = u ^ 2 := by
    rw [← sq_abs (u - (1 - t) * D), ← sq_abs u, ← hIP, h_abs_IP, h_abs_IX]
  have hk_ne : (1 - t) * D ≠ 0 := mul_ne_zero (by linarith) hD_ne
  have hk : (1 - t) * D = 2 * u := by
    have h0 : (1 - t) * D * ((1 - t) * D - 2 * u) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hk_ne
    · linarith
  have h_abs_k : (1 - t) * |D| = 2 * |u| := by
    have h1 : |(1 - t) * D| = |2 * u| := congrArg abs hk
    rwa [abs_mul, abs_of_pos (by linarith : 0 < 1 - t), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have hperim := inscribedCircle_radius_mul_perim hI_copy
  set s := (dist X Y + dist Y V + dist V X) / 2
  have hs_pos : 0 < s := by
    have hD_pos : 0 < |D| := abs_pos.mpr hD_ne
    have h2 : 0 < r * (2 * s) := by dsimp [D, s] at *; linarith
    nlinarith
  have hd_xy : dist X Y = ‖Y - X‖ := by rw [dist_eq_norm, norm_sub_rev]
  have h1t : 1 - t = dist X Y / s := by
    have h2 : (1 - t) * (2 * r * s) = 2 * r * dist X Y := by
      have hD_eq : |D| = 2 * r * s := by
        dsimp [D, s] at *; linarith
      rw [← hD_eq]
      rw [h_abs_k, h_abs_IX, hd_xy]
      ring
    have h3 : (1 - t) * s = dist X Y :=
      mul_left_cancel₀ (by positivity : 2 * r ≠ 0) (by linarith)
    rw [eq_div_iff hs_pos.ne']
    exact h3
  have ht_val : t = (s - dist X Y) / s := by
    rw [eq_div_iff hs_pos.ne']
    have : (1 - t) * s = dist X Y := by rw [h1t, div_mul_cancel₀ _ hs_pos.ne']
    linarith
  have hperim_V := inscribedCircle_radius_mul_perim hIV
  have h_dist_PQ : dist P Q = t * dist X Y := by
    rw [dist_eq_norm, norm_sub_rev, hQP, norm_smul, Real.norm_of_nonneg ht₁_pos.le,
      ← hd_xy]
  have h_dist_QV : dist Q V = t * dist Y V := by
    rw [dist_eq_norm, hQ, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₁_pos.le, dist_eq_norm]
  have h_dist_VP : dist V P = t * dist V X := by
    rw [dist_eq_norm, norm_sub_rev, hP, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht₁_pos.le, dist_eq_norm, norm_sub_rev]
  have h_cross_PQ : cross (P - V) (Q - V) = t ^ 2 * D := by
    have hPV : P - V = t • (X - V) := by rw [hP, add_sub_cancel_left]
    have hQV : Q - V = t • (Y - V) := by rw [hQ, add_sub_cancel_left]
    rw [hPV, hQV, cross_smul_left, cross_smul_right]
    ring
  rw [h_dist_PQ, h_dist_QV, h_dist_VP, h_cross_PQ, abs_mul,
    abs_of_pos (sq_pos_of_pos ht₁_pos)] at hperim_V
  have hrV : r_V * (t * (2 * s)) = t ^ 2 * (2 * r * s) := by
    have hD_eq : |D| = 2 * r * s := by dsimp [D, s] at *; linarith
    have hperim_eq : t * dist X Y + t * dist Y V + t * dist V X = t * (2 * s) := by
      dsimp [s]; ring
    rw [hD_eq, hperim_eq] at hperim_V
    exact hperim_V
  have h2ts : t * (2 * s) ≠ 0 := by positivity
  have hrV' : r_V = t * r := by
    apply mul_right_cancel₀ h2ts
    linarith
  rw [hrV', ht_val]

private lemma dist_sq_plane (P Q : Plane) :
    dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma cross_sq_eq_heron (A B C : Plane) :
    cross (B - A) (C - A) ^ 2 =
      4 * ((dist B C + dist C A + dist A B) / 2) *
        ((dist B C + dist C A + dist A B) / 2 - dist B C) *
        ((dist B C + dist C A + dist A B) / 2 - dist C A) *
        ((dist B C + dist C A + dist A B) / 2 - dist A B) := by
  have ha := dist_sq_plane B C
  have hb := dist_sq_plane C A
  have hc := dist_sq_plane A B
  simp only [cross, PiLp.sub_apply]
  set a := dist B C
  set b := dist C A
  set c := dist A B
  have h1 : 16 * ((a + b + c) / 2) * ((a + b + c) / 2 - a) *
      ((a + b + c) / 2 - b) * ((a + b + c) / 2 - c) =
      4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by ring
  have h2 : 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 =
      4 * ((B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)) ^ 2 := by
    rw [ha, hb, hc]
    ring
  linarith

public theorem imo_1964_p3 : statement := by
  intro A B C I r hnc hI P_A Q_A P_B Q_B P_C Q_C hcutA hcutB hcutC
    I_A I_B I_C r_A r_B r_C hIA hIB hIC
  have hrA := cutOff_radius hcutA hIA
  have hrB := cutOff_radius hcutB hIB
  have hrC := cutOff_radius hcutC hIC
  have hperim := inscribedCircle_radius_mul_perim hI
  have hheron := cross_sq_eq_heron A B C
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set s := (a + b + c) / 2
  have hr_pos : 0 < r := hI.1
  have hD_ne : cross (B - A) (C - A) ≠ 0 := hnc
  have hs_pos : 0 < s := by
    have h1 : 0 < |cross (B - A) (C - A)| := abs_pos.mpr hD_ne
    have h2 : 0 < r * (2 * s) := by dsimp [s]; linarith
    nlinarith
  have hrs : 2 * r * s = |cross (B - A) (C - A)| := by
    dsimp [s, a, b, c]; linarith
  have hr2 : r ^ 2 = (s - a) * (s - b) * (s - c) / s := by
    have hsq : (2 * r * s) ^ 2 = cross (B - A) (C - A) ^ 2 := by
      rw [hrs, sq_abs]
    rw [hheron] at hsq
    have h4s : 4 * s ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hs_pos.ne']
    nlinarith
  have hperim_B : (dist C A + dist A B + dist B C) / 2 = s := by
    dsimp [s, a, b, c]; ring
  have hperim_C : (dist A B + dist B C + dist C A) / 2 = s := by
    dsimp [s, a, b, c]; ring
  rw [hperim_B] at hrB
  rw [hperim_C] at hrC
  change Real.pi * (r ^ 2 + r_A ^ 2 + r_B ^ 2 + r_C ^ 2) =
    Real.pi * ((s - a) * (s - b) * (s - c) / s ^ 3) *
      (s ^ 2 + (s - a) ^ 2 + (s - b) ^ 2 + (s - c) ^ 2)
  rw [hrA, hrB, hrC]
  have h_alg : r ^ 2 + ((s - a) / s * r) ^ 2 + ((s - b) / s * r) ^ 2 +
      ((s - c) / s * r) ^ 2 =
      r ^ 2 / s ^ 2 * (s ^ 2 + (s - a) ^ 2 + (s - b) ^ 2 + (s - c) ^ 2) := by
    field_simp
  rw [h_alg, hr2]
  field_simp

end Imo1964P3
