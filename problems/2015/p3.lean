/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2015/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2015P3` -> `Imo2015P3`; `public theorem main`
-> `public theorem imo_2015_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

namespace Imo2015P3

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Three points are non-collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = (1 - t) • A + t • B

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- The triangle `ABC` is non-degenerate and acute: all three dot products
at its vertices are positive. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
    0 < dot (A - B) (C - B) ∧
    0 < dot (A - C) (B - C)

/-- `H` is the orthocentre of the non-degenerate triangle `ABC`: the lines
`AH`, `BH`, `CH` are the three altitudes. -/
@[expose] public def isOrthocentre (H A B C : Plane) : Prop :=
  dot (A - H) (C - B) = 0 ∧
    dot (B - H) (A - C) = 0 ∧
    dot (C - H) (B - A) = 0

/-- The circle through `A`, `B`, `C` described by its centre `O` and radius
`r`; when `A, B, C` are non-collinear this is the circumcircle of `ABC`. -/
@[expose] public noncomputable def isCircumcircle (O : Plane) (r : ℝ)
    (A B C : Plane) : Prop :=
  0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r

/-- `X` lies on the circumcircle of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def onCircumcircle (X A B C : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ),
    0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O C = r ∧ dist O X = r

/-- Two circles with centres `O₁, O₂` and radii `r₁, r₂` are tangent when,
apart from being identical, the distance between their centres is either the
sum or the absolute difference of their radii. -/
@[expose] public def tangentCircles (O1 : Plane) (r1 : ℝ) (O2 : Plane)
    (r2 : ℝ) : Prop :=
  0 < r1 ∧ 0 < r2 ∧ (O1 ≠ O2 ∨ r1 ≠ r2) ∧
    (dist O1 O2 = r1 + r2 ∨ dist O1 O2 = |r1 - r2|)

/-- The signed area-like orientation of the ordered pair of vectors `B - A`
and `C - A`. -/
@[expose] public def orient (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- The five points `A, B, C, K, Q` occur in this cyclic order on their
common circle: in one of the two possible orientations, every consecutive
triple turns strictly in the same direction. For five distinct points on a
circle this is equivalent to travelling around the circle in the order
`A, B, C, K, Q` (or its reverse). -/
@[expose] public def cyclicOrder5 (A B C K Q : Plane) : Prop :=
  (0 < orient A B C ∧ 0 < orient B C K ∧ 0 < orient C K Q ∧
      0 < orient K Q A ∧ 0 < orient Q A B) ∨
    (orient A B C < 0 ∧ orient B C K < 0 ∧ orient C K Q < 0 ∧
      orient K Q A < 0 ∧ orient Q A B < 0)

/-- Complete statement of IMO 2015 Problem 3, in the coordinate model of the
Euclidean plane.

`ABC` is acute with `AB > AC`; `H` is its orthocentre; `F` is the foot of
the altitude from `A` (it lies on line `BC` and `AF ⟂ BC`); `M` is the
midpoint of `BC`. The points `Q` and `K` lie on the circumcircle of `ABC`
and satisfy `∠HQA = 90°` and `∠HKQ = 90°` (the right-angle conditions are
expressed by vanishing dot products). The hypotheses `H ≠ Q` and `H ≠ K`
make these angles well-defined. The five points `A, B, C, K, Q` are
distinct and occur on the circumcircle in the stated cyclic order, encoded
by `cyclicOrder5`. The conclusion is that the circumcircle of `KQH` and the
circumcircle of `FKM` are tangent, encoded by the existence of their
centres and radii satisfying `tangentCircles`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C H F M Q K : Plane,
    acuteTriangle A B C →
    dist A B > dist A C →
    isOrthocentre H A B C →
    onLine B C F →
    dot (A - F) (C - B) = 0 →
    M = midpoint B C →
    H ≠ Q →
    H ≠ K →
    onCircumcircle Q A B C →
    onCircumcircle K A B C →
    dot (H - Q) (A - Q) = 0 →
    dot (H - K) (Q - K) = 0 →
    cyclicOrder5 A B C K Q →
    ∃ (O1 O2 : Plane) (r1 r2 : ℝ),
      isCircumcircle O1 r1 K Q H ∧
        isCircumcircle O2 r2 F K M ∧
        tangentCircles O1 r1 O2 r2

/-! ### Helper lemmas for IMO 2015 P3 -/

private lemma dist_sq_eq_dot (X Y : Plane) :
    dist X Y ^ 2 = dot (X - Y) (X - Y) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [dot, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  ring

private lemma dot_self_eq_zero {u : Plane} : dot u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have h0 : u 0 ^ 2 + u 1 ^ 2 = 0 := by
      simpa [dot, sq] using h
    have hx : u 0 = 0 := by nlinarith
    have hy : u 1 = 0 := by nlinarith
    ext i
    fin_cases i <;> assumption
  · intro h
    subst h
    simp [dot]

private lemma dot_self_pos {u : Plane} (hu : u ≠ 0) : 0 < dot u u := by
  have h0 : 0 ≤ dot u u := by
    simp only [dot]
    nlinarith
  rcases lt_or_eq_of_le h0 with h | h
  · exact h
  · exact absurd (dot_self_eq_zero.mp h.symm) hu

private lemma dot_eq_zero_collinear {u w v : Plane} (hv : v ≠ 0)
    (hu : dot u v = 0) (hw : dot w v = 0) : cross u w = 0 := by
  simp only [dot] at hu hw
  simp only [cross]
  have hv0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h]
  rcases hv0 with h0 | h1
  · have : (u 0 * w 1 - u 1 * w 0) * v 0 =
        w 1 * (u 0 * v 0 + u 1 * v 1) - u 1 * (w 0 * v 0 + w 1 * v 1) := by ring
    rw [hu, hw, mul_zero, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this).resolve_right h0
  · have : (u 0 * w 1 - u 1 * w 0) * v 1 =
        u 0 * (w 0 * v 0 + w 1 * v 1) - w 0 * (u 0 * v 0 + u 1 * v 1) := by ring
    rw [hu, hw, mul_zero, mul_zero, sub_zero] at this
    exact (mul_eq_zero.mp this).resolve_right h1

private lemma eq_smul_of_cross_zero {u v : Plane} (hv : v ≠ 0)
    (h : cross u v = 0) : ∃ t : ℝ, u = t • v := by
  simp only [cross] at h
  have hv0 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h'
    push Not at h'
    apply hv
    ext i
    fin_cases i <;> simp [h']
  rcases hv0 with h0 | h1
  · refine ⟨u 0 / v 0, ?_⟩
    ext i
    fin_cases i
    · change u 0 = (u 0 / v 0) * v 0
      field_simp
    · change u 1 = (u 0 / v 0) * v 1
      field_simp
      linarith
  · refine ⟨u 1 / v 1, ?_⟩
    ext i
    fin_cases i
    · change u 0 = (u 1 / v 1) * v 0
      field_simp
      linarith
    · change u 1 = (u 1 / v 1) * v 1
      field_simp

private lemma noncollinear_ne {A B C : Plane} (h : noncollinear A B C) :
    A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  refine ⟨?_, ?_, ?_⟩
  · intro hAB; apply h; simp [cross, hAB]
  · intro hBC; apply h; simp only [cross, hBC, PiLp.sub_apply]; ring
  · intro hAC; apply h; simp [cross, hAC]

private lemma orient_self_left (X Y : Plane) : orient X X Y = 0 := by
  simp [orient, cross]

private lemma orient_self_right (X Y : Plane) : orient X Y X = 0 := by
  simp only [orient, cross, PiLp.sub_apply]; ring

private lemma orient_self_mid (X Y : Plane) : orient X Y Y = 0 := by
  simp only [orient, cross, PiLp.sub_apply]; ring

private lemma cyclicOrder5_distinct {A B C K Q : Plane}
    (hc : cyclicOrder5 A B C K Q) :
    A ≠ Q ∧ K ≠ Q ∧ K ≠ B ∧ K ≠ C := by
  have hne : orient B C K ≠ 0 ∧ orient C K Q ≠ 0 ∧ orient K Q A ≠ 0 := by
    rcases hc with ⟨_, h2, h3, h4, _⟩ | ⟨_, h2, h3, h4, _⟩
    · exact ⟨ne_of_gt h2, ne_of_gt h3, ne_of_gt h4⟩
    · exact ⟨ne_of_lt h2, ne_of_lt h3, ne_of_lt h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; apply hne.2.2; rw [h]; exact orient_self_mid K Q
  · intro h; apply hne.2.1; rw [h]; exact orient_self_mid C Q
  · intro h; apply hne.1; rw [h]; exact orient_self_right B C
  · intro h; apply hne.1; rw [h]; exact orient_self_mid B C

private lemma circumcircle_unique {O1 O2 : Plane} {r1 r2 : ℝ} {A B C : Plane}
    (hnc : noncollinear A B C)
    (h1 : isCircumcircle O1 r1 A B C)
    (h2 : isCircumcircle O2 r2 A B C) :
    O1 = O2 ∧ r1 = r2 := by
  rcases h1 with ⟨hr1, h1A, h1B, h1C⟩
  rcases h2 with ⟨hr2, h2A, h2B, h2C⟩
  have d1AB : dot (B - A) (O1 - O2) = 0 := by
    have e1A : dist O1 A ^ 2 = r1 ^ 2 := by rw [h1A]
    have e1B : dist O1 B ^ 2 = r1 ^ 2 := by rw [h1B]
    have e2A : dist O2 A ^ 2 = r2 ^ 2 := by rw [h2A]
    have e2B : dist O2 B ^ 2 = r2 ^ 2 := by rw [h2B]
    rw [dist_sq_eq_dot] at e1A e1B e2A e2B
    simp only [dot, PiLp.sub_apply] at e1A e1B e2A e2B ⊢
    linarith
  have d1AC : dot (C - A) (O1 - O2) = 0 := by
    have e1A : dist O1 A ^ 2 = r1 ^ 2 := by rw [h1A]
    have e1C : dist O1 C ^ 2 = r1 ^ 2 := by rw [h1C]
    have e2A : dist O2 A ^ 2 = r2 ^ 2 := by rw [h2A]
    have e2C : dist O2 C ^ 2 = r2 ^ 2 := by rw [h2C]
    rw [dist_sq_eq_dot] at e1A e1C e2A e2C
    simp only [dot, PiLp.sub_apply] at e1A e1C e2A e2C ⊢
    linarith
  have hO : O1 = O2 := by
    by_contra hne
    have hsub : O1 - O2 ≠ 0 := sub_ne_zero.mpr hne
    exact hnc (dot_eq_zero_collinear hsub d1AB d1AC)
  refine ⟨hO, ?_⟩
  subst hO
  linarith [h1A, h2A]

private lemma orthocentre_eq {O : Plane} {r : ℝ} {A B C H : Plane}
    (hnc : noncollinear A B C)
    (hO : isCircumcircle O r A B C)
    (hH : isOrthocentre H A B C) :
    H = A + B + C - (2 : ℝ) • O := by
  rcases hO with ⟨_, hOA, hOB, hOC⟩
  rcases hH with ⟨hHA, hHB, _⟩
  have eA : dot (A - O) (A - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hOA]
  have eB : dot (B - O) (B - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hOB]
  have eC : dot (C - O) (C - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hOC]
  let H' := A + B + C - (2 : ℝ) • O
  have d1 : dot (H - H') (C - B) = 0 := by
    simp only [H', dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at eB eC hHA ⊢
    linarith
  have d2 : dot (H - H') (A - C) = 0 := by
    simp only [H', dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at eA eC hHB ⊢
    linarith
  by_contra hne
  have hsub : H - H' ≠ 0 := sub_ne_zero.mpr hne
  have hcr : cross (C - B) (A - C) = 0 := by
    apply dot_eq_zero_collinear hsub
    · simp only [dot] at d1 ⊢; linarith
    · simp only [dot] at d2 ⊢; linarith
  apply hnc
  simp only [cross, PiLp.sub_apply] at hcr ⊢
  linarith

private lemma H_ne_F_of_acute {A B C H F : Plane}
    (hac : acuteTriangle A B C)
    (hH : isOrthocentre H A B C)
    (hFline : onLine B C F)
    (_hFperp : dot (A - F) (C - B) = 0) : H ≠ F := by
  intro hHF
  subst hHF
  rcases hac with ⟨_, _, hB, hC⟩
  rcases hH with ⟨hHA, hHB, _⟩
  rcases hFline with ⟨t, ht⟩
  have h1 : t * dot (A - C) (B - C) = 0 := by
    simp only [dot, PiLp.sub_apply] at hHB ht ⊢
    rw [ht] at hHB
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hHB
    linarith
  have ht0 : t = 0 := (mul_eq_zero.mp h1).resolve_right (ne_of_gt hC)
  rw [ht0] at ht
  have hHB0 : H = B := by
    rw [ht]
    ext i; fin_cases i <;> simp
  rw [hHB0] at hHA
  simp only [dot, PiLp.sub_apply] at hHA hB
  linarith

private lemma F_ne_M_of_dist_gt {A B C F M : Plane}
    (hgt : dist A B > dist A C)
    (hFperp : dot (A - F) (C - B) = 0)
    (hM : M = midpoint B C) : F ≠ M := by
  intro hFM
  rw [hFM, hM] at hFperp
  have hAB : dist A B ^ 2 = dot (A - B) (A - B) := dist_sq_eq_dot A B
  have hAC : dist A C ^ 2 = dot (A - C) (A - C) := dist_sq_eq_dot A C
  have heq : dist A B ^ 2 = dist A C ^ 2 := by
    rw [hAB, hAC]
    simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hFperp ⊢
    linarith
  have hnonnegB : 0 ≤ dist A B := dist_nonneg
  have hnonnegC : 0 ≤ dist A C := dist_nonneg
  nlinarith

private lemma M_ne_O_of_acute {A B C O M : Plane} {r : ℝ}
    (hac : acuteTriangle A B C)
    (hO : isCircumcircle O r A B C)
    (hM : M = midpoint B C) : M ≠ O := by
  intro hMO
  rcases hac with ⟨_, hA, _, _⟩
  rcases hO with ⟨_, hOA, hOB, hOC⟩
  have eA : dot (A - O) (A - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hOA]
  have eC : dot (C - O) (C - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hOC]
  have hMO' : B + C = (2 : ℝ) • O := by
    rw [hM, midpoint] at hMO
    ext i
    have hi := congr_arg (fun p : Plane => p i) hMO
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hi ⊢
    linarith
  have h0 : B 0 + C 0 = 2 * O 0 := by
    have hi := congr_arg (fun p : Plane => p 0) hMO'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    exact hi
  have h1 : B 1 + C 1 = 2 * O 1 := by
    have hi := congr_arg (fun p : Plane => p 1) hMO'
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
    exact hi
  have hdot0 : dot (B - A) (C - A) = 0 := by
    simp only [dot, PiLp.sub_apply] at eA eC ⊢
    have id0 : (B 0 - A 0) * (C 0 - A 0) + (B 1 - A 1) * (C 1 - A 1) =
        ((A 0 - O 0) * (A 0 - O 0) + (A 1 - O 1) * (A 1 - O 1)) -
        ((C 0 - O 0) * (C 0 - O 0) + (C 1 - O 1) * (C 1 - O 1)) +
        (B 0 + C 0 - 2 * O 0) * (C 0 - A 0) +
        (B 1 + C 1 - 2 * O 1) * (C 1 - A 1) := by ring
    rw [id0, eA, eC, h0, h1]
    ring
  linarith

private lemma E_on_circumcircle {A B C O F H : Plane} {r : ℝ}
    (hOA : dot (A - O) (A - O) = r ^ 2)
    (hOB : dot (B - O) (B - O) = r ^ 2)
    (hOC : dot (C - O) (C - O) = r ^ 2)
    (hH : H = A + B + C - (2 : ℝ) • O)
    (hFline : onLine B C F)
    (hFperp : dot (A - F) (C - B) = 0) :
    dot ((2 : ℝ) • F - H - O) ((2 : ℝ) • F - H - O) = r ^ 2 := by
  rcases hFline with ⟨t, ht⟩
  have ht0 : F 0 = (1 - t) * B 0 + t * C 0 := by
    have hi := congr_arg (fun p : Plane => p 0) ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have ht1 : F 1 = (1 - t) * B 1 + t * C 1 := by
    have hi := congr_arg (fun p : Plane => p 1) ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have hH0 : H 0 = A 0 + B 0 + C 0 - 2 * O 0 := by
    have hi := congr_arg (fun p : Plane => p 0) hH
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have hH1 : H 1 = A 1 + B 1 + C 1 - 2 * O 1 := by
    have hi := congr_arg (fun p : Plane => p 1) hH
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hOA hOB hOC hFperp ⊢
  rw [hH0, hH1, ht0, ht1]
  rw [ht0, ht1] at hFperp
  have key : (2 * ((1 - t) * B 0 + t * C 0) - (A 0 + B 0 + C 0 - 2 * O 0) - O 0) *
        (2 * ((1 - t) * B 0 + t * C 0) - (A 0 + B 0 + C 0 - 2 * O 0) - O 0) +
      (2 * ((1 - t) * B 1 + t * C 1) - (A 1 + B 1 + C 1 - 2 * O 1) - O 1) *
        (2 * ((1 - t) * B 1 + t * C 1) - (A 1 + B 1 + C 1 - 2 * O 1) - O 1) -
      ((A 0 - O 0) * (A 0 - O 0) + (A 1 - O 1) * (A 1 - O 1)) =
      (2 * t - 1) * (
        ((B 0 - O 0) * (B 0 - O 0) + (B 1 - O 1) * (B 1 - O 1) -
          ((C 0 - O 0) * (C 0 - O 0) + (C 1 - O 1) * (C 1 - O 1))) -
        2 * ((A 0 - ((1 - t) * B 0 + t * C 0)) * (C 0 - B 0) +
          (A 1 - ((1 - t) * B 1 + t * C 1)) * (C 1 - B 1))) := by ring
  rw [hOB, hOC, sub_self, hFperp] at key
  linarith

private lemma HEA'_perp_of_H {A B C O F H : Plane}
    (hH : H = A + B + C - (2 : ℝ) • O)
    (hFline : onLine B C F)
    (hHF_perp : dot (H - F) (C - B) = 0) :
    dot (H - ((2 : ℝ) • F - H)) (((2 : ℝ) • O - A) - ((2 : ℝ) • F - H)) = 0 := by
  rcases hFline with ⟨t, ht⟩
  have ht0 : F 0 = (1 - t) * B 0 + t * C 0 := by
    have hi := congr_arg (fun p : Plane => p 0) ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have ht1 : F 1 = (1 - t) * B 1 + t * C 1 := by
    have hi := congr_arg (fun p : Plane => p 1) ht
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have hH0 : H 0 = A 0 + B 0 + C 0 - 2 * O 0 := by
    have hi := congr_arg (fun p : Plane => p 0) hH
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have hH1 : H 1 = A 1 + B 1 + C 1 - 2 * O 1 := by
    have hi := congr_arg (fun p : Plane => p 1) hH
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  simp only [dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hHF_perp ⊢
  rw [hH0, hH1, ht0, ht1] at hHF_perp ⊢
  have key : (A 0 + B 0 + C 0 - 2 * O 0 - (2 * ((1 - t) * B 0 + t * C 0) - (A 0 + B 0 + C 0 - 2 * O 0))) *
      (2 * O 0 - A 0 - (2 * ((1 - t) * B 0 + t * C 0) - (A 0 + B 0 + C 0 - 2 * O 0))) +
      (A 1 + B 1 + C 1 - 2 * O 1 - (2 * ((1 - t) * B 1 + t * C 1) - (A 1 + B 1 + C 1 - 2 * O 1))) *
      (2 * O 1 - A 1 - (2 * ((1 - t) * B 1 + t * C 1) - (A 1 + B 1 + C 1 - 2 * O 1))) =
      2 * (1 - 2 * t) * ((A 0 + B 0 + C 0 - 2 * O 0 - ((1 - t) * B 0 + t * C 0)) * (C 0 - B 0) +
      (A 1 + B 1 + C 1 - 2 * O 1 - ((1 - t) * B 1 + t * C 1)) * (C 1 - B 1)) := by ring
  rw [key, hHF_perp, mul_zero]

private lemma radical_pow_eq {O Q K H R : Plane} {r v : ℝ}
    (hOQ : dot (Q - O) (Q - O) = r ^ 2)
    (hOK : dot (K - O) (K - O) = r ^ 2)
    (hKrt : dot (H - K) (Q - K) = 0)
    (hv : v = dot (Q - H) (Q - H) / dot (K - Q) (K - Q))
    (hKQ : dot (K - Q) (K - Q) ≠ 0)
    (hR : R = Q + v • (K - Q)) :
    dot (R - H) (Q - H) = 0 ∧
    dot (R - O) (R - O) - r ^ 2 = dot (R - H) (R - H) ∧
    dot (H - K) (R - K) = 0 := by
  have hR0 : R 0 = Q 0 + v * (K 0 - Q 0) := by
    rw [hR]; simp [PiLp.add_apply, PiLp.smul_apply]
  have hR1 : R 1 = Q 1 + v * (K 1 - Q 1) := by
    rw [hR]; simp [PiLp.add_apply, PiLp.smul_apply]
  have hv_eq : dot (Q - H) (Q - H) = v * dot (K - Q) (K - Q) := by
    rw [hv]; field_simp
  have hkqh : dot (K - Q) (Q - H) = - dot (K - Q) (K - Q) := by
    simp only [dot, PiLp.sub_apply] at hKrt ⊢; linarith
  have hqk_dot : 2 * dot (Q - O) (K - Q) = - dot (K - Q) (K - Q) := by
    simp only [dot, PiLp.sub_apply] at hOQ hOK ⊢; linarith
  have h1 : dot (R - H) (Q - H) = 0 := by
    simp only [dot, PiLp.sub_apply, hR0, hR1] at hv_eq hkqh ⊢
    have id1 : (Q 0 + v * (K 0 - Q 0) - H 0) * (Q 0 - H 0) +
        (Q 1 + v * (K 1 - Q 1) - H 1) * (Q 1 - H 1) =
        ((Q 0 - H 0) * (Q 0 - H 0) + (Q 1 - H 1) * (Q 1 - H 1)) +
        v * ((K 0 - Q 0) * (Q 0 - H 0) + (K 1 - Q 1) * (Q 1 - H 1)) := by ring
    rw [id1, hv_eq, hkqh]; ring
  have h2 : dot (R - O) (R - O) - r ^ 2 = dot (R - H) (R - H) := by
    simp only [dot, PiLp.sub_apply, hR0, hR1] at hOQ hqk_dot hv_eq hkqh ⊢
    have idL : (Q 0 + v * (K 0 - Q 0) - O 0) * (Q 0 + v * (K 0 - Q 0) - O 0) +
        (Q 1 + v * (K 1 - Q 1) - O 1) * (Q 1 + v * (K 1 - Q 1) - O 1) - r ^ 2 =
        ((Q 0 - O 0) * (Q 0 - O 0) + (Q 1 - O 1) * (Q 1 - O 1) - r ^ 2) +
        v * (2 * ((Q 0 - O 0) * (K 0 - Q 0) + (Q 1 - O 1) * (K 1 - Q 1))) +
        v ^ 2 * ((K 0 - Q 0) * (K 0 - Q 0) + (K 1 - Q 1) * (K 1 - Q 1)) := by ring
    have idR : (Q 0 + v * (K 0 - Q 0) - H 0) * (Q 0 + v * (K 0 - Q 0) - H 0) +
        (Q 1 + v * (K 1 - Q 1) - H 1) * (Q 1 + v * (K 1 - Q 1) - H 1) =
        ((Q 0 - H 0) * (Q 0 - H 0) + (Q 1 - H 1) * (Q 1 - H 1)) +
        2 * v * ((Q 0 - H 0) * (K 0 - Q 0) + (Q 1 - H 1) * (K 1 - Q 1)) +
        v ^ 2 * ((K 0 - Q 0) * (K 0 - Q 0) + (K 1 - Q 1) * (K 1 - Q 1)) := by ring
    rw [idL, hOQ, sub_self, zero_add, hqk_dot, idR, hv_eq]
    have hkqh' : (Q 0 - H 0) * (K 0 - Q 0) + (Q 1 - H 1) * (K 1 - Q 1) =
        -((K 0 - Q 0) * (K 0 - Q 0) + (K 1 - Q 1) * (K 1 - Q 1)) := by linarith
    rw [hkqh']
    ring
  have h3 : dot (H - K) (R - K) = 0 := by
    simp only [dot, PiLp.sub_apply, hR0, hR1] at hKrt ⊢
    have id3 : (H 0 - K 0) * (Q 0 + v * (K 0 - Q 0) - K 0) +
        (H 1 - K 1) * (Q 1 + v * (K 1 - Q 1) - K 1) =
        (1 - v) * ((H 0 - K 0) * (Q 0 - K 0) + (H 1 - K 1) * (Q 1 - K 1)) := by ring
    rw [id3, hKrt, mul_zero]
  exact ⟨h1, h2, h3⟩

private lemma O1_is_circumcircle {H Q K : Plane}
    (hHQ : H ≠ Q) (hKrt : dot (H - K) (Q - K) = 0) :
    isCircumcircle (midpoint H Q) (dist (midpoint H Q) H) K Q H := by
  let O1 := midpoint H Q
  let r1 := dist O1 H
  have hr1_pos : 0 < r1 := by
    rw [dist_pos]
    intro hO1H
    apply hHQ
    have h0 : dot (O1 - H) (O1 - H) = 0 := by rw [hO1H, sub_self]; simp [dot]
    have h1 : dot (H - Q) (H - Q) = 0 := by
      simp only [O1, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 ⊢
      linarith
    exact sub_eq_zero.mp (dot_self_eq_zero.mp h1)
  have hO1Q : dist O1 Q = r1 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    simp only [O1, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hO1K : dist O1 K = r1 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    simp only [O1, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hKrt ⊢
    linarith
  exact ⟨hr1_pos, hO1K, hO1Q, rfl⟩

private lemma R_on_EA'_perp {A B C O H F M Q R : Plane} {r : ℝ}
    (hOA : dot (A - O) (A - O) = r ^ 2)
    (hOB : dot (B - O) (B - O) = r ^ 2)
    (hOC : dot (C - O) (C - O) = r ^ 2)
    (hH : H = A + B + C - (2 : ℝ) • O)
    (hFline : onLine B C F)
    (hFperp : dot (A - F) (C - B) = 0)
    (hM : M = midpoint B C)
    (hFM : F ≠ M)
    (hMO : M ≠ O)
    (hHF_perp : dot (H - F) (C - B) = 0)
    (hPow_Gamma : dot (R - O) (R - O) - r ^ 2 = dot (R - H) (R - H))
    (hRH_QH : dot (R - H) (Q - H) = 0)
    (hAQ : A ≠ Q)
    (hHQ : H ≠ Q)
    (hQrt : dot (H - Q) (A - Q) = 0)
    (hOQ : dot (Q - O) (Q - O) = r ^ 2) :
    dot (R - H) (((2 : ℝ) • O - A) - H) = 0 ∧
    dot (H - ((2 : ℝ) • F - H)) (R - ((2 : ℝ) • F - H)) = 0 ∧
    cross (((2 : ℝ) • O - A) - H) (Q - H) = 0 := by
  let A' : Plane := (2 : ℝ) • O - A
  let E : Plane := (2 : ℝ) • F - H
  have hM_mid_HA' : M = midpoint H A' := by
    rw [hM, hH]
    ext i
    fin_cases i <;> simp [midpoint, A', PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  have hE_dot : dot (E - O) (E - O) = r ^ 2 :=
    E_on_circumcircle hOA hOB hOC hH hFline hFperp
  have hEA'_ne : E ≠ A' := by
    intro hEA'
    apply hFM
    have h2F : (2 : ℝ) • F = H + A' := by
      have : (2 : ℝ) • F - H = A' := hEA'
      ext i; have hi := congr_arg (fun p : Plane => p i) this
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [hM_mid_HA', midpoint, ← h2F]
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hHEA'_perp : dot (H - E) (A' - E) = 0 :=
    HEA'_perp_of_H hH hFline hHF_perp
  have hA'Q_perp : dot (A' - Q) (A - Q) = 0 := by
    simp only [A', dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hOA hOQ ⊢
    linarith
  have hQH_A'_col : cross (A' - H) (Q - H) = 0 := by
    have hc := dot_eq_zero_collinear (sub_ne_zero.mpr hAQ) hA'Q_perp hQrt
    simp only [cross, PiLp.sub_apply] at hc ⊢
    linarith
  obtain ⟨α, hα⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hHQ.symm) hQH_A'_col
  have hRH_A'H : dot (R - H) (A' - H) = 0 := by
    have h0 : A' 0 - H 0 = α * (Q 0 - H 0) := by
      have hi := congr_arg (fun p : Plane => p 0) hα
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    have h1 : A' 1 - H 1 = α * (Q 1 - H 1) := by
      have hi := congr_arg (fun p : Plane => p 1) hα
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    simp only [dot, PiLp.sub_apply] at hRH_QH ⊢
    rw [h0, h1]
    have : (R 0 - H 0) * (α * (Q 0 - H 0)) + (R 1 - H 1) * (α * (Q 1 - H 1)) =
        α * ((R 0 - H 0) * (Q 0 - H 0) + (R 1 - H 1) * (Q 1 - H 1)) := by ring
    rw [this, hRH_QH, mul_zero]
  have hPow_EA'H_R : dot (R - H) (R - A') = dot (R - H) (R - H) := by
    simp only [dot, PiLp.sub_apply] at hRH_A'H ⊢
    linarith
  have hR_on_EA' : cross (R - E) (A' - E) = 0 := by
    have hM0 : 2 * M 0 = H 0 + A' 0 := by
      have hi := congr_arg (fun p : Plane => p 0) hM_mid_HA'
      simp only [midpoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
    have hM1 : 2 * M 1 = H 1 + A' 1 := by
      have hi := congr_arg (fun p : Plane => p 1) hM_mid_HA'
      simp only [midpoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; linarith
    have h1 : dot (R - E) (M - O) = 0 := by
      simp only [dot, PiLp.sub_apply] at hPow_Gamma hPow_EA'H_R hE_dot hHEA'_perp ⊢
      have id1 : 2 * ((R 0 - E 0) * (M 0 - O 0) + (R 1 - E 1) * (M 1 - O 1)) =
          ((R 0 - O 0) * (R 0 - O 0) + (R 1 - O 1) * (R 1 - O 1) - r ^ 2) -
          ((R 0 - H 0) * (R 0 - A' 0) + (R 1 - H 1) * (R 1 - A' 1)) -
          ((E 0 - O 0) * (E 0 - O 0) + (E 1 - O 1) * (E 1 - O 1) - r ^ 2) +
          ((H 0 - E 0) * (A' 0 - E 0) + (H 1 - E 1) * (A' 1 - E 1)) +
          (R 0 - E 0) * (2 * M 0 - (H 0 + A' 0)) +
          (R 1 - E 1) * (2 * M 1 - (H 1 + A' 1)) := by ring
      rw [hPow_Gamma, hPow_EA'H_R, hE_dot, hHEA'_perp, hM0, hM1] at id1
      linarith
    have h2 : dot (A' - E) (M - O) = 0 := by
      have hA'_dot : dot (A' - O) (A' - O) = r ^ 2 := by
        simp only [A', dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hOA ⊢
        linarith
      simp only [dot, PiLp.sub_apply] at hA'_dot hE_dot hHEA'_perp ⊢
      have id2 : 2 * ((A' 0 - E 0) * (M 0 - O 0) + (A' 1 - E 1) * (M 1 - O 1)) =
          ((A' 0 - O 0) * (A' 0 - O 0) + (A' 1 - O 1) * (A' 1 - O 1) - r ^ 2) -
          ((E 0 - O 0) * (E 0 - O 0) + (E 1 - O 1) * (E 1 - O 1) - r ^ 2) +
          ((H 0 - E 0) * (A' 0 - E 0) + (H 1 - E 1) * (A' 1 - E 1)) +
          (A' 0 - E 0) * (2 * M 0 - (H 0 + A' 0)) +
          (A' 1 - E 1) * (2 * M 1 - (H 1 + A' 1)) := by ring
      rw [hA'_dot, hE_dot, hHEA'_perp, hM0, hM1] at id2
      linarith
    exact dot_eq_zero_collinear (sub_ne_zero.mpr hMO) h1 h2
  obtain ⟨β, hβ⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hEA'_ne.symm) hR_on_EA'
  have hHER_perp : dot (H - E) (R - E) = 0 := by
    have h0 : R 0 - E 0 = β * (A' 0 - E 0) := by
      have hi := congr_arg (fun p : Plane => p 0) hβ
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    have h1 : R 1 - E 1 = β * (A' 1 - E 1) := by
      have hi := congr_arg (fun p : Plane => p 1) hβ
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    simp only [dot, PiLp.sub_apply] at hHEA'_perp ⊢
    rw [h0, h1]
    have : (H 0 - E 0) * (β * (A' 0 - E 0)) + (H 1 - E 1) * (β * (A' 1 - E 1)) =
        β * ((H 0 - E 0) * (A' 0 - E 0) + (H 1 - E 1) * (A' 1 - E 1)) := by ring
    rw [this, hHEA'_perp, mul_zero]
  exact ⟨hRH_A'H, hHER_perp, hQH_A'_col⟩

private lemma S_power_eq {B C F H M Q K R : Plane} {v : ℝ}
    (hBC : B ≠ C)
    (hFline : onLine B C F)
    (hM : M = midpoint B C)
    (hHF : H ≠ F)
    (hHF_perp : dot (H - F) (C - B) = 0)
    (hKrt : dot (H - K) (Q - K) = 0)
    (hv : v = dot (Q - H) (Q - H) / dot (K - Q) (K - Q))
    (hKQ : dot (K - Q) (K - Q) ≠ 0)
    (hR : R = Q + v • (K - Q))
    (hRH_A'H : dot (R - H) ((2 : ℝ) • midpoint B C - H - H) = 0)
    (hHER_perp : dot (H - ((2 : ℝ) • F - H)) (R - ((2 : ℝ) • F - H)) = 0)
    (hHKR_perp : dot (H - K) (R - K) = 0) :
    let S := midpoint H R
    (∃ tS : ℝ, S - F = tS • (C - B)) ∧
    dot (midpoint H Q - K) (K - S) = 0 ∧
    dot (K - S) (K - S) = dot (F - S) (M - S) := by
  let S := midpoint H R
  let E := (2 : ℝ) • F - H
  have hSH_SE : dot (S - H) (S - H) = dot (S - E) (S - E) := by
    simp only [S, E, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hHER_perp ⊢
    linarith
  have hSF_HF : dot (S - F) (H - F) = 0 := by
    simp only [E, dot, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hSH_SE ⊢
    linarith
  have hS_on_BC : cross (S - F) (C - B) = 0 := by
    have hCB_HF : dot (C - B) (H - F) = 0 := by
      simp only [dot, PiLp.sub_apply] at hHF_perp ⊢; linarith
    exact dot_eq_zero_collinear (sub_ne_zero.mpr hHF) hSF_HF hCB_HF
  obtain ⟨tS, htS⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hBC.symm) hS_on_BC
  have hO1K_KS : dot (midpoint H Q - K) (K - S) = 0 := by
    have hR0 : R 0 = Q 0 + v * (K 0 - Q 0) := by rw [hR]; simp [PiLp.add_apply, PiLp.smul_apply]
    have hR1 : R 1 = Q 1 + v * (K 1 - Q 1) := by rw [hR]; simp [PiLp.add_apply, PiLp.smul_apply]
    have hv_eq : dot (Q - H) (Q - H) = v * dot (K - Q) (K - Q) := by rw [hv]; field_simp
    simp only [S, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hR0, hR1] at hKrt hv_eq ⊢
    have id3 : 4 * ((1 / 2 * (H 0 + Q 0) - K 0) * (K 0 - 1 / 2 * (H 0 + (Q 0 + v * (K 0 - Q 0)))) +
        (1 / 2 * (H 1 + Q 1) - K 1) * (K 1 - 1 / 2 * (H 1 + (Q 1 + v * (K 1 - Q 1))))) =
        -((Q 0 - H 0) * (Q 0 - H 0) + (Q 1 - H 1) * (Q 1 - H 1) -
          v * ((K 0 - Q 0) * (K 0 - Q 0) + (K 1 - Q 1) * (K 1 - Q 1))) +
        (v - 4) * ((H 0 - K 0) * (Q 0 - K 0) + (H 1 - K 1) * (Q 1 - K 1)) := by ring
    rw [hv_eq, sub_self, hKrt, mul_zero, neg_zero, add_zero] at id3
    linarith
  have hKS_HS : dot (K - S) (K - S) = dot (H - S) (H - S) := by
    simp only [S, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hHKR_perp ⊢
    linarith
  have hSH_MH : dot (S - H) (M - H) = 0 := by
    simp only [S, hM, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hRH_A'H ⊢
    linarith
  have hHF_FM : dot (H - F) (F - M) = 0 := by
    rcases hFline with ⟨t, ht⟩
    have ht0 : F 0 = (1 - t) * B 0 + t * C 0 := by
      have hi := congr_arg (fun p : Plane => p 0) ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    have ht1 : F 1 = (1 - t) * B 1 + t * C 1 := by
      have hi := congr_arg (fun p : Plane => p 1) ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    simp only [hM, midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hHF_perp ⊢
    rw [ht0, ht1] at hHF_perp ⊢
    have id5 : (H 0 - ((1 - t) * B 0 + t * C 0)) * ((1 - t) * B 0 + t * C 0 - 1 / 2 * (B 0 + C 0)) +
        (H 1 - ((1 - t) * B 1 + t * C 1)) * ((1 - t) * B 1 + t * C 1 - 1 / 2 * (B 1 + C 1)) =
        (t - 1 / 2) * ((H 0 - ((1 - t) * B 0 + t * C 0)) * (C 0 - B 0) +
        (H 1 - ((1 - t) * B 1 + t * C 1)) * (C 1 - B 1)) := by ring
    rw [id5, hHF_perp, mul_zero]
  have hHF_FS : dot (H - F) (F - S) = 0 := by
    have h0 : S 0 - F 0 = tS * (C 0 - B 0) := by
      have hi := congr_arg (fun p : Plane => p 0) htS
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    have h1 : S 1 - F 1 = tS * (C 1 - B 1) := by
      have hi := congr_arg (fun p : Plane => p 1) htS
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    simp only [dot, PiLp.sub_apply] at hHF_perp ⊢
    have id6 : (H 0 - F 0) * (F 0 - S 0) + (H 1 - F 1) * (F 1 - S 1) =
        - tS * ((H 0 - F 0) * (C 0 - B 0) + (H 1 - F 1) * (C 1 - B 1)) := by
      rw [show F 0 - S 0 = - (S 0 - F 0) by ring, show F 1 - S 1 = - (S 1 - F 1) by ring, h0, h1]; ring
    rw [id6, hHF_perp, mul_zero]
  have hSK_SF_SM : dot (K - S) (K - S) = dot (F - S) (M - S) := by
    simp only [dot, PiLp.sub_apply] at hKS_HS hSH_MH hHF_FM hHF_FS ⊢
    linarith
  exact ⟨⟨tS, htS⟩, hO1K_KS, hSK_SF_SM⟩

private lemma O2_tangent_lemma {B C F M H Q K O S : Plane} {r r1 tS : ℝ}
    (hBC : B ≠ C)
    (hKB : K ≠ B) (hKC : K ≠ C)
    (hHQ : H ≠ Q)
    (hHF : H ≠ F)
    (hFM : F ≠ M)
    (hFline : onLine B C F)
    (hM : M = midpoint B C)
    (hOB : dot (B - O) (B - O) = r ^ 2)
    (hOC : dot (C - O) (C - O) = r ^ 2)
    (hOQ : dot (Q - O) (Q - O) = r ^ 2)
    (hOK : dot (K - O) (K - O) = r ^ 2)
    (hHF_perp : dot (H - F) (C - B) = 0)
    (hM_col : cross ((2 : ℝ) • midpoint B C - H - H) (Q - H) = 0)
    (hr1 : isCircumcircle (midpoint H Q) r1 K Q H)
    (hS_BC : S - F = tS • (C - B))
    (hO1K_KS : dot (midpoint H Q - K) (K - S) = 0)
    (hSK_SF_SM : dot (K - S) (K - S) = dot (F - S) (M - S)) :
    ∃ (O2 : Plane) (r2 : ℝ),
      isCircumcircle O2 r2 F K M ∧
      tangentCircles (midpoint H Q) r1 O2 r2 := by
  let O1 := midpoint H Q
  rcases hr1 with ⟨hr1_pos, hO1K, hO1Q, hO1H⟩
  have hMF_BC : cross (M - F) (C - B) = 0 := by
    rcases hFline with ⟨t, ht⟩
    have ht0 : F 0 = (1 - t) * B 0 + t * C 0 := by
      have hi := congr_arg (fun p : Plane => p 0) ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    have ht1 : F 1 = (1 - t) * B 1 + t * C 1 := by
      have hi := congr_arg (fun p : Plane => p 1) ht
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
    simp only [hM, midpoint, cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ht0, ht1]
    ring
  obtain ⟨tMF, htMF⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hBC.symm) hMF_BC
  have htMF_ne : tMF ≠ 0 := by
    intro h0
    apply hFM
    rw [h0, zero_smul] at htMF
    exact (sub_eq_zero.mp htMF).symm
  have hO1K_MF_ne : dot (O1 - K) (M - F) ≠ 0 := by
    intro h0
    have hO1K_CB : dot (O1 - K) (C - B) = 0 := by
      have m0 : M 0 - F 0 = tMF * (C 0 - B 0) := by
        have hi := congr_arg (fun p : Plane => p 0) htMF
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      have m1 : M 1 - F 1 = tMF * (C 1 - B 1) := by
        have hi := congr_arg (fun p : Plane => p 1) htMF
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      simp only [dot, PiLp.sub_apply] at h0 ⊢
      rw [m0, m1] at h0
      have id7 : tMF * ((O1 0 - K 0) * (C 0 - B 0) + (O1 1 - K 1) * (C 1 - B 1)) = 0 := by linarith
      exact (mul_eq_zero.mp id7).resolve_left htMF_ne
    have hO1K_ne : O1 - K ≠ 0 := by
      intro h
      have : r1 = 0 := by rw [← hO1K, dist_eq_zero.mpr (sub_eq_zero.mp h)]
      linarith
    have hKS_CB : cross (K - S) (C - B) = 0 := by
      apply dot_eq_zero_collinear hO1K_ne
      · simp only [dot, PiLp.sub_apply] at hO1K_KS ⊢; linarith
      · simp only [dot, PiLp.sub_apply] at hO1K_CB ⊢; linarith
    obtain ⟨tKS, htKS⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hBC.symm) hKS_CB
    rcases hFline with ⟨tF, htF⟩
    let tK := tF + tS + tKS
    have hK_BC : K = (1 - tK) • B + tK • C := by
      ext i
      have iF := congr_arg (fun p : Plane => p i) htF
      have iS := congr_arg (fun p : Plane => p i) hS_BC
      have iK := congr_arg (fun p : Plane => p i) htKS
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at iF iS iK ⊢
      dsimp [tK]
      linarith
    have hK_eq : tK * (tK - 1) * dot (C - B) (C - B) = 0 := by
      have k0 : K 0 = (1 - tK) * B 0 + tK * C 0 := by
        have hi := congr_arg (fun p : Plane => p 0) hK_BC
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      have k1 : K 1 = (1 - tK) * B 1 + tK * C 1 := by
        have hi := congr_arg (fun p : Plane => p 1) hK_BC
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      simp only [dot, PiLp.sub_apply] at hOK hOB hOC ⊢
      rw [k0, k1] at hOK
      have id8 : ((1 - tK) * B 0 + tK * C 0 - O 0) * ((1 - tK) * B 0 + tK * C 0 - O 0) +
          ((1 - tK) * B 1 + tK * C 1 - O 1) * ((1 - tK) * B 1 + tK * C 1 - O 1) -
          (1 - tK) * ((B 0 - O 0) * (B 0 - O 0) + (B 1 - O 1) * (B 1 - O 1)) -
          tK * ((C 0 - O 0) * (C 0 - O 0) + (C 1 - O 1) * (C 1 - O 1)) =
          tK * (tK - 1) * ((C 0 - B 0) * (C 0 - B 0) + (C 1 - B 1) * (C 1 - B 1)) := by ring
      rw [hOK, hOB, hOC] at id8
      linarith
    have hCB_pos : 0 < dot (C - B) (C - B) := dot_self_pos (sub_ne_zero.mpr hBC.symm)
    have htK01 : tK = 0 ∨ tK = 1 := by
      have := (mul_eq_zero.mp hK_eq).resolve_right (ne_of_gt hCB_pos)
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases htK01 with h0' | h1'
    · apply hKB; rw [hK_BC, h0']; ext i; simp
    · apply hKC; rw [hK_BC, h1']; ext i; simp
  let u : ℝ := dot (midpoint F M - K) (M - F) / dot (O1 - K) (M - F)
  let O2 : Plane := K + u • (O1 - K)
  have hO2_perp : dot (O2 - midpoint F M) (M - F) = 0 := by
    have h0 : O2 0 = K 0 + u * (O1 0 - K 0) := by simp [O2, PiLp.add_apply, PiLp.smul_apply]
    have h1 : O2 1 = K 1 + u * (O1 1 - K 1) := by simp [O2, PiLp.add_apply, PiLp.smul_apply]
    have h_dot_eq : dot (O2 - midpoint F M) (M - F) =
        u * dot (O1 - K) (M - F) - dot (midpoint F M - K) (M - F) := by
      simp only [dot, PiLp.sub_apply, h0, h1]; ring
    rw [h_dot_eq]
    dsimp [u]
    rw [div_mul_cancel₀ _ hO1K_MF_ne, sub_self]
  have hO2F_O2M : dist O2 F = dist O2 M := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hO2_perp ⊢
    linarith
  have h0_MF : M 0 - F 0 = tMF * (C 0 - B 0) := by
    have hi := congr_arg (fun p : Plane => p 0) htMF
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have h1_MF : M 1 - F 1 = tMF * (C 1 - B 1) := by
    have hi := congr_arg (fun p : Plane => p 1) htMF
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have s0_SF : S 0 - F 0 = tS * (C 0 - B 0) := by
    have hi := congr_arg (fun p : Plane => p 0) hS_BC
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have s1_SF : S 1 - F 1 = tS * (C 1 - B 1) := by
    have hi := congr_arg (fun p : Plane => p 1) hS_BC
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
  have hO2M_O2K : dist O2 M = dist O2 K := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    have hO2_perp_MS : dot (O2 - midpoint F M) (M - S) = 0 := by
      simp only [dot, PiLp.sub_apply] at hO2_perp ⊢
      rw [h0_MF, h1_MF] at hO2_perp
      have hCB_perp : (O2 0 - midpoint F M 0) * (C 0 - B 0) +
          (O2 1 - midpoint F M 1) * (C 1 - B 1) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left htMF_ne
      have id9 : (O2 0 - midpoint F M 0) * (M 0 - S 0) + (O2 1 - midpoint F M 1) * (M 1 - S 1) =
          (tMF - tS) * ((O2 0 - midpoint F M 0) * (C 0 - B 0) +
            (O2 1 - midpoint F M 1) * (C 1 - B 1)) := by
        rw [show M 0 - S 0 = (M 0 - F 0) - (S 0 - F 0) by ring,
            show M 1 - S 1 = (M 1 - F 1) - (S 1 - F 1) by ring, h0_MF, h1_MF, s0_SF, s1_SF]; ring
      rw [id9, hCB_perp, mul_zero]
    have hO2K_KS : dot (O2 - K) (K - S) = 0 := by
      have h0 : O2 0 - K 0 = u * (O1 0 - K 0) := by simp [O2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
      have h1 : O2 1 - K 1 = u * (O1 1 - K 1) := by simp [O2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
      simp only [dot, PiLp.sub_apply] at hO1K_KS ⊢
      rw [h0, h1]
      have id10 : u * (O1 0 - K 0) * (K 0 - S 0) + u * (O1 1 - K 1) * (K 1 - S 1) =
          u * ((O1 0 - K 0) * (K 0 - S 0) + (O1 1 - K 1) * (K 1 - S 1)) := by ring
      rw [id10, hO1K_KS, mul_zero]
    simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hO2_perp_MS hO2K_KS hSK_SF_SM ⊢
    linarith
  have hu_ne_zero : u ≠ 0 := by
    intro hu0
    have hO2_eq_K : O2 = K := by simp [O2, hu0]
    rw [hO2_eq_K] at hO2F_O2M
    have heq : dist K F ^ 2 = dist K M ^ 2 := by rw [hO2F_O2M]
    rw [dist_sq_eq_dot, dist_sq_eq_dot] at heq
    have hK_mid : dot (K - midpoint F M) (M - F) = 0 := by
      simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq ⊢
      linarith
    have hMF_pos : 0 < dot (M - F) (M - F) := dot_self_pos (sub_ne_zero.mpr hFM.symm)
    have hK_mid_S : dot (K - midpoint F M) (midpoint F M - S) = 0 := by
      simp only [dot, PiLp.sub_apply] at hK_mid ⊢
      rw [h0_MF, h1_MF] at hK_mid
      have hCB_perp : (K 0 - midpoint F M 0) * (C 0 - B 0) +
          (K 1 - midpoint F M 1) * (C 1 - B 1) = 0 :=
        (mul_eq_zero.mp (by linarith)).resolve_left htMF_ne
      have hm0 : midpoint F M 0 - S 0 = (tMF / 2 - tS) * (C 0 - B 0) := by
        simp only [midpoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      have hm1 : midpoint F M 1 - S 1 = (tMF / 2 - tS) * (C 1 - B 1) := by
        simp only [midpoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      have id11 : (K 0 - midpoint F M 0) * (midpoint F M 0 - S 0) +
          (K 1 - midpoint F M 1) * (midpoint F M 1 - S 1) =
          (tMF / 2 - tS) * ((K 0 - midpoint F M 0) * (C 0 - B 0) +
            (K 1 - midpoint F M 1) * (C 1 - B 1)) := by
        rw [hm0, hm1]; ring
      rw [id11, hCB_perp, mul_zero]
    have h_contra : dot (K - midpoint F M) (K - midpoint F M) +
        dot (M - F) (M - F) / 4 = 0 := by
      simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hK_mid_S hSK_SF_SM ⊢
      linarith
    have hnonneg : 0 ≤ dot (K - midpoint F M) (K - midpoint F M) := by
      simp only [dot]; nlinarith
    linarith
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    have hO2_eq_O1 : O2 = O1 := by simp [O2, hu1]
    rw [hO2_eq_O1] at hO2M_O2K
    have hO1M : dist O1 M = r1 := by rw [hO2M_O2K, hO1K]
    have hHM_ne : H ≠ M := by
      intro hHM
      apply hHF
      rcases hFline with ⟨_, _⟩
      have hMF_perp : dot (M - F) (C - B) = 0 := by
        rw [← hHM]; simp only [dot, PiLp.sub_apply] at hHF_perp ⊢; linarith
      have : tMF * dot (C - B) (C - B) = 0 := by
        simp only [dot, PiLp.sub_apply] at hMF_perp ⊢
        rw [h0_MF, h1_MF] at hMF_perp; linarith
      have hCB_pos : 0 < dot (C - B) (C - B) := dot_self_pos (sub_ne_zero.mpr hBC.symm)
      have htMF0 : tMF = 0 := (mul_eq_zero.mp this).resolve_right (ne_of_gt hCB_pos)
      exact absurd htMF0 htMF_ne
    have hQM_ne : Q ≠ M := by
      intro hQM
      have hBC_pos : 0 < dot (B - C) (B - C) := dot_self_pos (sub_ne_zero.mpr hBC)
      rw [← hQM] at hM
      rw [hM] at hOQ
      simp only [midpoint, dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hOB hOC hOQ hBC_pos
      linarith
    obtain ⟨α2, hα2⟩ := eq_smul_of_cross_zero (sub_ne_zero.mpr hHQ.symm) hM_col
    have hM_col' : M - H = ((1 : ℝ) / 2 * α2) • (Q - H) := by
      rw [hM]
      ext i
      have hi := congr_arg (fun p : Plane => p i) hα2
      simp only [midpoint, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    let tM := (1 : ℝ) / 2 * α2
    have htM0 : tM ≠ 0 := by
      intro h0
      apply hHM_ne
      dsimp [tM] at h0
      rw [h0, zero_smul] at hM_col'
      exact (sub_eq_zero.mp hM_col').symm
    have htM1 : tM ≠ 1 := by
      intro h1
      apply hQM_ne
      dsimp [tM] at h1
      rw [h1, one_smul] at hM_col'
      have : M = Q := by
        ext i; have hi := congr_arg (fun p : Plane => p i) hM_col'
        simp only [PiLp.sub_apply] at hi; linarith
      exact this.symm
    have hO1_eq : tM * (tM - 1) * dot (Q - H) (Q - H) = 0 := by
      have eM : dot (O1 - M) (O1 - M) = r1 ^ 2 := by rw [← dist_sq_eq_dot, hO1M]
      have eH : dot (O1 - H) (O1 - H) = r1 ^ 2 := by rw [← dist_sq_eq_dot, hO1H]
      have eQ : dot (O1 - Q) (O1 - Q) = r1 ^ 2 := by rw [← dist_sq_eq_dot, hO1Q]
      have m0 : M 0 - H 0 = tM * (Q 0 - H 0) := by
        have hi := congr_arg (fun p : Plane => p 0) hM_col'
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      have m1 : M 1 - H 1 = tM * (Q 1 - H 1) := by
        have hi := congr_arg (fun p : Plane => p 1) hM_col'
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi; exact hi
      simp only [dot, PiLp.sub_apply] at eM eH eQ ⊢
      have hm0' : M 0 = H 0 + tM * (Q 0 - H 0) := by linarith
      have hm1' : M 1 = H 1 + tM * (Q 1 - H 1) := by linarith
      rw [hm0', hm1'] at eM
      have id12 : (O1 0 - (H 0 + tM * (Q 0 - H 0))) * (O1 0 - (H 0 + tM * (Q 0 - H 0))) +
          (O1 1 - (H 1 + tM * (Q 1 - H 1))) * (O1 1 - (H 1 + tM * (Q 1 - H 1))) -
          (1 - tM) * ((O1 0 - H 0) * (O1 0 - H 0) + (O1 1 - H 1) * (O1 1 - H 1)) -
          tM * ((O1 0 - Q 0) * (O1 0 - Q 0) + (O1 1 - Q 1) * (O1 1 - Q 1)) =
          tM * (tM - 1) * ((Q 0 - H 0) * (Q 0 - H 0) + (Q 1 - H 1) * (Q 1 - H 1)) := by ring
      rw [eM, eH, eQ] at id12
      linarith
    have hQH_pos : 0 < dot (Q - H) (Q - H) := dot_self_pos (sub_ne_zero.mpr hHQ.symm)
    have := (mul_eq_zero.mp hO1_eq).resolve_right (ne_of_gt hQH_pos)
    rcases mul_eq_zero.mp this with h0 | h1
    · exact htM0 h0
    · exact htM1 (sub_eq_zero.mp h1)
  let r2 : ℝ := |u| * r1
  have hr2_pos : 0 < r2 := mul_pos (abs_pos.mpr hu_ne_zero) hr1_pos
  have hO2K : dist O2 K = r2 := by
    have : O2 - K = u • (O1 - K) := by ext i; simp [O2, PiLp.sub_apply]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hO1K]
  have hO2M : dist O2 M = r2 := by rw [hO2M_O2K, hO2K]
  have hO2F : dist O2 F = r2 := by rw [hO2F_O2M, hO2M]
  have hO2_circ : isCircumcircle O2 r2 F K M := ⟨hr2_pos, hO2F, hO2K, hO2M⟩
  have hO1O2_ne : O1 ≠ O2 := by
    intro h
    apply hu_ne_one
    have hsub : (1 - u) • (O1 - K) = 0 := by
      ext i
      have hi := congr_arg (fun p : Plane => p i) h
      simp only [O2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
      linarith
    rcases smul_eq_zero.mp hsub with h1 | h2
    · linarith
    · exfalso; have : r1 = 0 := by rw [← hO1K, dist_eq_zero.mpr (sub_eq_zero.mp h2)]
      linarith
  have hdist_O1O2 : dist O1 O2 = |1 - u| * r1 := by
    have : O1 - O2 = (1 - u) • (O1 - K) := by
      ext i; simp [O2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, hO1K]
  have htang : tangentCircles O1 r1 O2 r2 := by
    refine ⟨hr1_pos, hr2_pos, Or.inl hO1O2_ne, ?_⟩
    rcases le_or_gt 0 u with hu_nonneg | hu_neg
    · right
      rw [hdist_O1O2]
      dsimp [r2]
      rw [abs_of_nonneg hu_nonneg]
      have : r1 - u * r1 = (1 - u) * r1 := by ring
      rw [this, abs_mul, abs_of_pos hr1_pos]
    · left
      rw [hdist_O1O2]
      dsimp [r2]
      rw [abs_of_neg hu_neg, abs_of_pos (by linarith : 0 < 1 - u)]
      ring
  exact ⟨O2, r2, hO2_circ, htang⟩

public theorem imo_2015_p3 : statement := by
  intro A B C H F M Q K hac hgt hH hFline hFperp hM hHQ hHK hcQ hcK hQrt hKrt hcyc
  have hnc : noncollinear A B C := hac.1
  rcases noncollinear_ne hnc with ⟨hAB_, hBC, hAC_⟩
  rcases cyclicOrder5_distinct hcyc with ⟨hAQ, hKQ, hKB, hKC⟩
  rcases hcQ with ⟨OQ, rQ, hrQ, hQA, hQB, hQC, hQQ⟩
  rcases hcK with ⟨OK, rK, hrK, hKA, hKB', hKC', hKK⟩
  have hOQ_circ : isCircumcircle OQ rQ A B C := ⟨hrQ, hQA, hQB, hQC⟩
  have hOK_circ : isCircumcircle OK rK A B C := ⟨hrK, hKA, hKB', hKC'⟩
  obtain ⟨hOeq, hreq⟩ := circumcircle_unique hnc hOQ_circ hOK_circ
  let O := OQ
  let r := rQ
  have hO_circ : isCircumcircle O r A B C := hOQ_circ
  have hOQ_dot : dot (Q - O) (Q - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hQQ]
  have hOK_dot : dot (K - O) (K - O) = r ^ 2 := by
    rw [← dist_sq_eq_dot, dist_comm]; dsimp [O, r]; rw [hOeq, hreq, hKK]
  have hOA_dot : dot (A - O) (A - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hQA]
  have hOB_dot : dot (B - O) (B - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hQB]
  have hOC_dot : dot (C - O) (C - O) = r ^ 2 := by rw [← dist_sq_eq_dot, dist_comm, hQC]
  have hH_eq : H = A + B + C - (2 : ℝ) • O := orthocentre_eq hnc hO_circ hH
  have hHF : H ≠ F := H_ne_F_of_acute hac hH hFline hFperp
  have hFM : F ≠ M := F_ne_M_of_dist_gt hgt hFperp hM
  have hMO : M ≠ O := M_ne_O_of_acute hac hO_circ hM
  have hHF_perp : dot (H - F) (C - B) = 0 := by
    have := hH.1
    simp only [dot, PiLp.sub_apply] at this hFperp ⊢; linarith
  have hO1_circ := O1_is_circumcircle hHQ hKrt
  have hKQ_pos : 0 < dot (K - Q) (K - Q) := dot_self_pos (sub_ne_zero.mpr hKQ)
  let v : ℝ := dot (Q - H) (Q - H) / dot (K - Q) (K - Q)
  let R : Plane := Q + v • (K - Q)
  obtain ⟨hRH_QH, hPow_Gamma, hHKR_perp⟩ :=
    radical_pow_eq (R := R) (v := v) hOQ_dot hOK_dot hKrt rfl (ne_of_gt hKQ_pos) rfl
  obtain ⟨hRH_A'H, hHER_perp, hQH_A'_col⟩ :=
    R_on_EA'_perp hOA_dot hOB_dot hOC_dot hH_eq hFline hFperp hM hFM hMO hHF_perp
      hPow_Gamma hRH_QH hAQ hHQ hQrt hOQ_dot
  have h2M_eq : (2 : ℝ) • midpoint B C - H = (2 : ℝ) • O - A := by
    rw [← hM, hH_eq]
    ext i
    fin_cases i <;> simp [hM, midpoint, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [← h2M_eq] at hRH_A'H hQH_A'_col
  obtain ⟨⟨tS, hS_BC⟩, hO1K_KS, hSK_SF_SM⟩ :=
    S_power_eq (v := v) (R := R) hBC hFline hM hHF hHF_perp hKrt rfl (ne_of_gt hKQ_pos) rfl
      hRH_A'H hHER_perp hHKR_perp
  obtain ⟨O2, r2, hO2_circ, htang⟩ :=
    O2_tangent_lemma hBC hKB hKC hHQ hHF hFM hFline hM hOB_dot hOC_dot hOQ_dot hOK_dot
      hHF_perp hQH_A'_col hO1_circ hS_BC hO1K_KS hSK_SF_SM
  exact ⟨midpoint H Q, O2, dist (midpoint H Q) H, r2, hO1_circ, hO2_circ, htang⟩

end Imo2015P3

