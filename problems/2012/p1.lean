/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2012/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2012P1` -> `Imo2012P1`; `public theorem main`
-> `public theorem imo_2012_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

open scoped InnerProductSpace

namespace Imo2012P1

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- The intersection of the lines through `P, Q` and through `R, S`,
computed by a determinant formula. For non-parallel lines this is their unique
intersection. -/
@[expose] public noncomputable def lineInter (P Q R S : Plane) : Plane :=
  let u := Q - P
  let v := S - R
  P + (cross (R - P) v / cross u v) • u

/-- Twice the semiperimeter of triangle `ABC`. -/
@[expose] public noncomputable def twoS (A B C : Plane) : ℝ :=
  dist B C + dist C A + dist A B

/-- The A-excentre of triangle `ABC`, in barycentric coordinates
`(-a : b : c)`, where `a = BC`, `b = CA`, `c = AB`. This is the standard
coordinate formula for the centre of the excircle opposite `A`. -/
@[expose] public noncomputable def excenterA (A B C : Plane) : Plane :=
  let a := dist B C
  let b := dist C A
  let c := dist A B
  (1 / (-a + b + c)) • ((-a) • A + b • B + c • C)

/-- The point `M` where the A-excircle is tangent to `BC`. It lies on `BC`
with `BM = s - c`, where `s` is the semiperimeter and `c = AB`. -/
@[expose] public noncomputable def tangentM (A B C : Plane) : Plane :=
  let a := dist B C
  let c := dist A B
  B + ((twoS A B C / 2 - c) / a) • (C - B)

/-- The point `K` where the A-excircle is tangent to the line `AB`. It lies on
the ray `AB` beyond `B` and satisfies `AK = s`. -/
@[expose] public noncomputable def tangentK (A B C : Plane) : Plane :=
  let c := dist A B
  A + ((twoS A B C / 2) / c) • (B - A)

/-- The point `L` where the A-excircle is tangent to the line `AC`. It lies on
the ray `AC` beyond `C` and satisfies `AL = s`. -/
@[expose] public noncomputable def tangentL (A B C : Plane) : Plane :=
  let b := dist C A
  A + ((twoS A B C / 2) / b) • (C - A)

/-- Complete statement of IMO 2012 Problem 1, in the coordinate model of the
Euclidean plane.

For every non-collinear triangle `ABC`, let `J` be the A-excentre (the centre
of the excircle opposite `A`), and let `M`, `K`, `L` be its tangency points
with `BC`, `AB`, `AC` respectively. The lines `LM` and `BJ` meet at `F`, and
`KM` and `CJ` meet at `G`. Let `S` and `T` be the intersections of `AF` and
`AG` with `BC`. The conclusion is that `M` is the midpoint of `ST`.

The points `J, M, K, L` are given by the standard coordinate formulas
documented above; `F, G, S, T` are computed by `lineInter`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C : Plane,
    noncollinear A B C →
      let J := excenterA A B C
      let M := tangentM A B C
      let K := tangentK A B C
      let L := tangentL A B C
      let F := lineInter L M B J
      let G := lineInter K M C J
      let S := lineInter A F B C
      let T := lineInter A G B C
      M = midpoint S T

/-! ### Proof-stage auxiliary lemmas -/

/-- Squared norm in coordinates. -/
private lemma norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- Inner product in coordinates. -/
private lemma inner_eq (u v : Plane) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Strict triangle inequality for two non-proportional vectors. -/
private lemma norm_sub_lt_add_of_cross_ne_zero {u v : Plane} (h : cross u v ≠ 0) :
    ‖u - v‖ < ‖u‖ + ‖v‖ := by
  have hu := norm_sq_eq u
  have hv := norm_sq_eq v
  have huv := inner_eq u v
  have hsub := norm_sq_eq (u - v)
  have hlag : (‖u‖ * ‖v‖) ^ 2 - ⟪u, v⟫_ℝ ^ 2 = cross u v ^ 2 := by
    rw [mul_pow, hu, hv, huv]
    simp [cross]
    ring
  have hcs : ⟪u, v⟫_ℝ ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
    have hpos : 0 < cross u v ^ 2 := by positivity
    nlinarith [hlag]
  have hnorm : ‖u‖ * ‖v‖ ≥ 0 := by positivity
  have hinner : ⟪u, v⟫_ℝ > -(‖u‖ * ‖v‖) := by nlinarith [hcs, hnorm]
  have hsqexp : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫_ℝ := by
    rw [hsub, hu, hv, huv]
    simp only [PiLp.sub_apply]
    ring
  have hexp : (‖u‖ + ‖v‖) ^ 2 = ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by ring
  have hsq : ‖u - v‖ ^ 2 < (‖u‖ + ‖v‖) ^ 2 := by
    rw [hsqexp, hexp]
    nlinarith [hinner]
  have hnonneg : 0 ≤ ‖u - v‖ := by positivity
  have hsumpos : 0 ≤ ‖u‖ + ‖v‖ := by positivity
  nlinarith [hsq, hnonneg, hsumpos]

/-- Strict triangle inequality `BC < CA + AB` for a non-collinear triangle. -/
private lemma strict_triangle {A B C : Plane} (h : noncollinear A B C) :
    dist B C < dist C A + dist A B := by
  have hu := norm_sub_lt_add_of_cross_ne_zero h
  have h1 : dist B C = ‖(B - A) - (C - A)‖ := by
    rw [dist_eq_norm]
    congr 1
    abel
  have h2 : dist C A = ‖C - A‖ := by rw [dist_eq_norm]
  have h3 : dist A B = ‖B - A‖ := by rw [dist_eq_norm, norm_sub_rev]
  rw [h1, h2, h3]
  simpa [add_comm] using hu

/-- A point with affine coordinates `(p, q)` relative to the frame `A, B, C`. -/
private noncomputable def cpt (A B C : Plane) (p : ℝ × ℝ) : Plane :=
  A + p.1 • (B - A) + p.2 • (C - A)

/-- The 2D determinant of two coordinate pairs. -/
private def cdet (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Intersection of two lines in affine coordinate pairs. -/
private noncomputable def cinter (p q r s : ℝ × ℝ) : ℝ × ℝ :=
  let u : ℝ × ℝ := (q.1 - p.1, q.2 - p.2)
  let v : ℝ × ℝ := (s.1 - r.1, s.2 - r.2)
  let t : ℝ := cdet (r.1 - p.1, r.2 - p.2) v / cdet u v
  (p.1 + t * u.1, p.2 + t * u.2)

/-- `lineInter` in affine coordinates equals `cinter` of the coordinate pairs. -/
private lemma lineInter_pt (A B C : Plane) (hlam : cross (B - A) (C - A) ≠ 0)
    (p q r s : ℝ × ℝ) :
    lineInter (cpt A B C p) (cpt A B C q) (cpt A B C r) (cpt A B C s) =
      cpt A B C (cinter p q r s) := by
  set u : ℝ × ℝ := (q.1 - p.1, q.2 - p.2) with hu
  set v : ℝ × ℝ := (s.1 - r.1, s.2 - r.2) with hv
  set w : ℝ × ℝ := (r.1 - p.1, r.2 - p.2) with hw
  have hcpt_add_smul : ∀ (p q : ℝ × ℝ) (t : ℝ),
      cpt A B C (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) =
        cpt A B C p + t • (cpt A B C q - cpt A B C p) := by
    intro p q t
    simp [cpt]
    module
  have hcross_cpt_diff : ∀ (p q r s : ℝ × ℝ),
      cross (cpt A B C p - cpt A B C q) (cpt A B C r - cpt A B C s) =
        cdet (p.1 - q.1, p.2 - q.2) (r.1 - s.1, r.2 - s.2) *
          cross (B - A) (C - A) := by
    intro p q r s
    rw [show cpt A B C p - cpt A B C q =
        (p.1 - q.1) • (B - A) + (p.2 - q.2) • (C - A) by
      simp [cpt]; module]
    rw [show cpt A B C r - cpt A B C s =
        (r.1 - s.1) • (B - A) + (r.2 - s.2) • (C - A) by
      simp [cpt]; module]
    simp [cross, cdet]
    ring
  have hcross_num : cross (cpt A B C r - cpt A B C p) (cpt A B C s - cpt A B C r)
      = cdet w v * cross (B - A) (C - A) := by
    simpa [hw, hv, cdet] using hcross_cpt_diff r p s r
  have hcross_den : cross (cpt A B C q - cpt A B C p) (cpt A B C s - cpt A B C r)
      = cdet u v * cross (B - A) (C - A) := by
    simpa [hu, hv, cdet] using hcross_cpt_diff q p s r
  have hcpt_inter : cpt A B C (cinter p q r s) =
      cpt A B C p + (cdet w v / cdet u v) • (cpt A B C q - cpt A B C p) := by
    simp only [cinter, hcpt_add_smul, hu, hv, hw]
  rw [hcpt_inter]
  dsimp only [lineInter]
  rw [hcross_num, hcross_den]
  by_cases huv : cdet u v = 0
  · have hden : cdet u v * cross (B - A) (C - A) = 0 := by rw [huv]; ring
    rw [hden, div_zero, zero_smul, add_zero]
    rw [huv, div_zero, zero_smul, add_zero]
  · have hden : cdet u v * cross (B - A) (C - A) ≠ 0 := mul_ne_zero huv hlam
    rw [show cdet w v * cross (B - A) (C - A) / (cdet u v * cross (B - A) (C - A))
          = cdet w v / cdet u v by field_simp [huv, hlam]]

/-- Midpoints in affine coordinates. -/
private lemma midpoint_cpt (A B C : Plane) (p q : ℝ × ℝ) :
    midpoint (cpt A B C p) (cpt A B C q) =
      cpt A B C ((p.1 + q.1) / 2, (p.2 + q.2) / 2) := by
  simp only [midpoint, cpt, smul_add, smul_smul]
  module

private lemma cinter_F (a b c s D : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : 0 < -a + b + c) (hac : 0 < a - b + c) (hab : 0 < a + b - c)
    (hD : D = -a + b + c) (hs : s = (a + b + c) / 2) :
    cinter (0, s / b) (1 - (s - c) / a, (s - c) / a) (1, 0) (b / D, c / D)
      = ((a + c) / (2 * a), -c / (2 * a)) := by
  subst hD
  subst hs
  have hane : a ≠ 0 := ne_of_gt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have hDne : -a + b + c ≠ 0 := ne_of_gt hbc
  have hHacne : a - b + c ≠ 0 := ne_of_gt hac
  have hHabne : a + b - c ≠ 0 := ne_of_gt hab
  have hnum : cdet (1 - 0, 0 - (a + b + c) / 2 / b)
      (b / (-a + b + c) - 1, c / (-a + b + c) - 0)
      = (a + c) * (a + b - c) / (2 * b * (-a + b + c)) := by
    simp only [cdet]
    field_simp [hane, hbne, hDne, hHacne, hHabne]
    ring
  have hden : cdet (1 - ((a + b + c) / 2 - c) / a - 0,
        ((a + b + c) / 2 - c) / a - (a + b + c) / 2 / b)
      (b / (-a + b + c) - 1, c / (-a + b + c) - 0)
      = (a - b + c) * (a + b - c) / (2 * b * (-a + b + c)) := by
    simp only [cdet]
    field_simp [hane, hbne, hDne, hHacne, hHabne]
    ring
  have ht : cdet (1 - 0, 0 - (a + b + c) / 2 / b)
        (b / (-a + b + c) - 1, c / (-a + b + c) - 0) /
      cdet (1 - ((a + b + c) / 2 - c) / a - 0,
        ((a + b + c) / 2 - c) / a - (a + b + c) / 2 / b)
        (b / (-a + b + c) - 1, c / (-a + b + c) - 0) = (a + c) / (a - b + c) := by
    rw [hnum, hden]
    field_simp [hane, hbne, hDne, hHacne, hHabne]
  simp only [cinter]
  rw [ht]
  apply Prod.ext
  · field_simp [hane, hbne, hDne, hHacne, hHabne]
    ring
  · field_simp [hane, hbne, hDne, hHacne, hHabne]
    ring

private lemma cinter_G (a b c s D : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : 0 < -a + b + c) (hac : 0 < a - b + c) (hab : 0 < a + b - c)
    (hD : D = -a + b + c) (hs : s = (a + b + c) / 2) :
    cinter (s / c, 0) (1 - (s - c) / a, (s - c) / a) (0, 1) (b / D, c / D)
      = (-b / (2 * a), (a + b) / (2 * a)) := by
  subst hD
  subst hs
  have hane : a ≠ 0 := ne_of_gt ha
  have hbne : b ≠ 0 := ne_of_gt hb
  have hcne : c ≠ 0 := ne_of_gt hc
  have hDne : -a + b + c ≠ 0 := ne_of_gt hbc
  have hHacne : a - b + c ≠ 0 := ne_of_gt hac
  have hHabne : a + b - c ≠ 0 := ne_of_gt hab
  have hnum : cdet (0 - (a + b + c) / 2 / c, 1 - 0)
      (b / (-a + b + c) - 0, c / (-a + b + c) - 1)
      = -(a + b) * (a - b + c) / (2 * c * (-a + b + c)) := by
    simp only [cdet]
    field_simp [hane, hbne, hcne, hDne, hHacne, hHabne]
    ring
  have hden : cdet (1 - ((a + b + c) / 2 - c) / a - (a + b + c) / 2 / c,
        ((a + b + c) / 2 - c) / a - 0)
      (b / (-a + b + c) - 0, c / (-a + b + c) - 1)
      = -(a - b + c) * (a + b - c) / (2 * c * (-a + b + c)) := by
    simp only [cdet]
    field_simp [hane, hbne, hcne, hDne, hHacne, hHabne]
    ring
  have ht : cdet (0 - (a + b + c) / 2 / c, 1 - 0)
        (b / (-a + b + c) - 0, c / (-a + b + c) - 1) /
      cdet (1 - ((a + b + c) / 2 - c) / a - (a + b + c) / 2 / c,
        ((a + b + c) / 2 - c) / a - 0)
        (b / (-a + b + c) - 0, c / (-a + b + c) - 1) = (a + b) / (a + b - c) := by
    rw [hnum, hden]
    field_simp [hane, hbne, hcne, hDne, hHacne, hHabne]
  simp only [cinter]
  rw [ht]
  apply Prod.ext
  · field_simp [hane, hbne, hcne, hDne, hHacne, hHabne]
    ring
  · field_simp [hane, hbne, hcne, hDne, hHacne, hHabne]
    ring

private lemma cinter_S (a c : ℝ) (ha : 0 < a) (_hc : 0 < c) :
    cinter (0, 0) ((a + c) / (2 * a), -c / (2 * a)) (1, 0) (0, 1)
      = ((a + c) / a, -c / a) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hnum : cdet (1 - 0, 0 - 0) (0 - 1, 1 - 0) = 1 := by
    simp only [cdet]; norm_num
  have hden : cdet ((a + c) / (2 * a) - 0, -c / (2 * a) - 0) (0 - 1, 1 - 0) = 1 / 2 := by
    simp only [cdet]
    field_simp [hane]
    ring
  have ht : cdet (1 - 0, 0 - 0) (0 - 1, 1 - 0) /
      cdet ((a + c) / (2 * a) - 0, -c / (2 * a) - 0) (0 - 1, 1 - 0) = 2 := by
    rw [hnum, hden]; norm_num
  simp only [cinter]
  rw [ht]
  apply Prod.ext
  · field_simp [hane]; ring
  · field_simp [hane]; ring

private lemma cinter_T (a b : ℝ) (ha : 0 < a) (_hb : 0 < b) :
    cinter (0, 0) (-b / (2 * a), (a + b) / (2 * a)) (1, 0) (0, 1)
      = (-b / a, (a + b) / a) := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hnum : cdet (1 - 0, 0 - 0) (0 - 1, 1 - 0) = 1 := by
    simp only [cdet]; norm_num
  have hden : cdet (-b / (2 * a) - 0, (a + b) / (2 * a) - 0) (0 - 1, 1 - 0) = 1 / 2 := by
    simp only [cdet]
    field_simp [hane]
    ring
  have ht : cdet (1 - 0, 0 - 0) (0 - 1, 1 - 0) /
      cdet (-b / (2 * a) - 0, (a + b) / (2 * a) - 0) (0 - 1, 1 - 0) = 2 := by
    rw [hnum, hden]; norm_num
  simp only [cinter]
  rw [ht]
  apply Prod.ext
  · field_simp [hane]; ring
  · field_simp [hane]; ring

public theorem imo_2012_p1 : statement := by
  intro A B C hnc
  dsimp only
  set a : ℝ := dist B C with ha_def
  set b : ℝ := dist C A with hb_def
  set c : ℝ := dist A B with hc_def
  have hAB : A ≠ B := by
    intro h
    apply hnc
    rw [h]
    simp [cross]
  have hBC : B ≠ C := by
    intro h
    apply hnc
    rw [h]
    simp [cross]
    ring
  have hCA : C ≠ A := by
    intro h
    apply hnc
    rw [h]
    simp [cross]
  have hapos : 0 < a := by rw [ha_def]; exact dist_pos.mpr hBC
  have hbpos : 0 < b := by rw [hb_def]; exact dist_pos.mpr hCA
  have hcpos : 0 < c := by rw [hc_def]; exact dist_pos.mpr hAB
  have hnc2 : cross (C - B) (A - B) ≠ 0 := by
    intro h0
    apply hnc
    have heq : cross (C - B) (A - B) = cross (B - A) (C - A) := by
      simp [cross]; ring
    rwa [heq] at h0
  have hnc3 : cross (A - C) (B - C) ≠ 0 := by
    intro h0
    apply hnc
    have heq : cross (A - C) (B - C) = cross (B - A) (C - A) := by
      simp [cross]; ring
    rwa [heq] at h0
  have htri_a : a < b + c := by
    rw [ha_def, hb_def, hc_def]
    exact strict_triangle hnc
  have htri_b : b < c + a := by
    rw [ha_def, hb_def, hc_def]
    exact strict_triangle hnc2
  have htri_c : c < a + b := by
    rw [ha_def, hb_def, hc_def]
    exact strict_triangle hnc3
  have hbc : 0 < -a + b + c := by linarith
  have hac : 0 < a - b + c := by linarith
  have hab : 0 < a + b - c := by linarith
  let D : ℝ := -a + b + c
  let s : ℝ := (a + b + c) / 2
  have hDpos : 0 < D := by dsimp only [D]; linarith
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have htwoS : twoS A B C = a + b + c := by
    simp only [twoS, ← ha_def, ← hb_def, ← hc_def]
  let pJ : ℝ × ℝ := (b / D, c / D)
  let pM : ℝ × ℝ := (1 - (s - c) / a, (s - c) / a)
  let pK : ℝ × ℝ := (s / c, 0)
  let pL : ℝ × ℝ := (0, s / b)
  let pA : ℝ × ℝ := (0, 0)
  let pB : ℝ × ℝ := (1, 0)
  let pC : ℝ × ℝ := (0, 1)
  let pF : ℝ × ℝ := ((a + c) / (2 * a), -c / (2 * a))
  let pG : ℝ × ℝ := (-b / (2 * a), (a + b) / (2 * a))
  let pS : ℝ × ℝ := ((a + c) / a, -c / a)
  let pT : ℝ × ℝ := (-b / a, (a + b) / a)
  have hA : A = cpt A B C pA := by simp [cpt, pA]
  have hB : B = cpt A B C pB := by simp [cpt, pB]
  have hC : C = cpt A B C pC := by simp [cpt, pC]
  have hJ : excenterA A B C = cpt A B C pJ := by
    have hDa : (-a + b + c) * (1 / (-a + b + c) * -a) = -a := by
      field_simp [show -a + b + c ≠ 0 by linarith]
    have hDb : (-a + b + c) * (1 / (-a + b + c) * b) = b := by
      field_simp [show -a + b + c ≠ 0 by linarith]
    have hDc : (-a + b + c) * (1 / (-a + b + c) * c) = c := by
      field_simp [show -a + b + c ≠ 0 by linarith]
    have hDb2 : (-a + b + c) * (b / (-a + b + c)) = b :=
      mul_div_cancel₀ b (show -a + b + c ≠ 0 by linarith)
    have hDc2 : (-a + b + c) * (c / (-a + b + c)) = c :=
      mul_div_cancel₀ c (show -a + b + c ≠ 0 by linarith)
    dsimp only [excenterA, pJ, D]
    rw [← ha_def, ← hb_def, ← hc_def]
    apply smul_right_injective Plane (show -a + b + c ≠ 0 by linarith)
    simp only [cpt, smul_add, smul_smul]
    rw [hDa, hDb, hDc, hDb2, hDc2]
    module
  have hM : tangentM A B C = cpt A B C pM := by
    dsimp only [tangentM, pM, s]
    rw [htwoS, ← hc_def, ← ha_def]
    simp only [cpt]
    module
  have hK : tangentK A B C = cpt A B C pK := by
    dsimp only [tangentK, pK, s]
    rw [htwoS, ← hc_def]
    simp only [cpt]
    module
  have hL : tangentL A B C = cpt A B C pL := by
    dsimp only [tangentL, pL, s]
    rw [htwoS, ← hb_def]
    simp only [cpt]
    module
  have eF := cinter_F a b c s D hapos hbpos hcpos hbc hac hab rfl rfl
  have eG := cinter_G a b c s D hapos hbpos hcpos hbc hac hab rfl rfl
  have eS := cinter_S a c hapos hcpos
  have eT := cinter_T a b hapos hbpos
  have hF : lineInter (tangentL A B C) (tangentM A B C) B (excenterA A B C)
      = cpt A B C pF := by
    conv_lhs => arg 1; rw [hL]
    conv_lhs => arg 2; rw [hM]
    conv_lhs => arg 3; rw [hB]
    conv_lhs => arg 4; rw [hJ]
    rw [lineInter_pt A B C hnc pL pM pB pJ, eF]
  have hG : lineInter (tangentK A B C) (tangentM A B C) C (excenterA A B C)
      = cpt A B C pG := by
    conv_lhs => arg 1; rw [hK]
    conv_lhs => arg 2; rw [hM]
    conv_lhs => arg 3; rw [hC]
    conv_lhs => arg 4; rw [hJ]
    rw [lineInter_pt A B C hnc pK pM pC pJ, eG]
  have hS : lineInter A (cpt A B C pF) B C = cpt A B C pS := by
    conv_lhs => arg 1; rw [hA]
    conv_lhs => arg 3; rw [hB]
    conv_lhs => arg 4; rw [hC]
    rw [lineInter_pt A B C hnc pA pF pB pC, eS]
  have hT : lineInter A (cpt A B C pG) B C = cpt A B C pT := by
    conv_lhs => arg 1; rw [hA]
    conv_lhs => arg 3; rw [hB]
    conv_lhs => arg 4; rw [hC]
    rw [lineInter_pt A B C hnc pA pG pB pC, eT]
  have hmid : midpoint (cpt A B C pS) (cpt A B C pT) = cpt A B C pM := by
    rw [midpoint_cpt]
    congr 1
    apply Prod.ext
    · dsimp only [pS, pT, pM, s]
      field_simp [ne_of_gt hapos]
      ring
    · dsimp only [pS, pT, pM, s]
      field_simp [ne_of_gt hapos]
      ring
  rw [hF, hG, hS, hT, hM, hmid]

end Imo2012P1
