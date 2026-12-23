/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1990/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1990P1` -> `Imo1990P1`; `public theorem main`
-> `public theorem imo_1990_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

namespace Imo1990P1

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `X` lies strictly inside the segment with endpoints `P` and `Q`. -/
@[expose] public def onOpenSegment (X P Q : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • P + t • Q

/-- `X` lies on the circle with centre `O` and radius `r`. -/
@[expose] public noncomputable def onCircle (O : Plane) (r : ℝ) (X : Plane) : Prop :=
  dist O X = r

/-- `T` is the circumcentre of the non-degenerate triangle `D E M`: it is
equidistant from its three vertices. This definition includes the
non-collinearity of `D`, `E`, `M` which makes the circumcircle unique. -/
@[expose] public noncomputable def isCircumcenter (T D E M : Plane) : Prop :=
  noncollinear D E M ∧ dist T D = dist T E ∧ dist T E = dist T M

/-- Complete statement of IMO 1990 Problem 1.

The circle has centre `O` and radius `r`; `A, B, C, D` lie on it, and `E`
lies strictly inside both chords `AB` and `CD` (hence inside the circle).
`M` is strictly inside `EB`. `T` is the circumcentre of the non-degenerate
triangle `D E M`; the tangent at `E` to the circle through `D, E, M` is the
line through `E` perpendicular to `TE`. `F` and `G` lie on this tangent line
and on the lines `BC` and `AC`, respectively, and are distinct from `E`.

The hypothesis `AM / AB = t` is encoded as `dist A M = t * dist A B`. The
answer `EG / EF = t / (1 - t)` is encoded without division as
`dist E G * (1 - t) = dist E F * t`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E M F G O T : Plane, ∀ r t : ℝ,
    0 < r →
      onCircle O r A →
        onCircle O r B →
          onCircle O r C →
            onCircle O r D →
              onOpenSegment E A B →
                onOpenSegment E C D →
                  dist O E < r →
                    onOpenSegment M E B →
                      isCircumcenter T D E M →
                        F ≠ E →
                          G ≠ E →
                            dot (T - E) (F - E) = 0 →
                              dot (T - E) (G - E) = 0 →
                                onLine B C F →
                                  onLine A C G →
                                    dist A M = t * dist A B →
                                      dist E G * (1 - t) = dist E F * t


open scoped RealInnerProductSpace

section helpers

/-! ### Basic dot/cross and norm facts in the coordinate plane -/

private lemma norm_sq_coord (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma inner_eq_dot (u v : Plane) : ⟪u, v⟫ = dot u v := by
  simp [dot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma dot_smul_right (u v : Plane) (r : ℝ) : dot u (r • v) = r * dot u v := by
  simp [dot]; ring

private lemma dot_smul_left (u v : Plane) (r : ℝ) : dot (r • u) v = r * dot u v := by
  simp [dot]; ring

private lemma norm_smul_sq (r : ℝ) (u : Plane) : ‖r • u‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma cross_smul_left (r : ℝ) (u v : Plane) : cross (r • u) v = r * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (r : ℝ) (u v : Plane) : cross u (r • v) = r * cross u v := by
  simp [cross]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

/-- The 2D identity `(u × v)(u · w) - (u × w)(u · v) = -|u|² (v × w)`. -/
private lemma cross_dot_identity (u v w : Plane) :
    cross u v * dot u w - cross u w * dot u v = - ‖u‖ ^ 2 * cross v w := by
  rw [norm_sq_coord]
  simp [dot, cross]
  ring

/-- Lagrange identity in the form `(u × v)² = |u|²|v|²` when `u ⟂ v`. -/
private lemma lagrange_dot_zero {u v : Plane} (h : dot u v = 0) :
    cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h1 : u 0 * v 0 + u 1 * v 1 = 0 := by simpa [dot] using h
  have hpoly : (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 0 + u 1 * v 1) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [h1] at hpoly
  rw [norm_sq_coord, norm_sq_coord]
  simp [cross]
  linarith

private lemma abs_cross_eq_of_dot_zero {u v : Plane} (h : dot u v = 0) :
    |cross u v| = ‖u‖ * ‖v‖ := by
  have hsq : |cross u v| ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, mul_pow, lagrange_dot_zero h]
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-! ### Reading the segment hypotheses as vector relations -/

/-- `E` strictly inside `AB` gives `A - E = -α • (B - E)` with `α > 0`. -/
private lemma onOpenSegment_left {E A B : Plane} (h : onOpenSegment E A B) :
    ∃ α : ℝ, 0 < α ∧ A - E = (-α) • (B - E) := by
  rcases h with ⟨s, hs0, hs1, hE⟩
  have h1s : 0 < 1 - s := by linarith
  refine ⟨s / (1 - s), div_pos hs0 h1s, ?_⟩
  have h0 : (1 - s) • (A - E) + s • (B - E) = 0 := by
    have hlin : (1 - s) • A + s • B - E = (1 - s) • (A - E) + s • (B - E) := by module
    rw [← hlin, ← hE, sub_self]
  have hleft : (1 - s) • (A - E) = -(s • (B - E)) := eq_neg_of_add_eq_zero_left h0
  have hcoef : (1 - s) * -(s / (1 - s)) = -s := by field_simp
  have hright : (1 - s) • (-(s / (1 - s)) • (B - E)) = -(s • (B - E)) := by
    rw [smul_smul, hcoef, neg_smul]
  have hcalc : (1 - s) • (A - E) = (1 - s) • (-(s / (1 - s)) • (B - E)) := by
    rw [hleft, hright]
  exact smul_right_injective Plane (ne_of_gt h1s) hcalc

/-- `E` strictly inside `CD` gives `D - E = -β • (C - E)` with `β > 0`. -/
private lemma onOpenSegment_right {E C D : Plane} (h : onOpenSegment E C D) :
    ∃ β : ℝ, 0 < β ∧ D - E = (-β) • (C - E) := by
  rcases h with ⟨s, hs0, hs1, hE⟩
  have h1s : 0 < 1 - s := by linarith
  refine ⟨(1 - s) / s, div_pos h1s hs0, ?_⟩
  have h0 : (1 - s) • (C - E) + s • (D - E) = 0 := by
    have hlin : (1 - s) • C + s • D - E = (1 - s) • (C - E) + s • (D - E) := by module
    rw [← hlin, ← hE, sub_self]
  have hright0 : s • (D - E) = -((1 - s) • (C - E)) := eq_neg_of_add_eq_zero_right h0
  have hcoef : s * -((1 - s) / s) = -(1 - s) := by field_simp
  have hright : s • (-((1 - s) / s) • (C - E)) = -((1 - s) • (C - E)) := by
    rw [smul_smul, hcoef, neg_smul]
  have hcalc : s • (D - E) = s • (-((1 - s) / s) • (C - E)) := by
    rw [hright0, hright]
  exact smul_right_injective Plane (ne_of_gt hs0) hcalc

/-- `M` strictly inside `EB` gives `M - E = μ • (B - E)` with `0 < μ < 1`. -/
private lemma onOpenSegment_third {M E B : Plane} (h : onOpenSegment M E B) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ M - E = μ • (B - E) := by
  rcases h with ⟨u, hu0, hu1, hM⟩
  refine ⟨u, hu0, hu1, ?_⟩
  have hlin : (1 - u) • E + u • B - E = u • (B - E) := by module
  rw [← hlin, ← hM]

/-! ### Circle and circumcentre relations -/

/-- From equal distances to `o`, `a = -α b` and `0 < α`: `2 b·o = (1-α)|b|²`. -/
private lemma hbo_of_eq {α : ℝ} {a b o : Plane} (hα : 0 < α) (ha : a = (-α) • b)
    (h : ‖a - o‖ ^ 2 = ‖b - o‖ ^ 2) :
    2 * dot b o = (1 - α) * ‖b‖ ^ 2 := by
  rw [ha] at h
  have hEq : ((-α • b - o) 0) ^ 2 + ((-α • b - o) 1) ^ 2 =
      ((b - o) 0) ^ 2 + ((b - o) 1) ^ 2 := by
    rw [← norm_sq_coord (-α • b - o), ← norm_sq_coord (b - o)]
    exact h
  have hfac : (α + 1) * (2 * dot b o - (1 - α) * ‖b‖ ^ 2) = 0 := by
    have hpoly : (α + 1) * (2 * dot b o - (1 - α) * ‖b‖ ^ 2) =
        (((-α • b - o) 0) ^ 2 + ((-α • b - o) 1) ^ 2) -
        (((b - o) 0) ^ 2 + ((b - o) 1) ^ 2) := by
      rw [norm_sq_coord]
      simp [dot, PiLp.sub_apply, PiLp.smul_apply]
      ring
    rw [hpoly, hEq]
    ring
  have hα1 : α + 1 ≠ 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd h1 hα1
  · linarith

/-- Power of the intersection point: `α|b|² = β|c|²`. -/
private lemma circle_power {α β : ℝ} {a b c d o : Plane} (hα : 0 < α) (hβ : 0 < β)
    (ha : a = (-α) • b) (hd : d = (-β) • c)
    (hAB : ‖a - o‖ ^ 2 = ‖b - o‖ ^ 2) (hCD : ‖c - o‖ ^ 2 = ‖d - o‖ ^ 2)
    (hAC : ‖a - o‖ ^ 2 = ‖c - o‖ ^ 2) :
    α * ‖b‖ ^ 2 = β * ‖c‖ ^ 2 := by
  have hbo := hbo_of_eq hα ha hAB
  have hco := hbo_of_eq hβ hd hCD.symm
  have hAC_exp : α ^ 2 * ‖b‖ ^ 2 + 2 * α * dot b o = ‖c‖ ^ 2 - 2 * dot c o := by
    have hpoly : α ^ 2 * ‖b‖ ^ 2 + 2 * α * dot b o - (‖c‖ ^ 2 - 2 * dot c o) =
        ‖(-α • b - o)‖ ^ 2 - ‖c - o‖ ^ 2 := by
      rw [norm_sq_coord (-α • b - o), norm_sq_coord (c - o), norm_sq_coord b, norm_sq_coord c]
      simp [dot, PiLp.sub_apply, PiLp.smul_apply]
      ring
    have hzero : ‖(-α • b - o)‖ ^ 2 - ‖c - o‖ ^ 2 = 0 := by
      rw [← ha]
      linarith
    rw [hzero] at hpoly
    linarith
  have hb2 : 2 * α * dot b o = α * ((1 - α) * ‖b‖ ^ 2) := by
    calc 2 * α * dot b o = α * (2 * dot b o) := by ring
      _ = α * ((1 - α) * ‖b‖ ^ 2) := by rw [hbo]
  rw [hb2, hco] at hAC_exp
  ring_nf at hAC_exp
  simpa [mul_comm] using hAC_exp

/-- Two equal squared distances to `τ` give `2 τ·d = |d|²`. -/
private lemma circum_dot {τ d : Plane} (h : ‖τ - d‖ ^ 2 = ‖τ‖ ^ 2) :
    2 * dot τ d = ‖d‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_eq_dot] at h
  linarith

/-- If `m = μ b` and `|τ - m| = |τ|`, then `2 τ·b = μ|b|²`. -/
private lemma circum_dot_b {τ b m : Plane} {μ : ℝ} (hμ : 0 < μ) (hm : m = μ • b)
    (h : ‖τ - m‖ ^ 2 = ‖τ‖ ^ 2) : 2 * dot τ b = μ * ‖b‖ ^ 2 := by
  have h1 := circum_dot h
  rw [hm, norm_smul_sq, dot_smul_right] at h1
  have hfac : μ * (2 * dot τ b - μ * ‖b‖ ^ 2) = 0 := by
    nlinarith [h1]
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd h0 (ne_of_gt hμ)
  · linarith

/-- If `d = -β c` and `|τ - d| = |τ|`, then `2 τ·c = -β|c|²`. -/
private lemma circum_dot_c {τ c d : Plane} {β : ℝ} (hβ : 0 < β) (hd : d = (-β) • c)
    (h : ‖τ - d‖ ^ 2 = ‖τ‖ ^ 2) : 2 * dot τ c = -β * ‖c‖ ^ 2 := by
  have h1 := circum_dot h
  rw [hd, norm_smul_sq, dot_smul_right] at h1
  have hfac : β * (2 * dot τ c + β * ‖c‖ ^ 2) = 0 := by
    nlinarith [h1]
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd h0 (ne_of_gt hβ)
  · linarith

/-! ### Intersections with the tangent line -/

/-- If `f` lies on line `bc` and `τ·f = 0`, then
`(τ·b - τ·c) (τ × f) = |τ|² (b × c)`. -/
private lemma tangent_cross_eq {τ b c f : Plane} {lam : ℝ}
    (hf : f = b + lam • (c - b)) (hτf : dot τ f = 0) :
    (dot τ b - dot τ c) * cross τ f = ‖τ‖ ^ 2 * cross b c := by
  have hlam : (dot τ b - dot τ c) * lam = dot τ b := by
    rw [hf, dot_add_right, dot_smul_right] at hτf
    have hdot : dot τ (c - b) = dot τ c - dot τ b := by
      simp [dot]; ring
    rw [hdot] at hτf
    linarith
  have hvec : (dot τ b - dot τ c) • f = (dot τ b) • c - (dot τ c) • b := by
    rw [hf, smul_add, smul_smul, hlam]
    module
  have hcv := congrArg (fun v : Plane => cross τ v) hvec
  simp only [cross_sub_right, cross_smul_right] at hcv
  have hid := cross_dot_identity τ b c
  have hbase : dot τ c * cross τ b - dot τ b * cross τ c = -‖τ‖ ^ 2 * cross b c := by
    linarith [hid]
  linarith [hcv, hbase]

/-- A point `X` on the circle with centre `O` gives `|(X-E) - (O-E)| = r`. -/
private lemma onCircle_vec {O X E : Plane} {r : ℝ} (h : onCircle O r X) :
    ‖(X - E) - (O - E)‖ = r := by
  unfold onCircle at h
  rw [dist_eq_norm] at h
  have hsub : O - X = (O - E) - (X - E) := by module
  rw [hsub, norm_sub_rev] at h
  exact h

/-- A point `X` on line `PQ` gives the translated affine representation. -/
private lemma onLine_vec {P Q X E : Plane} (h : onLine P Q X) :
    ∃ lam : ℝ, X - E = (P - E) + lam • ((Q - E) - (P - E)) := by
  rcases h with ⟨lam, hX⟩
  refine ⟨lam, ?_⟩
  rw [hX]
  have hsub : (Q - E) - (P - E) = Q - P := by module
  rw [hsub]
  module

end helpers

public theorem imo_1990_p1 : statement := by
  intro A B C D E M F G O T r t hr hA hB hC hD hEAB hECD hOE hMEB hcirc hFE hGE hTF hTG hFBC hGAC hAM
  let a : Plane := A - E
  let b : Plane := B - E
  let c : Plane := C - E
  let d : Plane := D - E
  let m : Plane := M - E
  let f : Plane := F - E
  let g : Plane := G - E
  let o : Plane := O - E
  let tau : Plane := T - E
  rcases onOpenSegment_left hEAB with ⟨α, hα, ha⟩
  rcases onOpenSegment_right hECD with ⟨β, hβ, hd⟩
  rcases onOpenSegment_third hMEB with ⟨μ, hμ, hμ1, hm⟩
  have ha' : a = (-α) • b := ha
  have hd' : d = (-β) • c := hd
  have hm' : m = μ • b := hm
  -- circle norms
  have hA' : ‖a - o‖ = r := by
    have h := onCircle_vec (O := O) (E := E) hA
    have hsub : (A - E) - (O - E) = a - o := by simp only [a, o]
    rwa [hsub] at h
  have hB' : ‖b - o‖ = r := by
    have h := onCircle_vec (O := O) (E := E) hB
    have hsub : (B - E) - (O - E) = b - o := by simp only [b, o]
    rwa [hsub] at h
  have hC' : ‖c - o‖ = r := by
    have h := onCircle_vec (O := O) (E := E) hC
    have hsub : (C - E) - (O - E) = c - o := by simp only [c, o]
    rwa [hsub] at h
  have hD' : ‖d - o‖ = r := by
    have h := onCircle_vec (O := O) (E := E) hD
    have hsub : (D - E) - (O - E) = d - o := by simp only [d, o]
    rwa [hsub] at h
  -- nondegeneracy of the two chords
  have hA_ne : a ≠ 0 := by
    intro hzero
    have hAE : A = E := sub_eq_zero.mp hzero
    have hdistA : dist O A = r := hA
    rw [hAE] at hdistA
    linarith [hOE]
  have hC_ne : c ≠ 0 := by
    intro hzero
    have hCE : C = E := sub_eq_zero.mp hzero
    have hdistC : dist O C = r := hC
    rw [hCE] at hdistC
    linarith [hOE]
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hA_ne
    rw [ha', hb0, smul_zero]
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hC_ne hc0
  have hb_norm : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hb_sq : 0 < ‖b‖ ^ 2 := pow_pos hb_norm 2
  have hc_sq : 0 < ‖c‖ ^ 2 := pow_pos hc_norm 2
  -- power of E for the two chords
  have hAB_eq : ‖a - o‖ ^ 2 = ‖b - o‖ ^ 2 := by rw [hA', hB']
  have hCD_eq : ‖c - o‖ ^ 2 = ‖d - o‖ ^ 2 := by rw [hC', hD']
  have hAC_eq : ‖a - o‖ ^ 2 = ‖c - o‖ ^ 2 := by rw [hA', hC']
  have hpower : α * ‖b‖ ^ 2 = β * ‖c‖ ^ 2 :=
    circle_power hα hβ ha' hd' hAB_eq hCD_eq hAC_eq
  -- circumcentre data
  have hTD : dist T D = dist T E := hcirc.2.1
  have hTM : dist T E = dist T M := hcirc.2.2
  have hTDsq : ‖tau - d‖ ^ 2 = ‖tau‖ ^ 2 := by
    have h := hTD
    rw [dist_eq_norm, dist_eq_norm] at h
    have hsub : T - D = tau - d := by simp only [tau, d]; module
    have hTE : T - E = tau := rfl
    rw [hsub, hTE] at h
    rw [h]
  have hTMsq : ‖tau - m‖ ^ 2 = ‖tau‖ ^ 2 := by
    have h := hTM
    rw [dist_eq_norm, dist_eq_norm] at h
    have hTE : T - E = tau := rfl
    have hsub : T - M = tau - m := by simp only [tau, m]; module
    rw [hTE, hsub] at h
    rw [← h]
  have htb : 2 * dot tau b = μ * ‖b‖ ^ 2 := circum_dot_b hμ hm' hTMsq
  have htc : 2 * dot tau c = -β * ‖c‖ ^ 2 := circum_dot_c hβ hd' hTDsq
  have hta : dot tau a = -α * dot tau b := by
    rw [ha', dot_smul_right]
  -- the denominators for the tangent intersections
  have hDf_eq : dot tau b - dot tau c = (α + μ) * ‖b‖ ^ 2 / 2 := by
    have h2 : 2 * dot tau b - 2 * dot tau c = (α + μ) * ‖b‖ ^ 2 := by
      calc 2 * dot tau b - 2 * dot tau c = μ * ‖b‖ ^ 2 - (-β * ‖c‖ ^ 2) := by
            rw [htb, htc]
        _ = μ * ‖b‖ ^ 2 + β * ‖c‖ ^ 2 := by ring
        _ = μ * ‖b‖ ^ 2 + α * ‖b‖ ^ 2 := by rw [← hpower]
        _ = (α + μ) * ‖b‖ ^ 2 := by ring
    linarith
  have hDg_eq : dot tau a - dot tau c = α * (1 - μ) * ‖b‖ ^ 2 / 2 := by
    have h3 : 2 * dot tau a - 2 * dot tau c = α * (1 - μ) * ‖b‖ ^ 2 := by
      calc 2 * dot tau a - 2 * dot tau c = 2 * (-α * dot tau b) - (-β * ‖c‖ ^ 2) := by
            rw [hta, htc]
        _ = -α * (2 * dot tau b) + β * ‖c‖ ^ 2 := by ring
        _ = -α * (μ * ‖b‖ ^ 2) + α * ‖b‖ ^ 2 := by rw [htb, ← hpower]
        _ = α * (1 - μ) * ‖b‖ ^ 2 := by ring
    linarith
  have hDf_pos : dot tau b - dot tau c ≠ 0 := by
    have : 0 < (α + μ) * ‖b‖ ^ 2 / 2 := by positivity
    linarith [hDf_eq]
  have hDg_pos : dot tau a - dot tau c ≠ 0 := by
    have : 0 < α * (1 - μ) * ‖b‖ ^ 2 / 2 := by positivity
    linarith [hDg_eq]
  -- tangent intersections
  rcases onLine_vec hFBC with ⟨lamF, hf⟩
  rcases onLine_vec hGAC with ⟨lamG, hg⟩
  have hτf : dot tau f = 0 := hTF
  have hτg : dot tau g = 0 := hTG
  have hcf : (dot tau b - dot tau c) * cross tau f = ‖tau‖ ^ 2 * cross b c :=
    tangent_cross_eq hf hτf
  have hcg : (dot tau a - dot tau c) * cross tau g = ‖tau‖ ^ 2 * cross a c :=
    tangent_cross_eq hg hτg
  have hcac : cross a c = -α * cross b c := by
    rw [ha', cross_smul_left]
  -- combine to get the key signed relation
  have hrel : (1 - μ) * cross tau g = -(α + μ) * cross tau f := by
    rw [hDg_eq] at hcg
    rw [hDf_eq] at hcf
    rw [hcac] at hcg
    have hsum : (α * ‖b‖ ^ 2 / 2) *
        ((1 - μ) * cross tau g + (α + μ) * cross tau f) = 0 := by
      linear_combination hcg + α * hcf
    have hαnb : 0 < α * ‖b‖ ^ 2 / 2 := by positivity
    have hzero : (1 - μ) * cross tau g + (α + μ) * cross tau f = 0 := by
      rcases mul_eq_zero.mp hsum with h0 | h0
      · exact absurd h0 (ne_of_gt hαnb)
      · exact h0
    linarith
  -- convert the signed relation to distances using Lagrange's identity
  have htb_pos : 0 < dot tau b := by nlinarith [htb, hμ, hb_sq]
  have htau_ne : tau ≠ 0 := by
    intro hzero
    rw [hzero] at htb_pos
    simp [dot] at htb_pos
  have htau_pos : 0 < ‖tau‖ := norm_pos_iff.mpr htau_ne
  have hcf_abs : |cross tau f| = ‖tau‖ * ‖f‖ := abs_cross_eq_of_dot_zero hτf
  have hcg_abs : |cross tau g| = ‖tau‖ * ‖g‖ := abs_cross_eq_of_dot_zero hτg
  have habs : (1 - μ) * |cross tau g| = (α + μ) * |cross tau f| := by
    have h := congrArg (fun x : ℝ => |x|) hrel
    rw [abs_mul, abs_mul, abs_neg,
      abs_of_pos (by linarith : 0 < 1 - μ), abs_of_pos (by linarith : 0 < α + μ)] at h
    exact h
  have hdist_mu : (1 - μ) * ‖g‖ = (α + μ) * ‖f‖ := by
    have h := habs
    rw [hcg_abs, hcf_abs] at h
    have h' : ((1 - μ) * ‖g‖) * ‖tau‖ = ((α + μ) * ‖f‖) * ‖tau‖ := by
      linear_combination h
    exact mul_right_cancel₀ (ne_of_gt htau_pos) h'
  -- the ratio hypothesis determines `t`
  have hAMvec : (α + μ) * ‖b‖ = t * ((α + 1) * ‖b‖) := by
    have h := hAM
    rw [dist_eq_norm, dist_eq_norm] at h
    have hAMsub : A - M = -(α + μ) • b := by
      have : A - M = a - m := by simp only [a, m]; module
      rw [this, ha', hm']
      module
    have hABsub : A - B = -(α + 1) • b := by
      have : A - B = a - b := by simp only [a, b]; module
      rw [this, ha']
      module
    rw [hAMsub, hABsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_neg, abs_neg] at h
    rw [abs_of_pos (by linarith : 0 < α + μ), abs_of_pos (by linarith : 0 < α + 1)] at h
    exact h
  have ht1 : t * (α + 1) = α + μ := by
    have h := hAMvec
    have h' : (α + μ) * ‖b‖ = (t * (α + 1)) * ‖b‖ := by
      rw [h]; ring
    exact (mul_right_cancel₀ (ne_of_gt hb_norm) h').symm
  have ht2 : (1 - t) * (α + 1) = 1 - μ := by linear_combination -ht1
  -- finish
  have hgoal : (1 - t) * ‖g‖ = t * ‖f‖ := by
    have h1a : α + 1 ≠ 0 := by linarith
    have hscaled : (1 - t) * ‖g‖ * (α + 1) = t * ‖f‖ * (α + 1) := by
      calc (1 - t) * ‖g‖ * (α + 1) = ((1 - t) * (α + 1)) * ‖g‖ := by ring
        _ = (1 - μ) * ‖g‖ := by rw [ht2]
        _ = (α + μ) * ‖f‖ := hdist_mu
        _ = (t * (α + 1)) * ‖f‖ := by rw [ht1]
        _ = t * ‖f‖ * (α + 1) := by ring
    exact mul_right_cancel₀ h1a hscaled
  rw [dist_eq_norm', dist_eq_norm']
  change ‖g‖ * (1 - t) = ‖f‖ * t
  linarith [hgoal]

end Imo1990P1
