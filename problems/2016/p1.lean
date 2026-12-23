/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2016/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2016P1` -> `Imo2016P1`; `public theorem main`
-> `public theorem imo_2016_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

namespace Imo2016P1

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Three points are non-collinear. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `Y` lies strictly between `X` and `Z` on the line through them. -/
@[expose] public noncomputable def strictlyBetween (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Y = (1 - t) • X + t • Z

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = A + t • (B - A)

/-- The midpoint of two points. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  ((1 : ℝ) / 2) • (A + B)

/-- The direction of the internal angle bisector of `∠UVW`, with vertex `V`. -/
@[expose] public noncomputable def bisectorDir (V U W : Plane) : Plane :=
  (1 / ‖U - V‖) • (U - V) + (1 / ‖W - V‖) • (W - V)

/-- `X` lies on the ray of the internal bisector of `∠UVW` from `V`. -/
@[expose] public noncomputable def onInternalBisector
    (V U W X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ X = V + t • bisectorDir V U W

/-- `AMXE` is a parallelogram in that cyclic order: its diagonals bisect one
another, i.e. `A + X = M + E`. -/
@[expose] public def parallelogram (A M X E : Plane) : Prop :=
  A + X = M + E

/-- The lines `AB`, `CD`, and `EF` are concurrent. -/
@[expose] public noncomputable def concurrent
    (A B C D E F : Plane) : Prop :=
  ∃ P : Plane, onLine A B P ∧ onLine C D P ∧ onLine E F P

/-- Complete statement of IMO 2016 Problem 1.

The plane is `ℝ²` with its usual Euclidean metric. The hypotheses encode the
official construction in the following order:
* `noncollinear B C F` and `inner ℝ (F - B) (C - B) = 0` say that triangle
  `BCF` is non-degenerate with a right angle at `B`;
* `strictlyBetween A F C` says that `F` lies between `A` and `C` on line
  `CF`, and `dist F A = dist F B` is `FA = FB`;
* `dist D A = dist D C` is `DA = DC`, and `onInternalBisector A D B C` says
  that ray `AC` is the internal bisector of `∠DAB`;
* `dist E A = dist E D` is `EA = ED`, and `onInternalBisector A E C D` says
  that ray `AD` is the internal bisector of `∠EAC`;
* `M = midpoint C F` says that `M` is the midpoint of `CF`;
* `parallelogram A M X E` is `AMXE` a parallelogram in cyclic order,
  equivalently `AM ∥ EX` and `AE ∥ MX` with `X = M + E - A`.

The conclusion is the concurrence of the three lines `BD`, `FX`, and `ME`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E F M X : Plane,
    noncollinear B C F →
    inner ℝ (F - B) (C - B) = 0 →
    strictlyBetween A F C →
    dist F A = dist F B →
    dist D A = dist D C →
    onInternalBisector A D B C →
    dist E A = dist E D →
    onInternalBisector A E C D →
    M = midpoint C F →
    parallelogram A M X E →
    concurrent B D F X M E


/-! ### Proof-stage auxiliary lemmas -/

/-- The vector `u` rotated by 90 degrees counterclockwise. -/
private def perp (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_eq_coords (u w : Plane) :
    inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma perp_inner_left (u : Plane) : inner ℝ u (perp u) = 0 := by
  rw [inner_eq_coords]
  simp [perp]
  ring

private lemma perp_inner_right (u : Plane) : inner ℝ (perp u) u = 0 := by
  rw [real_inner_comm, perp_inner_left]

private lemma perp_inner_self (u : Plane) :
    inner ℝ (perp u) (perp u) = inner ℝ u u := by
  rw [inner_eq_coords, inner_eq_coords]
  simp [perp]
  ring

private lemma norm_perp (u : Plane) : ‖perp u‖ = ‖u‖ := by
  have hsq : ‖perp u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, perp_inner_self]
  nlinarith [norm_nonneg (perp u), norm_nonneg u]

private lemma norm_one_iff_coords (u : Plane) (hu : ‖u‖ = 1) :
    u 0 * u 0 + u 1 * u 1 = 1 := by
  have h := real_inner_self_eq_norm_sq u
  rw [hu] at h
  have := inner_eq_coords u u
  nlinarith

private lemma expand_in_basis (u w : Plane) (hu : ‖u‖ = 1) :
    w = inner ℝ w u • u + inner ℝ w (perp u) • perp u := by
  have hu2 := norm_one_iff_coords u hu
  rw [inner_eq_coords, inner_eq_coords]
  apply PiLp.ext
  intro i
  have hu2' : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have := hu2; ring_nf at this ⊢; exact this
  fin_cases i
  · simp [perp]
    ring_nf
    rw [← mul_add, hu2', mul_one]
  · simp [perp]
    ring_nf
    rw [mul_comm (u.ofLp 0 ^ 2) (w.ofLp 1), ← mul_add, hu2', mul_one]

private lemma inner_basis (u : Plane) (hu : ‖u‖ = 1) (a b c d : ℝ) :
    inner ℝ (a • u + b • perp u) (c • u + d • perp u) = a * c + b * d := by
  have hu2 : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hv2 : inner ℝ (perp u) (perp u) = 1 := by
    rw [perp_inner_self, hu2]
  have huv : inner ℝ u (perp u) = 0 := perp_inner_left u
  have hvu : inner ℝ (perp u) u = 0 := perp_inner_right u
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    hu2, hv2, huv, hvu, mul_zero, add_zero, zero_add, mul_one, starRingEnd_apply, star_trivial]
  ring

private lemma inner_basis_left (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    inner ℝ (a • u + b • perp u) u = a := by
  have h := inner_basis u hu a b 1 0
  simpa using h

private lemma inner_basis_perp (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    inner ℝ (a • u + b • perp u) (perp u) = b := by
  have h := inner_basis u hu a b 0 1
  simpa using h

private lemma norm_sq_basis (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • perp u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_basis u hu]
  ring


private lemma cross_smul_smul (u : Plane) (a b : ℝ) : cross (a • u) (b • u) = 0 := by
  unfold cross
  simp
  ring

private lemma norm_unit_smul (L : ℝ) (hL : 0 < L) (w : Plane) (hw : ‖w‖ = L) :
    ‖(1 / L) • w‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL), hw]
  field_simp [ne_of_gt hL]

/-- Coordinate setup for IMO 2016 Problem 1: put `F` at the origin, normalize
`FA = L`, and express `A, B, C` in the orthonormal frame `(u, perp u)`. -/
private lemma setup {A B C F : Plane}
    (hnoncol : noncollinear B C F)
    (hright : inner ℝ (F - B) (C - B) = 0)
    (hbetween : strictlyBetween A F C)
    (hFA : dist F A = dist F B) :
    ∃ (L p q : ℝ) (u v : Plane),
      0 < L ∧ 0 < p ∧ q ≠ 0 ∧ p ^ 2 + q ^ 2 = 1 ∧ ‖u‖ = 1 ∧ v = perp u ∧
        A = F - L • u ∧ B = F + L • (p • u + q • v) ∧ C = F + (L / p) • u := by
  obtain ⟨t, ht0, ht1, hFt⟩ := hbetween
  have htne : t ≠ 0 := ne_of_gt ht0
  have hFAvec : F - A = t • (C - A) := by
    rw [hFt, smul_sub, sub_smul, one_smul]
    module
  have hFAne : F ≠ A := by
    intro hEq
    have hCA : C = A := by
      have h0 : t • (C - A) = 0 := by
        rw [← hFAvec, hEq, sub_self]
      have hCA0 : C - A = 0 := by
        rcases smul_eq_zero.mp h0 with h | h
        · exact absurd h htne
        · exact h
      exact sub_eq_zero.mp hCA0
    apply hnoncol
    rw [hEq, hCA]
    unfold cross
    ring
  have Lpos : 0 < ‖F - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hFAne)
  let L : ℝ := ‖F - A‖
  have hLpos : 0 < L := Lpos
  let u : Plane := (1 / L) • (F - A)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    exact norm_unit_smul L hLpos (F - A) rfl
  have hFAu : F - A = L • u := by
    dsimp [u]
    rw [smul_smul, mul_one_div_cancel (ne_of_gt hLpos), one_smul]
  have hCF : C - F = ((1 - t) / t) • (F - A) := by
    have hCA : C - A = (1 / t) • (F - A) := by
      rw [hFAvec, smul_smul, one_div_mul_cancel htne, one_smul]
    calc C - F = (C - A) - (F - A) := by module
      _ = (1 / t) • (F - A) - (F - A) := by rw [hCA]
      _ = ((1 / t) - 1) • (F - A) := by rw [sub_smul, one_smul]
      _ = ((1 - t) / t) • (F - A) := by
        congr 1
        field_simp
  have hcoef_pos : 0 < (1 - t) / t := div_pos (by linarith) ht0
  let μ : ℝ := ((1 - t) / t) * L
  have hmu_pos : 0 < μ := mul_pos hcoef_pos hLpos
  have hCFu : C - F = μ • u := by
    rw [hCF, hFAu, smul_smul]
  have hhb_norm : ‖B - F‖ = L := by
    rw [dist_eq_norm, dist_eq_norm] at hFA
    have := hFA
    rw [norm_sub_rev F B] at this
    exact this.symm
  let bhat : Plane := (1 / L) • (B - F)
  have hbhat_norm : ‖bhat‖ = 1 := by
    dsimp [bhat]
    exact norm_unit_smul L hLpos (B - F) hhb_norm
  let p : ℝ := inner ℝ bhat u
  let q : ℝ := inner ℝ bhat (perp u)
  have hbhat_decomp : bhat = p • u + q • perp u := by
    dsimp [p, q]
    exact expand_in_basis u bhat hu_norm
  have hp2q2 : p ^ 2 + q ^ 2 = 1 := by
    have h1 : ‖p • u + q • perp u‖ ^ 2 = 1 := by
      rw [← hbhat_decomp, hbhat_norm]; norm_num
    rw [norm_sq_basis u hu_norm p q] at h1
    exact h1
  have hBdecomp : B - F = L • (p • u + q • perp u) := by
    have : B - F = L • bhat := by
      dsimp [bhat]
      rw [smul_smul, mul_one_div_cancel (ne_of_gt hLpos), one_smul]
    rw [this, hbhat_decomp]
  have hFB_eq : F - B = (-(L * p)) • u + (-(L * q)) • perp u := by
    have h := congrArg Neg.neg hBdecomp
    rw [neg_sub] at h
    rw [h, neg_smul, smul_add, smul_smul, smul_smul]
    module
  have hCB_eq : C - B = (μ - L * p) • u + (-(L * q)) • perp u := by
    calc C - B = (C - F) - (B - F) := by module
      _ = μ • u - L • (p • u + q • perp u) := by rw [hCFu, hBdecomp]
      _ = (μ - L * p) • u + (-(L * q)) • perp u := by
        rw [sub_smul, smul_add, smul_smul, smul_smul]
        module
  have hright' := hright
  rw [hFB_eq, hCB_eq, inner_basis u hu_norm] at hright'
  have hright'' : L ^ 2 - L * p * μ = 0 := by
    nlinarith [hright', hp2q2]
  have hpμ : p * μ = L := by
    nlinarith [hright'', hLpos]
  have hp_pos : 0 < p := by
    nlinarith [hpμ, hLpos, hmu_pos]
  have hp_ne : p ≠ 0 := ne_of_gt hp_pos
  have hμ_eq : μ = L / p := by
    field_simp [hp_ne]
    linarith [hpμ]
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hnoncol
    have hFB0 : F - B = (-(L * p)) • u := by
      rw [hFB_eq, hq0]; simp
    have hCB0 : C - B = (μ - L * p) • u := by
      rw [hCB_eq, hq0]; simp
    rw [hFB0, hCB0, cross_smul_smul]
  refine ⟨L, p, q, u, perp u, hLpos, hp_pos, hq_ne, hp2q2, hu_norm, rfl, ?_, ?_, ?_⟩
  · rw [← hFAu]; module
  · rw [← hBdecomp]; module
  · rw [show C = F + (C - F) by module, hCFu, hμ_eq]


private lemma coord_D {A B C D F : Plane} {L p q : ℝ} {u v : Plane}
    (hL : 0 < L) (hp : 0 < p) (hpq : p ^ 2 + q ^ 2 = 1) (hu : ‖u‖ = 1) (hv : v = perp u)
    (hA : A = F - L • u) (hB : B = F + L • (p • u + q • v))
    (hC : C = F + (L / p) • u)
    (hDA : dist D A = dist D C) (hbis : onInternalBisector A D B C) :
    D = F + L • (((1 - p) / (2 * p)) • u - (q / (2 * p)) • v) := by
  subst v
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have h1p : 0 < 1 + p := by linarith
  have hBsub : B - A = L • ((p + 1) • u + q • perp u) := by
    have h1 : F + L • (p • u + q • perp u) - (F - L • u)
        = L • (p • u + q • perp u) + L • u := by module
    rw [hB, hA, h1, ← smul_add]
    congr 1
    calc p • u + q • perp u + u = (p • u + u) + q • perp u := by module
      _ = (p + 1) • u + q • perp u := by rw [add_smul, one_smul]
  have hBnorm_sq : ‖B - A‖ ^ 2 = 2 * L ^ 2 * (1 + p) := by
    rw [hBsub]
    have heq : L • ((p + 1) • u + q • perp u)
        = (L * (p + 1)) • u + (L * q) • perp u := by
      rw [smul_add, smul_smul, smul_smul]
    rw [heq, norm_sq_basis u hu]
    nlinarith [hpq]
  have hBnorm_pos : 0 < ‖B - A‖ := by
    have hn := norm_nonneg (B - A)
    nlinarith [hBnorm_sq, hL, hp]
  have hBnorm_sq' : ‖B - A‖ ^ 2 = L ^ 2 * (2 * (1 + p)) := by
    rw [hBnorm_sq]; ring
  let eB : Plane := (1 / ‖B - A‖) • (B - A)
  have heB_norm : ‖eB‖ = 1 := by
    dsimp [eB]
    exact norm_unit_smul ‖B - A‖ hBnorm_pos (B - A) rfl
  let a : ℝ := inner ℝ eB u
  let b : ℝ := inner ℝ eB (perp u)
  have heB_decomp : eB = a • u + b • perp u := by
    dsimp [a, b]
    exact expand_in_basis u eB hu
  have ha_eq : a = L * (p + 1) / ‖B - A‖ := by
    dsimp [a, eB]
    rw [inner_smul_left]
    have hinner : inner ℝ (B - A) u = L * (p + 1) := by
      rw [hBsub]
      have heq : L • ((p + 1) • u + q • perp u)
          = (L * (p + 1)) • u + (L * q) • perp u := by
        rw [smul_add, smul_smul, smul_smul]
      rw [heq, inner_basis_left u hu]
    rw [hinner]
    simp only [starRingEnd_apply, star_trivial]
    rw [div_eq_mul_inv]
    ring
  have hb_eq' : b = L * q / ‖B - A‖ := by
    dsimp [b, eB]
    rw [inner_smul_left]
    have hinner : inner ℝ (B - A) (perp u) = L * q := by
      rw [hBsub]
      have heq : L • ((p + 1) • u + q • perp u)
          = (L * (p + 1)) • u + (L * q) • perp u := by
        rw [smul_add, smul_smul, smul_smul]
      rw [heq, inner_basis_perp u hu]
    rw [hinner]
    simp only [starRingEnd_apply, star_trivial]
    rw [div_eq_mul_inv]
    ring
  have ha_sq : a ^ 2 = (1 + p) / 2 := by
    rw [ha_eq, div_pow, hBnorm_sq']
    have hN : ‖B - A‖ ≠ 0 := ne_of_gt hBnorm_pos
    field_simp [hN]
    ring
  have h2ab : 2 * a * b = q := by
    rw [ha_eq, hb_eq']
    have hN : ‖B - A‖ ≠ 0 := ne_of_gt hBnorm_pos
    field_simp [hN]
    rw [show ‖B - A‖ ^ 2 = L ^ 2 * (2 * (1 + p)) by rw [hBnorm_sq]; ring]
    ring
  have ha_pos : 0 < a := by
    rw [ha_eq]
    exact div_pos (mul_pos hL (by linarith)) hBnorm_pos
  have heB_sq : a ^ 2 + b ^ 2 = 1 := by
    have h : ‖a • u + b • perp u‖ ^ 2 = 1 := by
      rw [← heB_decomp, heB_norm]; norm_num
    rwa [norm_sq_basis u hu] at h
  have hCAeq : C - A = (L + L / p) • u := by
    rw [hC, hA]
    have hss : L + L / p = L / p + L := by ring
    rw [hss]
    module
  have hCAne : C - A ≠ 0 := by
    intro h0
    have hzero : (L + L / p) • u = 0 := by rw [← hCAeq]; exact h0
    rcases smul_eq_zero.mp hzero with h | h
    · have hppos : 0 < L / p := div_pos hL hp
      linarith
    · have : ‖u‖ = 0 := by rw [h, norm_zero]
      linarith [hu]
  have hDAne : D - A ≠ 0 := by
    intro h0
    have hDeq : D = A := sub_eq_zero.mp h0
    have hDAzero : dist D A = 0 := by rw [hDeq, dist_self]
    have hDCzero : dist D C = 0 := by rw [← hDA]; exact hDAzero
    have hDC : D = C := dist_eq_zero.mp hDCzero
    have hCA : C = A := by rw [← hDC, hDeq]
    exact hCAne (by rw [hCA, sub_self])
  have hDnorm_pos : 0 < ‖D - A‖ := norm_pos_iff.mpr hDAne
  let s : ℝ := ‖D - A‖
  have hs_pos : 0 < s := hDnorm_pos
  let eD : Plane := (1 / s) • (D - A)
  have heD_norm : ‖eD‖ = 1 := by
    dsimp [eD]
    exact norm_unit_smul s hs_pos (D - A) rfl
  have hs_eD : s • eD = D - A := by
    dsimp [eD]
    rw [smul_smul, mul_one_div_cancel (ne_of_gt hs_pos), one_smul]
  obtain ⟨tD, htD0, hbisC⟩ := hbis
  have htDne : tD ≠ 0 := ne_of_gt htD0
  have hCbis : C = A + tD • (eD + eB) := by
    rw [hbisC]
    dsimp [eD, eB, s, bisectorDir]
  have hCbis' : C - A = tD • (eD + eB) := by rw [hCbis]; module
  let lam : ℝ := (L + L / p) / tD
  have hlam_pos : 0 < lam := div_pos (by positivity) htD0
  have hsum : eD + eB = lam • u := by
    have h := hCbis'
    rw [hCAeq] at h
    dsimp [lam]
    calc eD + eB = (1 / tD) • (tD • (eD + eB)) := by
          rw [smul_smul, one_div_mul_cancel htDne, one_smul]
      _ = (1 / tD) • ((L + L / p) • u) := by rw [h]
      _ = ((L + L / p) / tD) • u := by
          rw [smul_smul]
          congr 1
          ring
  have heD_eq : eD = (lam - a) • u + (-b) • perp u := by
    have h := hsum
    rw [heB_decomp] at h
    have h1 : eD = lam • u - (a • u + b • perp u) := by
      calc eD = (eD + (a • u + b • perp u)) - (a • u + b • perp u) := by module
        _ = lam • u - (a • u + b • perp u) := by rw [h]
    rw [h1]
    have h2 : lam • u - (a • u + b • perp u)
        = (lam - a) • u + (-b) • perp u := by
      module
    exact h2
  have heD_sq : (lam - a) ^ 2 + (-b) ^ 2 = 1 := by
    have h : ‖(lam - a) • u + (-b) • perp u‖ ^ 2 = 1 := by
      rw [← heD_eq, heD_norm]; norm_num
    rwa [norm_sq_basis u hu] at h
  have hlam : lam = 2 * a := by
    nlinarith [heD_sq, heB_sq, hlam_pos, ha_pos]
  have heD_form : eD = a • u + (-b) • perp u := by
    rw [heD_eq, hlam]
    congr 1
    ring_nf
  have hDA_sq : ‖D - C‖ ^ 2 = ‖D - A‖ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm] at hDA
    rw [← hDA]
  have hDC_eq : D - C = (s * a - (L + L / p)) • u + (-(s * b)) • perp u := by
    have h1 : D - C = s • eD - (L + L / p) • u := by
      rw [show D - C = (D - A) - (C - A) by module, hs_eD, hCAeq]
    rw [h1, heD_form]
    rw [smul_add, smul_smul, smul_smul]
    rw [show s * (-b) = -(s * b) by ring]
    rw [sub_smul]
    module
  have hDC_sq : ‖D - C‖ ^ 2 = (s * a - (L + L / p)) ^ 2 + (s * b) ^ 2 := by
    rw [hDC_eq, norm_sq_basis u hu]
    ring
  have hDA_norm_sq : ‖D - A‖ ^ 2 = s ^ 2 := by
    dsimp [s]
  have hEq : 2 * s * a * (L + L / p) = (L + L / p) ^ 2 := by
    have h1 := hDA_sq
    rw [hDC_sq, hDA_norm_sq] at h1
    have hexp : (s * a - (L + L / p)) ^ 2 + (s * b) ^ 2
        = s ^ 2 * (a ^ 2 + b ^ 2) - 2 * s * a * (L + L / p) + (L + L / p) ^ 2 := by
      ring
    rw [heB_sq, mul_one] at hexp
    rw [hexp] at h1
    linarith [h1]
  have hLsum_pos : 0 < L + L / p := by positivity
  have h2sa : 2 * s * a = L + L / p := by
    have hfac : (L + L / p) * (2 * s * a - (L + L / p)) = 0 := by linarith [hEq]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · linarith
  have hsa : s * a = (L + L / p) / 2 := by linarith [h2sa]
  have hb_ratio : b = a * (q / (1 + p)) := by
    have h1pne : 1 + p ≠ 0 := ne_of_gt h1p
    have hane : a ≠ 0 := ne_of_gt ha_pos
    field_simp [h1pne, hane]
    rw [show 1 + p = 2 * a ^ 2 by linarith [ha_sq]]
    rw [show q = 2 * a * b by linarith [h2ab]]
    ring
  have hsb : s * b = L * q / (2 * p) := by
    rw [hb_ratio]
    have h1 : s * (a * (q / (1 + p))) = (s * a) * (q / (1 + p)) := by ring
    rw [h1, hsa]
    field_simp [h1p.ne', hp_ne]
    ring
  have hcoefu : s * a - L = L * ((1 - p) / (2 * p)) := by
    rw [hsa]
    field_simp [hp_ne]
    ring
  have hcoefv : -(s * b) = -(L * (q / (2 * p))) := by rw [hsb]; ring
  calc D = A + (D - A) := by module
    _ = (F - L • u) + s • eD := by rw [← hs_eD, hA]
    _ = F + ((s * a) - L) • u + (-(s * b)) • perp u := by
      rw [heD_form, smul_add, smul_smul, smul_smul]
      rw [show s * (-b) = -(s * b) by ring]
      module
    _ = F + (L * ((1 - p) / (2 * p))) • u + (-(L * (q / (2 * p)))) • perp u := by
      rw [hcoefu, hcoefv]
    _ = F + L • (((1 - p) / (2 * p)) • u - (q / (2 * p)) • perp u) := by
      rw [smul_sub, smul_smul, smul_smul, neg_smul]
      module


private lemma coord_E {A C D E F : Plane} {L p q : ℝ} {u v : Plane}
    (hL : 0 < L) (hp : 0 < p) (hpq : p ^ 2 + q ^ 2 = 1) (hu : ‖u‖ = 1) (hv : v = perp u)
    (hA : A = F - L • u) (hC : C = F + (L / p) • u)
    (hD : D = F + L • (((1 - p) / (2 * p)) • u - (q / (2 * p)) • v))
    (hEA : dist E A = dist E D) (hbis : onInternalBisector A E C D) :
    E = F + L • (((-1 / 2 : ℝ)) • u - (q / (2 * p)) • v) := by
  subst v
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have h1p : 0 < 1 + p := by linarith
  have hCAeq : C - A = (L + L / p) • u := by
    rw [hC, hA]
    have hss : L + L / p = L / p + L := by ring
    rw [hss]
    module
  have hLsum_pos : 0 < L + L / p := by positivity
  have hDsub : D - A = (L / (2 * p)) • ((1 + p) • u - q • perp u) := by
    have hcoefu : L * ((1 - p) / (2 * p)) + L = (L / (2 * p)) * (1 + p) := by
      field_simp [hp_ne]; ring
    have hcoefv : -(L * (q / (2 * p))) = -((L / (2 * p)) * q) := by ring
    calc D - A = (L * ((1 - p) / (2 * p))) • u + (-(L * (q / (2 * p)))) • perp u + L • u := by
          rw [hD, hA, smul_sub, smul_smul, smul_smul, neg_smul]
          module
      _ = (L * ((1 - p) / (2 * p)) + L) • u + (-(L * (q / (2 * p)))) • perp u := by
          rw [add_smul]
          module
      _ = ((L / (2 * p)) * (1 + p)) • u + (-((L / (2 * p)) * q)) • perp u := by
          rw [hcoefu, hcoefv]
      _ = (L / (2 * p)) • ((1 + p) • u - q • perp u) := by
          rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, neg_smul]
  have hsD_sq : ‖D - A‖ ^ 2 = L ^ 2 * (1 + p) / (2 * p ^ 2) := by
    rw [hDsub]
    have heq : (L / (2 * p)) • ((1 + p) • u - q • perp u)
        = ((L / (2 * p)) * (1 + p)) • u + (-((L / (2 * p)) * q)) • perp u := by
      module
    rw [heq, norm_sq_basis u hu]
    field_simp [hp_ne]
    nlinarith [hpq]
  have hsD_pos : 0 < ‖D - A‖ := by
    have hn := norm_nonneg (D - A)
    have hpos : 0 < L ^ 2 * (1 + p) / (2 * p ^ 2) := by positivity
    nlinarith [hsD_sq, hn]
  let sD : ℝ := ‖D - A‖
  have hsDp : 0 < sD := hsD_pos
  let eD : Plane := (1 / sD) • (D - A)
  have heD_norm : ‖eD‖ = 1 := by
    dsimp [eD]
    exact norm_unit_smul sD hsDp (D - A) rfl
  have hsD_eD : sD • eD = D - A := by
    dsimp [eD]
    rw [smul_smul, mul_one_div_cancel (ne_of_gt hsDp), one_smul]
  let a : ℝ := inner ℝ eD u
  let bD : ℝ := inner ℝ eD (perp u)
  have heD_decomp : eD = a • u + bD • perp u := by
    dsimp [a, bD]
    exact expand_in_basis u eD hu
  have heD_sq : a ^ 2 + bD ^ 2 = 1 := by
    have h : ‖a • u + bD • perp u‖ ^ 2 = 1 := by
      rw [← heD_decomp, heD_norm]; norm_num
    rwa [norm_sq_basis u hu] at h
  have ha_eq : a = (L / (2 * p)) * (1 + p) / sD := by
    dsimp [a, eD]
    rw [inner_smul_left]
    have hinner : inner ℝ (D - A) u = (L / (2 * p)) * (1 + p) := by
      rw [hDsub]
      have heq : (L / (2 * p)) • ((1 + p) • u - q • perp u)
          = ((L / (2 * p)) * (1 + p)) • u + (-((L / (2 * p)) * q)) • perp u := by
        module
      rw [heq, inner_basis_left u hu]
    rw [hinner]
    simp only [starRingEnd_apply, star_trivial]
    rw [div_eq_mul_inv]
    ring
  have hbD_eq : bD = -((L / (2 * p)) * q) / sD := by
    dsimp [bD, eD]
    rw [inner_smul_left]
    have hinner : inner ℝ (D - A) (perp u) = -((L / (2 * p)) * q) := by
      rw [hDsub]
      have heq : (L / (2 * p)) • ((1 + p) • u - q • perp u)
          = ((L / (2 * p)) * (1 + p)) • u + (-((L / (2 * p)) * q)) • perp u := by
        module
      rw [heq, inner_basis_perp u hu]
    rw [hinner]
    simp only [starRingEnd_apply, star_trivial]
    rw [div_eq_mul_inv]
    ring
  have ha_sq : a ^ 2 = (1 + p) / 2 := by
    rw [ha_eq]
    have hsd : sD ^ 2 = L ^ 2 * (1 + p) / (2 * p ^ 2) := hsD_sq
    rw [div_pow, hsd]
    field_simp [hp_ne]
  have h2abD : 2 * a * bD = -q := by
    rw [ha_eq, hbD_eq]
    have hsd : sD ^ 2 = L ^ 2 * (1 + p) / (2 * p ^ 2) := hsD_sq
    have hsDne : sD ≠ 0 := ne_of_gt hsDp
    field_simp [hsDne, hp_ne]
    rw [hsd]
    field_simp [hp_ne]
  have ha_pos : 0 < a := by
    rw [ha_eq]
    have hnum : 0 < (L / (2 * p)) * (1 + p) := by positivity
    exact div_pos hnum hsDp
  have hDAne : D - A ≠ 0 := norm_pos_iff.mp hsDp
  have hEAne : E - A ≠ 0 := by
    intro h0
    have hEeq : E = A := sub_eq_zero.mp h0
    have hEAzero : dist E A = 0 := by rw [hEeq, dist_self]
    have hEDzero : dist E D = 0 := by rw [← hEA]; exact hEAzero
    have hED : E = D := dist_eq_zero.mp hEDzero
    apply hDAne
    rw [← hED, hEeq, sub_self]
  have hEnorm_pos : 0 < ‖E - A‖ := norm_pos_iff.mpr hEAne
  let sE : ℝ := ‖E - A‖
  have hsEp : 0 < sE := hEnorm_pos
  let eE : Plane := (1 / sE) • (E - A)
  have heE_norm : ‖eE‖ = 1 := by
    dsimp [eE]
    exact norm_unit_smul sE hsEp (E - A) rfl
  have hsE_eE : sE • eE = E - A := by
    dsimp [eE]
    rw [smul_smul, mul_one_div_cancel (ne_of_gt hsEp), one_smul]
  obtain ⟨tE, htE0, hbisD⟩ := hbis
  have htEne : tE ≠ 0 := ne_of_gt htE0
  have heC_eq : (1 / ‖C - A‖) • (C - A) = u := by
    have hnorm : ‖C - A‖ = L + L / p := by
      rw [hCAeq, norm_smul, Real.norm_eq_abs, abs_of_pos hLsum_pos, hu, mul_one]
    rw [hnorm, hCAeq, smul_smul, one_div_mul_cancel (ne_of_gt hLsum_pos), one_smul]
  have hCbis : D = A + tE • (eE + u) := by
    rw [hbisD]
    dsimp [eE, sE, bisectorDir]
    rw [heC_eq]
  have hCbis' : D - A = tE • (eE + u) := by rw [hCbis]; module
  have hDA_eD : D - A = sD • eD := by rw [hsD_eD]
  let lam : ℝ := sD / tE
  have hlam_pos : 0 < lam := div_pos hsDp htE0
  have hsum : eE + u = lam • eD := by
    have h := hCbis'
    rw [hDA_eD] at h
    dsimp [lam]
    calc eE + u = (1 / tE) • (tE • (eE + u)) := by
          rw [smul_smul, one_div_mul_cancel htEne, one_smul]
      _ = (1 / tE) • (sD • eD) := by rw [h]
      _ = (sD / tE) • eD := by
          rw [smul_smul]
          congr 1
          ring
  have heE_eq : eE = (lam * a - 1) • u + (lam * bD) • perp u := by
    have h := hsum
    rw [heD_decomp] at h
    have h1 : eE = lam • (a • u + bD • perp u) - u := by
      calc eE = (eE + u) - u := by module
        _ = lam • (a • u + bD • perp u) - u := by rw [h]
    rw [h1, smul_add, smul_smul, smul_smul, sub_smul, one_smul]
    module
  have heE_sq : (lam * a - 1) ^ 2 + (lam * bD) ^ 2 = 1 := by
    have h : ‖(lam * a - 1) • u + (lam * bD) • perp u‖ ^ 2 = 1 := by
      rw [← heE_eq, heE_norm]; norm_num
    rwa [norm_sq_basis u hu] at h
  have hlam : lam = 2 * a := by
    have h1 : (lam * a - 1) ^ 2 + (lam * bD) ^ 2
        = lam ^ 2 * (a ^ 2 + bD ^ 2) - 2 * lam * a + 1 := by ring
    rw [heD_sq, mul_one, heE_sq] at h1
    have hquad : lam ^ 2 - 2 * lam * a = 0 := by linarith [h1]
    have hfac : lam * (lam - 2 * a) = 0 := by nlinarith [hquad]
    rcases mul_eq_zero.mp hfac with h | h
    · linarith [hlam_pos, h]
    · linarith [h]
  have heE_form : eE = p • u + (-q) • perp u := by
    rw [heE_eq, hlam]
    have h1 : 2 * a * a - 1 = p := by
      have h := ha_sq; rw [sq] at h; linarith [h]
    have h2 : 2 * a * bD = -q := by linarith [h2abD]
    rw [show 2 * a * a - 1 = p from h1, show 2 * a * bD = -q from h2]
  have hinner_eE_eD : inner ℝ eE eD = a := by
    have h : eE = (2 * a) • eD - u := by
      have hh := hsum
      rw [hlam] at hh
      calc eE = (eE + u) - u := by module
        _ = (2 * a) • eD - u := by rw [hh]
    rw [h]
    rw [inner_sub_left, inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    have heD_self : inner ℝ eD eD = 1 := by
      rw [real_inner_self_eq_norm_sq, heD_norm]; norm_num
    have hued : inner ℝ u eD = a := by
      rw [real_inner_comm]
    rw [heD_self, hued]
    ring
  have hEA_norm : ‖E - A‖ = ‖E - D‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hEA
    exact hEA
  have hED_sq : ‖E - D‖ ^ 2 = sE ^ 2 - 2 * sE * sD * a + sD ^ 2 := by
    have hED_eq : E - D = sE • eE - sD • eD := by rw [hsE_eE, hsD_eD]; module
    rw [hED_eq, norm_sub_sq_real]
    have h1 : ‖sE • eE‖ ^ 2 = sE ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsEp, heE_norm, mul_one]
    have h2 : ‖sD • eD‖ ^ 2 = sD ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsDp, heD_norm, mul_one]
    have h3 : inner ℝ (sE • eE) (sD • eD) = sE * sD * a := by
      rw [inner_smul_left, inner_smul_right]
      simp only [starRingEnd_apply, star_trivial]
      rw [hinner_eE_eD]
      ring
    rw [h1, h2, h3]
    ring
  have hsE_eq : sE = L / (2 * p) := by
    have hsq : sE ^ 2 = ‖E - D‖ ^ 2 := by rw [← hEA_norm]
    have heq : 2 * sE * sD * a = sD ^ 2 := by
      rw [hED_sq] at hsq
      linarith [hsq]
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hsD_ne : sD ≠ 0 := ne_of_gt hsDp
    have h2a : 2 * sE * a = sD := by
      have := congrArg (fun z => z / sD) heq
      field_simp [hsD_ne] at this
      linarith [this]
    have hsE' : sE = sD / (2 * a) := by
      field_simp [ha_ne]
      linarith [h2a]
    rw [hsE', ha_eq]
    have hsd : sD ^ 2 = L ^ 2 * (1 + p) / (2 * p ^ 2) := hsD_sq
    field_simp [hsD_ne, hp_ne]
    rw [hsd]
    field_simp [hp_ne]
  have hcoefu : (L / (2 * p)) * p = L / 2 := by field_simp [hp_ne]
  have hcoefv : (L / (2 * p)) * (-q) = -(L * q / (2 * p)) := by ring
  calc E = A + (E - A) := by module
    _ = (F - L • u) + sE • eE := by rw [← hsE_eE, hA]
    _ = F + (-(L / 2)) • u + (-(L * q / (2 * p))) • perp u := by
      rw [heE_form, hsE_eq, smul_add, smul_smul, smul_smul]
      rw [hcoefu, hcoefv]
      module
    _ = F + L • (((-1 / 2 : ℝ)) • u - (q / (2 * p)) • perp u) := by
      rw [smul_sub, smul_smul, smul_smul]
      have hhalf : L * (-1 / 2 : ℝ) = -(L / 2) := by ring
      have hq : L * (q / (2 * p)) = L * q / (2 * p) := by ring
      rw [hhalf, hq]
      module


private lemma coord_M {C F M : Plane} {L p : ℝ} {u : Plane}
    (hp : 0 < p) (hC : C = F + (L / p) • u) (hM : M = midpoint C F) :
    M = F + (L / (2 * p)) • u := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  rw [hM, midpoint, hC]
  rw [show ((1 : ℝ) / 2) • (F + (L / p) • u + F)
      = F + ((1 / 2) * (L / p)) • u by module]
  congr 1
  field_simp [hp_ne]

private lemma coord_X {A M E X F : Plane} {L p q : ℝ} {u v : Plane}
    (hp : 0 < p) (hA : A = F - L • u)
    (hE : E = F + L • (((-1 / 2 : ℝ)) • u - (q / (2 * p)) • v))
    (hM : M = F + (L / (2 * p)) • u) (hpara : A + X = M + E) :
    X = F + L • (((1 + p) / (2 * p)) • u - (q / (2 * p)) • v) := by
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hXeq : X = M + E - A := by
    calc X = (A + X) - A := by module
      _ = (M + E) - A := by rw [hpara]
  rw [hXeq, hM, hE, hA]
  have hcoefu : L / (2 * p) + L * (-1 / 2 : ℝ) + L = L * ((1 + p) / (2 * p)) := by
    field_simp [hp_ne]
    ring
  have hcoefv : L * (-(q / (2 * p))) = -(L * (q / (2 * p))) := by ring
  calc (F + (L / (2 * p)) • u) + (F + L • (((-1 / 2 : ℝ)) • u - (q / (2 * p)) • v))
        - (F - L • u)
      = F + (L / (2 * p) + L * (-1 / 2 : ℝ) + L) • u
          + (L * (-(q / (2 * p)))) • v := by
        module
    _ = F + (L * ((1 + p) / (2 * p))) • u + (-(L * (q / (2 * p)))) • v := by
        rw [hcoefu, hcoefv]
    _ = F + L • (((1 + p) / (2 * p)) • u - (q / (2 * p)) • v) := by
        module

private lemma onLine_of_rel {A B P F : Plane} {a b c : Plane}
    (t : ℝ) (hA : A - F = a) (hB : B - F = b) (hP : P - F = c)
    (h : c = a + t • (b - a)) : onLine A B P := by
  refine ⟨t, ?_⟩
  have hP' : P = F + c := by rw [← hP]; module
  have hA' : A = F + a := by rw [← hA]; module
  have hB' : B = F + b := by rw [← hB]; module
  rw [hP', hA', hB', h]
  module


private lemma rel_FX (p q : ℝ) (hp : p ≠ 0) (h1p : 1 + p ≠ 0) (u v : Plane) :
    let t : ℝ := 1 / (2 * (1 + p))
    (1 / (4 * p)) • u - (q / (4 * p * (1 + p))) • v
      = t • (((1 + p) / (2 * p)) • u - (q / (2 * p)) • v) := by
  intro t
  have hcu : 1 / (4 * p) = t * ((1 + p) / (2 * p)) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  have hcv : q / (4 * p * (1 + p)) = t * (q / (2 * p)) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  rw [hcu, hcv, smul_sub]
  module

private lemma rel_ME (p q : ℝ) (hp : p ≠ 0) (h1p : 1 + p ≠ 0) (u v : Plane) :
    let t : ℝ := 1 / (2 * (1 + p))
    (1 / (4 * p)) • u - (q / (4 * p * (1 + p))) • v
      = (1 / (2 * p)) • u + t • ((((-1 / 2 : ℝ)) • u - (q / (2 * p)) • v)
          - (1 / (2 * p)) • u) := by
  intro t
  have hcu : 1 / (4 * p) = 1 / (2 * p) + t * (-1 / 2 - 1 / (2 * p)) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  have hcv : q / (4 * p * (1 + p)) = t * (q / (2 * p)) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  rw [hcu, hcv, smul_sub]
  module


private lemma rel_BD (p q : ℝ) (hp : p ≠ 0) (h1p : 1 + p ≠ 0) (u v : Plane) :
    let t : ℝ := (1 + 2 * p) / (2 * (1 + p))
    (1 / (4 * p)) • u - (q / (4 * p * (1 + p))) • v
      = (p • u + q • v) + t • ((((1 - p) / (2 * p)) • u - (q / (2 * p)) • v)
          - (p • u + q • v)) := by
  intro t
  have hcu : 1 / (4 * p) = p + t * (((1 - p) / (2 * p)) - p) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  have hcv : q / (4 * p * (1 + p)) = -(q + t * (-(q / (2 * p)) - q)) := by
    dsimp [t]; field_simp [hp, h1p]; ring
  rw [hcu, hcv]
  rw [smul_sub, smul_sub, smul_add]
  simp only [neg_smul]
  module

public theorem imo_2016_p1 : statement := by
  intro A B C D E F M X hnoncol hright hbetween hFA hDA hbisD hEA hbisE hM hpara
  obtain ⟨L, p, q, u, v, hL, hp, hq_ne, hpq, hu, hv, hA, hB, hC⟩ :=
    setup hnoncol hright hbetween hFA
  have hD := coord_D hL hp hpq hu hv hA hB hC hDA hbisD
  have hE := coord_E hL hp hpq hu hv hA hC hD hEA hbisE
  have hM' := coord_M hp hC hM
  have hX' := coord_X hp hA hE hM' hpara
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have h1p_pos : 0 < 1 + p := by linarith
  have h1p_ne : 1 + p ≠ 0 := ne_of_gt h1p_pos
  let c0 : Plane := (1 / (4 * p)) • u - (q / (4 * p * (1 + p))) • v
  let P : Plane := F + L • c0
  have hP : P = F + L • ((1 / (4 * p)) • u - (q / (4 * p * (1 + p))) • v) := rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · refine ⟨(1 + 2 * p) / (2 * (1 + p)), ?_⟩
    have hrel := rel_BD p q hp_ne h1p_ne u v
    dsimp only at hrel
    rw [hP, hB, hD]
    have hrel' : L • c0
        = L • (p • u + q • v)
          + ((1 + 2 * p) / (2 * (1 + p))) •
              (L • (((1 - p) / (2 * p)) • u - (q / (2 * p)) • v)
                - L • (p • u + q • v)) := by
      dsimp [c0]
      rw [hrel]
      module
    rw [hrel']
    module
  · refine ⟨1 / (2 * (1 + p)), ?_⟩
    have hrel := rel_FX p q hp_ne h1p_ne u v
    dsimp only at hrel
    rw [hP, hX']
    have hrel' : L • c0
        = (1 / (2 * (1 + p))) •
            (L • (((1 + p) / (2 * p)) • u - (q / (2 * p)) • v)) := by
      dsimp [c0]
      rw [hrel]
      module
    rw [hrel']
    module
  · refine ⟨1 / (2 * (1 + p)), ?_⟩
    have hrel := rel_ME p q hp_ne h1p_ne u v
    dsimp only at hrel
    rw [hP, hM', hE]
    have hrel' : L • c0
        = L • ((1 / (2 * p)) • u)
          + (1 / (2 * (1 + p))) •
              (L • ((((-1 / 2 : ℝ)) • u - (q / (2 * p)) • v))
                - L • ((1 / (2 * p)) • u)) := by
      dsimp [c0]
      rw [hrel]
      module
    rw [hrel']
    module

end Imo2016P1







