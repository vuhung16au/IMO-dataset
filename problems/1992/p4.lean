/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1992/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1992P4` -> `Imo1992P4`; `public theorem main`
-> `public theorem imo_1992_p4`; this provenance header added.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

namespace Imo1992P4

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := ℝ × ℝ

/-- The planar cross product (determinant) of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

/-- The squared Euclidean norm of a planar vector. -/
@[expose] public def sqnorm (u : Plane) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- The centre of the normalized circle. -/
@[expose] public def center : Plane := (0, 1)

/-- `X` lies on the normalized tangent line `ℓ`, which is the `x`-axis. -/
@[expose] public def onTangentLine (X : Plane) : Prop := X.2 = 0

/-- The line through `A` and `B` is tangent to the circle of radius `1` about
`center`: the squared distance from the centre to the line, computed as
`cross (B-A) (center-A)^2 / sqnorm (B-A)`, equals `1`. -/
@[expose] public def lineTangent (A B : Plane) : Prop :=
  cross (B - A) (center - A) ^ 2 = sqnorm (B - A)

/-- `C` is the incircle of the triangle `PQR`, in the normalized model where
`C` is the circle of radius `1` about `center = (0,1)`: the triangle is
non-degenerate, the centre is a strict convex combination of the vertices
(so it is interior), and all three side lines are tangent to `C`. -/
@[expose] public def isIncircle (P Q R : Plane) : Prop :=
  P ≠ Q ∧ Q ≠ R ∧ R ≠ P ∧
    (∃ α β γ : ℝ,
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        center = (α * P.1 + β * Q.1 + γ * R.1,
                  α * P.2 + β * Q.2 + γ * R.2)) ∧
    lineTangent P Q ∧ lineTangent Q R ∧ lineTangent R P

/-- Complete statement of IMO 1992 Problem 4, in a normalized coordinate
model.

A direct similarity (translation, rotation, scaling) sends the given circle
`C` to the circle of radius `1` about `(0,1)`, the tangent line `ℓ` to the
`x`-axis, and the tangency point to the origin; direct similarities preserve
midpoints, tangency, incircles and loci, so this normalization loses no
generality. `m` is the coordinate of `M = (m,0)` on `ℓ`. The locus of `P` is
the set of points `(x,y)` with `x = m (2 - y)` and `y > 2`: the open ray from
the point `(0,2)` (the point of the circle diametrically opposite the
tangency point) through `(2m,0)` (the reflection of the tangency point in
`M`), going away from `(2m,0)`. -/
@[expose] public def statement : Prop :=
  ∀ m : ℝ, ∀ P : Plane,
    (∃ Q R : Plane,
        onTangentLine Q ∧ onTangentLine R ∧ Q.1 + R.1 = 2 * m ∧
          isIncircle P Q R) ↔
      (P.1 = m * (2 - P.2) ∧ 2 < P.2)
/-! ### Proof of IMO 1992 Problem 4 -/

private lemma lineTangent_pair_eq (x y q : ℝ) (hy : 0 < y) :
    lineTangent (x, y) (q, 0) ↔ 2 * q * x + (q ^ 2 - 1) * y = 2 * q ^ 2 := by
  unfold lineTangent cross sqnorm center
  simp only [Prod.fst_sub, Prod.snd_sub]
  have hfac : ((q - x) * (1 - y) - (0 - y) * (0 - x)) ^ 2 -
      ((q - x) ^ 2 + (0 - y) ^ 2) =
      y * (2 * q * x + (q ^ 2 - 1) * y - 2 * q ^ 2) := by ring
  constructor
  · intro h
    have h0 : ((q - x) * (1 - y) - (0 - y) * (0 - x)) ^ 2 -
        ((q - x) ^ 2 + (0 - y) ^ 2) = 0 := sub_eq_zero.mpr h
    rw [hfac] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hy))
  · intro h
    have h0 : y * (2 * q * x + (q ^ 2 - 1) * y - 2 * q ^ 2) = 0 := by rw [h]; ring
    have hsub : ((q - x) * (1 - y) - (0 - y) * (0 - x)) ^ 2 -
        ((q - x) ^ 2 + (0 - y) ^ 2) = 0 := by rw [hfac, h0]
    exact sub_eq_zero.mp hsub

private lemma lineTangent_pair_eq' (x y q : ℝ) (hy : 0 < y) :
    lineTangent (q, 0) (x, y) ↔ 2 * q * x + (q ^ 2 - 1) * y = 2 * q ^ 2 := by
  unfold lineTangent cross sqnorm center
  simp only [Prod.fst_sub, Prod.snd_sub]
  have hfac : ((x - q) * (1 - 0) - (y - 0) * (0 - q)) ^ 2 -
      ((x - q) ^ 2 + (y - 0) ^ 2) =
      y * (2 * q * x + (q ^ 2 - 1) * y - 2 * q ^ 2) := by ring
  constructor
  · intro h
    have h0 : ((x - q) * (1 - 0) - (y - 0) * (0 - q)) ^ 2 -
        ((x - q) ^ 2 + (y - 0) ^ 2) = 0 := sub_eq_zero.mpr h
    rw [hfac] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (ne_of_gt hy))
  · intro h
    have h0 : y * (2 * q * x + (q ^ 2 - 1) * y - 2 * q ^ 2) = 0 := by rw [h]; ring
    have hsub : ((x - q) * (1 - 0) - (y - 0) * (0 - q)) ^ 2 -
        ((x - q) ^ 2 + (y - 0) ^ 2) = 0 := by rw [hfac, h0]
    exact sub_eq_zero.mp hsub

private lemma tangent_eq_root (m x y t u : ℝ) (hsum : t + u = 2 * m)
    (hline : x = m * (2 - y)) (hp : y * (t * u + 1) = 2 * (t * u)) :
    2 * t * x + (t ^ 2 - 1) * y = 2 * t ^ 2 := by
  have hm : m = (t + u) / 2 := by linarith
  rw [hline, hm]
  have hring : 2 * t * ((t + u) / 2 * (2 - y)) + (t ^ 2 - 1) * y - 2 * t ^ 2 =
      2 * (t * u) - y * (t * u + 1) := by ring
  nlinarith [hring, hp]

private lemma x_line_of_tangents (m x y q r : ℝ)
    (hq : 2 * q * x + (q ^ 2 - 1) * y = 2 * q ^ 2)
    (hr : 2 * r * x + (r ^ 2 - 1) * y = 2 * r ^ 2)
    (hsum : q + r = 2 * m) (hne : q ≠ r) : x = m * (2 - y) := by
  have hdiff : 2 * (q - r) * x + (q ^ 2 - r ^ 2) * y = 2 * (q ^ 2 - r ^ 2) := by
    nlinarith [hq, hr]
  have hfac : (q - r) * (2 * x + (q + r) * y - 2 * (q + r)) = 0 := by
    nlinarith [hdiff]
  have hlin : 2 * x + (q + r) * y = 2 * (q + r) := by
    have hqne : q - r ≠ 0 := sub_ne_zero.mpr hne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hqne)
  rw [hsum] at hlin
  nlinarith [hlin]

private lemma qr_relation_of_tangent (m x y q r : ℝ) (hsum : q + r = 2 * m)
    (hline : x = m * (2 - y)) (hq : 2 * q * x + (q ^ 2 - 1) * y = 2 * q ^ 2) :
    2 * (q * r) = y * (q * r + 1) := by
  have hm : m = (q + r) / 2 := by linarith
  have hq' : 2 * q * ((q + r) / 2 * (2 - y)) + (q ^ 2 - 1) * y = 2 * q ^ 2 := by
    rw [← hm, ← hline]
    exact hq
  ring_nf at hq'
  linarith [hq']

private lemma two_lt_y_of_neg (y q r : ℝ) (hy : 0 < y)
    (hqr : 2 * (q * r) = y * (q * r + 1)) (hneg : q * r < 0) : 2 < y := by
  have h1neg : 1 + q * r < 0 := by
    by_contra h
    have h1nonneg : 0 ≤ 1 + q * r := le_of_not_gt h
    have : 0 ≤ y * (1 + q * r) := mul_nonneg (le_of_lt hy) h1nonneg
    nlinarith [hqr, hneg, this]
  have h1ne : 1 + q * r ≠ 0 := ne_of_lt h1neg
  have hyform : y = 2 * (q * r) / (1 + q * r) := by
    field_simp [h1ne]
    linarith
  rw [hyform, lt_div_iff_of_neg h1neg]
  linarith

private lemma lineTangent_qr (q r : ℝ) : lineTangent (q, 0) (r, 0) := by
  unfold lineTangent cross sqnorm center
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

public theorem imo_1992_p4 : statement := by
  intro m P
  rcases P with ⟨x, y⟩
  constructor
  · rintro ⟨Q, R, hQline, hRline, hsum, hinc⟩
    rcases Q with ⟨q, qy⟩
    rcases R with ⟨r, ry⟩
    simp only [onTangentLine] at hQline hRline
    subst qy
    subst ry
    rcases hinc with ⟨hPQ, hQR, hRP, hbary, htanPQ, htanQR, htanRP⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsumα, hcenter⟩ := hbary
    have hx0 : 0 = α * x + β * q + γ * r := by
      have h := congrArg Prod.fst hcenter
      simpa [center] using h
    have hy1 : 1 = α * y := by
      have h := congrArg Prod.snd hcenter
      simpa [center] using h
    have hypos : 0 < y := by
      by_contra h
      have hy_nonpos : y ≤ 0 := le_of_not_gt h
      have : α * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) hy_nonpos
      linarith
    have hq : 2 * q * x + (q ^ 2 - 1) * y = 2 * q ^ 2 :=
      (lineTangent_pair_eq x y q hypos).mp htanPQ
    have hr : 2 * r * x + (r ^ 2 - 1) * y = 2 * r ^ 2 :=
      (lineTangent_pair_eq' x y r hypos).mp htanRP
    have hqne : q ≠ r := by
      intro h
      apply hQR
      ext <;> simp [h]
    have hline : x = m * (2 - y) := x_line_of_tangents m x y q r hq hr hsum hqne
    have hqr : 2 * (q * r) = y * (q * r + 1) :=
      qr_relation_of_tangent m x y q r hsum hline hq
    have hq0 : q ≠ 0 := by
      intro hq0eq
      rw [hq0eq] at hq
      norm_num at hq
      linarith
    have hr0 : r ≠ 0 := by
      intro hr0eq
      rw [hr0eq] at hr
      norm_num at hr
      linarith
    have hqrne : q * r ≠ 0 := mul_ne_zero hq0 hr0
    have hqr_neg : q * r < 0 := by
      rcases lt_or_gt_of_ne hqrne with hneg | hpos
      · exact hneg
      · exfalso
        have h1pos : 0 < 1 + q * r := by nlinarith [hqr, hpos, hypos]
        have hm : m = (q + r) / 2 := by linarith
        have hxform : x * (1 + q * r) = q + r := by
          rw [hline, hm]
          have h2 : (2 - y) * (1 + q * r) = 2 := by nlinarith [hqr]
          calc
            (q + r) / 2 * (2 - y) * (1 + q * r) =
                (q + r) / 2 * ((2 - y) * (1 + q * r)) := by ring
            _ = (q + r) / 2 * 2 := by rw [h2]
            _ = q + r := by ring
        have hxform' : x = (q + r) / (1 + q * r) := by
          field_simp [ne_of_gt h1pos]
          linarith [hxform]
        rcases lt_or_gt_of_ne hq0 with hqneg | hqpos
        · have hrneg : r < 0 := by
            by_contra h
            have hrge : 0 ≤ r := le_of_not_gt h
            have hrpos : 0 < r := lt_of_le_of_ne hrge (Ne.symm hr0)
            have : q * r < 0 := mul_neg_of_neg_of_pos hqneg hrpos
            nlinarith
          have hsumneg : q + r < 0 := by linarith
          have hxneg : x < 0 := by
            rw [hxform']
            exact div_neg_of_neg_of_pos hsumneg h1pos
          have h1 : α * x < 0 := mul_neg_of_pos_of_neg hα hxneg
          have h2 : β * q < 0 := mul_neg_of_pos_of_neg hβ hqneg
          have h3 : γ * r < 0 := mul_neg_of_pos_of_neg hγ hrneg
          linarith [hx0]
        · have hrpos : 0 < r := by
            by_contra h
            have hrle : r ≤ 0 := le_of_not_gt h
            have hrneg : r < 0 := lt_of_le_of_ne hrle hr0
            have : q * r < 0 := mul_neg_of_pos_of_neg hqpos hrneg
            nlinarith
          have hsumpos : 0 < q + r := by linarith
          have hxpos : 0 < x := by
            rw [hxform']
            exact div_pos hsumpos h1pos
          have h1 : 0 < α * x := mul_pos hα hxpos
          have h2 : 0 < β * q := mul_pos hβ hqpos
          have h3 : 0 < γ * r := mul_pos hγ hrpos
          linarith [hx0]
    have hy2 : 2 < y := two_lt_y_of_neg y q r hypos hqr hqr_neg
    exact ⟨hline, hy2⟩
  · rintro ⟨hline, hy2⟩
    change x = m * (2 - y) at hline
    change 2 < y at hy2
    have hypos : 0 < y := by linarith
    have h2y : 2 - y ≠ 0 := by linarith
    let p : ℝ := y / (2 - y)
    have hp_neg : p < 0 := by
      dsimp [p]
      exact div_neg_of_pos_of_neg hypos (by linarith)
    have hp_eq : y * (p + 1) = 2 * p := by
      dsimp [p]
      field_simp [h2y]
      ring
    have hDpos : 0 < m ^ 2 - p := by nlinarith [sq_nonneg m, hp_neg]
    let s : ℝ := Real.sqrt (m ^ 2 - p)
    have hs_pos : 0 < s := by
      dsimp [s]
      exact Real.sqrt_pos.mpr hDpos
    have hs2 : s ^ 2 = m ^ 2 - p := by
      dsimp [s]
      exact Real.sq_sqrt (le_of_lt hDpos)
    let q : ℝ := m + s
    let r : ℝ := m - s
    have hsum : q + r = 2 * m := by dsimp [q, r]; ring
    have hqr : q * r = p := by
      dsimp [q, r]
      nlinarith [hs2]
    have hm2lt : m ^ 2 < s ^ 2 := by nlinarith [hs2, hp_neg]
    have hs_abs : |m| < s := abs_lt_of_sq_lt_sq hm2lt (le_of_lt hs_pos)
    have hq_pos : 0 < q := by
      dsimp [q]
      have h := neg_abs_le m
      linarith
    have hr_neg : r < 0 := by
      dsimp [r]
      have h := le_abs_self m
      linarith
    have hqr_pos_diff : 0 < q - r := by linarith
    have hyqr : y * (q * r + 1) = 2 * (q * r) := by
      rw [hqr]
      exact hp_eq
    let S : ℝ := (y - 1) / y
    let W : ℝ := m * ((y - 2) / (y - 1))
    have hS_pos : 0 < S := by
      dsimp [S]
      exact div_pos (by linarith) hypos
    have hcpos : 0 < (y - 2) / (y - 1) := by
      exact div_pos (by linarith) (by linarith)
    have hclt : (y - 2) / (y - 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hW_between : r < W ∧ W < q := by
      rcases le_total (0 : ℝ) m with hm_nonneg | hm_nonpos
      · constructor
        · have hWnonneg : 0 ≤ W := by
            dsimp [W]
            exact mul_nonneg hm_nonneg (le_of_lt hcpos)
          linarith [hr_neg]
        · have hWle : W ≤ m := by
            dsimp [W]
            have h : 0 ≤ m * (1 - (y - 2) / (y - 1)) :=
              mul_nonneg hm_nonneg (by linarith)
            nlinarith
          have hmq : m < q := by dsimp [q]; linarith
          linarith
      · constructor
        · have hWge : m ≤ W := by
            dsimp [W]
            have h : 0 ≤ m * ((y - 2) / (y - 1) - 1) :=
              mul_nonneg_of_nonpos_of_nonpos hm_nonpos (by linarith)
            nlinarith
          have hrm : r < m := by dsimp [r]; linarith
          linarith
        · have hWnonpos : W ≤ 0 := by
            dsimp [W]
            exact mul_nonpos_of_nonpos_of_nonneg hm_nonpos (le_of_lt hcpos)
          linarith [hq_pos]
    let α : ℝ := 1 / y
    let β : ℝ := S * (W - r) / (q - r)
    let γ : ℝ := S * (q - W) / (q - r)
    have hqrdiff_ne : q - r ≠ 0 := ne_of_gt hqr_pos_diff
    have hα_pos : 0 < α := by
      dsimp [α]
      exact div_pos (by norm_num) hypos
    have hβ_pos : 0 < β := by
      dsimp [β]
      exact div_pos (mul_pos hS_pos (by linarith [hW_between.1])) hqr_pos_diff
    have hγ_pos : 0 < γ := by
      dsimp [γ]
      exact div_pos (mul_pos hS_pos (by linarith [hW_between.2])) hqr_pos_diff
    have hαβγ : α + β + γ = 1 := by
      have hyne : y ≠ 0 := ne_of_gt hypos
      dsimp [α, β, γ, S]
      field_simp [hqrdiff_ne, hyne]
      ring
    have hβγ : β * q + γ * r = S * W := by
      dsimp [β, γ]
      field_simp [hqrdiff_ne]
      ring
    have hSW : S * W = -x / y := by
      dsimp [S, W]
      rw [hline]
      have hy1ne : y - 1 ≠ 0 := by linarith
      field_simp [ne_of_gt hypos, hy1ne]
      ring
    have hbary_x : α * x + β * q + γ * r = 0 := by
      have hαx : α * x = x / y := by dsimp [α]; ring
      calc
        α * x + β * q + γ * r = x / y + (β * q + γ * r) := by rw [hαx]; ring
        _ = x / y + S * W := by rw [hβγ]
        _ = x / y + (-x / y) := by rw [hSW]
        _ = 0 := by ring
    have hαy : α * y = 1 := by
      dsimp [α]
      field_simp [ne_of_gt hypos]
    have hcenter : center = (α * x + β * q + γ * r, α * y + β * 0 + γ * 0) := by
      refine Prod.ext ?_ ?_
      · simp [center, hbary_x]
      · simp [center, hαy]
    have hPQ : (x, y) ≠ (q, (0 : ℝ)) := by
      intro h
      have : y = 0 := by simpa using congrArg Prod.snd h
      linarith
    have hQR : (q, (0 : ℝ)) ≠ (r, (0 : ℝ)) := by
      intro h
      have hqr_eq : q = r := by simpa using congrArg Prod.fst h
      linarith
    have hRP : (r, (0 : ℝ)) ≠ (x, y) := by
      intro h
      have : y = 0 := by simpa using (congrArg Prod.snd h).symm
      linarith
    have htangPQ : lineTangent (x, y) (q, 0) := by
      rw [lineTangent_pair_eq x y q hypos]
      exact tangent_eq_root m x y q r hsum hline hyqr
    have htangQR : lineTangent (q, 0) (r, 0) := lineTangent_qr q r
    have htangRP : lineTangent (r, 0) (x, y) := by
      rw [lineTangent_pair_eq' x y r hypos]
      have hsum' : r + q = 2 * m := by linarith
      have hyqr' : y * (r * q + 1) = 2 * (r * q) := by
        rw [mul_comm r q]
        exact hyqr
      exact tangent_eq_root m x y r q hsum' hline hyqr'
    refine ⟨(q, (0 : ℝ)), (r, (0 : ℝ)), ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · simpa using hsum
    · exact ⟨hPQ, hQR, hRP, ⟨α, β, γ, hα_pos, hβ_pos, hγ_pos, hαβγ, hcenter⟩,
        htangPQ, htangQR, htangRP⟩

end Imo1992P4
