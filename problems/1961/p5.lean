/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1961/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1961P5` -> `Imo1961P5`; `public theorem main`
-> `public theorem imo_1961_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

namespace Imo1961P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points; this makes `ABC` a genuine triangle. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt M A B = ∠AMB` and
`angleAt A B C = ∠BAC`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The midpoint of `B` and `C`. -/
@[expose] public noncomputable def midpoint (B C : Plane) : Plane :=
  (1 / 2 : ℝ) • (B + C)

/-- A configuration for IMO 1961 Problem 5: `ABC` is a nondegenerate triangle
with `AC = b`, `AB = c`, `M` is the midpoint of `BC`, and `∠AMB = ω`. -/
@[expose] public noncomputable def validConfig
    (b c ω : ℝ) (A B C M : Plane) : Prop :=
  noncollinear A B C ∧
    dist A C = b ∧
      dist A B = c ∧
        M = midpoint B C ∧
          angleAt M A B = ω

/-- Complete statement of IMO 1961 Problem 5.

For `b > 0`, `c > 0` and `0 < ω < pi/2`, a configuration exists if and only
if `b * tan (ω/2) <= c` and `c < b`.

The equality case is also recorded: the equality `c = b * tan (ω/2)` holds
if and only if there is a configuration whose angle at `A` is a right angle;
moreover, whenever the equality holds, every configuration has a right angle
at `A`. In that case `M` is the circumcentre and the other angles are
`∠ACB = ω/2` and `∠ABC = pi/2 - ω/2`.

The statement formalizes existence and the equality characterization. The
straightedge-and-compass construction itself is given in the LaTeX solution
and is not a separate formal object here. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ b c ω : ℝ,
    0 < b → 0 < c → 0 < ω → ω < Real.pi / 2 →
      ((∃ A B C M : Plane, validConfig b c ω A B C M) ↔
          b * Real.tan (ω / 2) ≤ c ∧ c < b) ∧
        ((∃ A B C M : Plane,
            validConfig b c ω A B C M ∧ angleAt A B C = Real.pi / 2) ↔
          c = b * Real.tan (ω / 2)) ∧
          (c = b * Real.tan (ω / 2) →
            ∀ A B C M : Plane,
              validConfig b c ω A B C M →
                angleAt A B C = Real.pi / 2)

private lemma inner_plane (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [inner, mul_comm]

private lemma norm_sq_plane (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma lagrange_plane (u v : Plane) :
    (inner ℝ u v) ^ 2 + (cross u v) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_plane, cross, norm_sq_plane, norm_sq_plane]
  ring

private lemma tan_double_half {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < Real.pi / 2) :
    0 < Real.tan (ω / 2) ∧ Real.tan (ω / 2) < 1 ∧
      Real.tan ω = 2 * Real.tan (ω / 2) / (1 - Real.tan (ω / 2) ^ 2) := by
  have h1 : 0 < ω / 2 := by linarith
  have h2 : ω / 2 < Real.pi / 4 := by linarith
  have h3 : ω / 2 < Real.pi / 2 := by linarith
  have ht_pos : 0 < Real.tan (ω / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two h1 h3
  have ht_lt : Real.tan (ω / 2) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], h3⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      h2
  have hc_pos : 0 < Real.cos (ω / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h3⟩
  have hcos_sq : Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 ≠ 0 := by
    have hcos_ω : 0 < Real.cos ω :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω1⟩
    have h_eq : Real.cos ω = Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
      have := Real.cos_two_mul (ω / 2)
      rw [show 2 * (ω / 2) = ω by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq (ω / 2)]
    linarith
  refine ⟨ht_pos, ht_lt, ?_⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hs : Real.sin ω = 2 * Real.sin (ω / 2) * Real.cos (ω / 2) := by
    have := Real.sin_two_mul (ω / 2)
    rwa [show 2 * (ω / 2) = ω by ring] at this
  have hc : Real.cos ω = Real.cos (ω / 2) ^ 2 - Real.sin (ω / 2) ^ 2 := by
    have := Real.cos_two_mul (ω / 2)
    rw [show 2 * (ω / 2) = ω by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (ω / 2)]
  rw [hs, hc]
  have hc0 : Real.cos (ω / 2) ≠ 0 := ne_of_gt hc_pos
  field_simp

private lemma necessary_of_validConfig {b c ω : ℝ} {A B C M : Plane}
    (hb : 0 < b) (hc : 0 < c) (hω0 : 0 < ω) (hω1 : ω < Real.pi / 2)
    (h : validConfig b c ω A B C M) :
    c < b ∧ b * Real.tan (ω / 2) ≤ c ∧
      (angleAt A B C = Real.pi / 2 ↔ c = b * Real.tan (ω / 2)) := by
  rcases h with ⟨hnon, hAC, hAB, hM, hω⟩
  set u : Plane := B - M
  set v : Plane := A - M
  have hCM : C - M = -u := by
    ext i
    simp only [u, hM, midpoint, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.neg_apply, smul_eq_mul]
    ring
  have hBA : B - A = u - v := by
    ext i; simp only [u, v, PiLp.sub_apply]; ring
  have hCA : C - A = -u - v := by
    rw [← hCM]
    ext i
    simp only [v, PiLp.sub_apply]
    ring
  have hcross_eq : cross (B - A) (C - A) = 2 * cross v u := by
    rw [hBA, hCA, cross, cross]
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    ring
  have hcross_vu_ne : cross v u ≠ 0 := by
    intro hz
    apply hnon
    rw [hcross_eq, hz, mul_zero]
  have hu_ne : u ≠ 0 := by
    intro hu
    apply hcross_vu_ne
    rw [hu, cross]
    simp
  have hv_ne : v ≠ 0 := by
    intro hv
    apply hcross_vu_ne
    rw [hv, cross]
    simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have huv_pos : 0 < ‖v‖ * ‖u‖ := mul_pos hv_pos hu_pos
  have hnorm_BA : ‖B - A‖ = c := by
    rw [← dist_eq_norm, dist_comm]; exact hAB
  have hnorm_CA : ‖C - A‖ = b := by
    rw [← dist_eq_norm, dist_comm]; exact hAC
  have hb2_c2 : b ^ 2 - c ^ 2 = 4 * inner ℝ v u := by
    have hb2 : b ^ 2 = ‖C - A‖ ^ 2 := by rw [hnorm_CA]
    have hc2 : c ^ 2 = ‖B - A‖ ^ 2 := by rw [hnorm_BA]
    rw [hb2, hc2, hBA, hCA, norm_sq_plane, norm_sq_plane, inner_plane]
    simp only [PiLp.sub_apply, PiLp.neg_apply]
    ring
  have hcos_ω : Real.cos ω = inner ℝ v u / (‖v‖ * ‖u‖) := by
    rw [← hω, angleAt]
    exact InnerProductGeometry.cos_angle v u
  have hcos_pos : 0 < Real.cos ω :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hω1⟩
  have hinner_pos : 0 < inner ℝ v u := by
    have := mul_pos hcos_pos huv_pos
    rw [hcos_ω, div_mul_cancel₀ _ (ne_of_gt huv_pos)] at this
    exact this
  have hlt : c < b := by
    have hdiff : 0 < b ^ 2 - c ^ 2 := by linarith
    nlinarith
  have hsin_pos : 0 < Real.sin ω :=
    Real.sin_pos_of_pos_of_lt_pi hω0 (by linarith [Real.pi_pos])
  have hsin_ω : Real.sin ω = |cross v u| / (‖v‖ * ‖u‖) := by
    have hsq : Real.sin ω ^ 2 = (|cross v u| / (‖v‖ * ‖u‖)) ^ 2 := by
      rw [Real.sin_sq, hcos_ω]
      have hlag := lagrange_plane v u
      have hne : ‖v‖ * ‖u‖ ≠ 0 := ne_of_gt huv_pos
      rw [div_pow, div_pow, sq_abs]
      field_simp
      linarith
    have h_rhs_nonneg : 0 ≤ |cross v u| / (‖v‖ * ‖u‖) :=
      div_nonneg (abs_nonneg _) (le_of_lt huv_pos)
    exact (sq_eq_sq₀ (le_of_lt hsin_pos) h_rhs_nonneg).mp hsq
  have htan_ω : Real.tan ω = 2 * |cross (B - A) (C - A)| / (b ^ 2 - c ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, hsin_ω, hcos_ω]
    have habs : |cross (B - A) (C - A)| = 2 * |cross v u| := by
      rw [hcross_eq, abs_mul, abs_of_pos (by norm_num)]
    have hne1 : ‖v‖ * ‖u‖ ≠ 0 := ne_of_gt huv_pos
    have hne2 : inner ℝ v u ≠ 0 := ne_of_gt hinner_pos
    have hne3 : b ^ 2 - c ^ 2 ≠ 0 := by linarith
    rw [habs, hb2_c2]
    field_simp
    norm_num
  set p : ℝ := cross (B - A) (C - A)
  set q : ℝ := inner ℝ (B - A) (C - A)
  have hlag_A : q ^ 2 + p ^ 2 = c ^ 2 * b ^ 2 := by
    have := lagrange_plane (B - A) (C - A)
    rw [hnorm_BA, hnorm_CA] at this
    exact this
  have hp_le : |p| ≤ b * c := by
    have h1 : |p| ^ 2 ≤ (b * c) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg q]
    have h2 : 0 ≤ b * c := mul_nonneg (le_of_lt hb) (le_of_lt hc)
    exact (sq_le_sq₀ (abs_nonneg p) h2).mp h1
  have hp_eq_iff : |p| = b * c ↔ q = 0 := by
    constructor
    · intro hp
      have h1 : p ^ 2 = c ^ 2 * b ^ 2 := by
        rw [← sq_abs, hp]; ring
      nlinarith
    · intro hq
      have h1 : |p| ^ 2 = (b * c) ^ 2 := by
        rw [sq_abs]; nlinarith
      have h2 : 0 ≤ b * c := mul_nonneg (le_of_lt hb) (le_of_lt hc)
      exact (sq_eq_sq₀ (abs_nonneg p) h2).mp h1
  have hq_iff_angle : q = 0 ↔ angleAt A B C = Real.pi / 2 := by
    have hcos_A : Real.cos (angleAt A B C) = q / (c * b) := by
      rw [angleAt, InnerProductGeometry.cos_angle, hnorm_BA, hnorm_CA]
    have hcb : 0 < c * b := mul_pos hc hb
    have ha0 : 0 ≤ angleAt A B C := InnerProductGeometry.angle_nonneg _ _
    have ha1 : angleAt A B C ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hpi0 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have hpi1 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    constructor
    · intro hq
      have hcos0 : Real.cos (angleAt A B C) = Real.cos (Real.pi / 2) := by
        rw [hcos_A, hq, zero_div, Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.injOn ⟨ha0, ha1⟩ ⟨hpi0, hpi1⟩ hcos0
    · intro ha
      have hcos0 : q / (c * b) = 0 := by
        rw [← hcos_A, ha, Real.cos_pi_div_two]
      exact (div_eq_zero_iff.mp hcos0).resolve_right (ne_of_gt hcb)
  obtain ⟨ht_pos, ht_lt, htan_double⟩ := tan_double_half hω0 hω1
  set t : ℝ := Real.tan (ω / 2)
  have hb2c2_pos : 0 < b ^ 2 - c ^ 2 := by linarith only [hinner_pos, hb2_c2]
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hbct_pos : 0 < b + c * t := by nlinarith only [hb, hc, ht_pos]
  have hdiff_id :
      2 * b * c / (b ^ 2 - c ^ 2) - 2 * t / (1 - t ^ 2) =
        2 * (c - b * t) * (b + c * t) / ((b ^ 2 - c ^ 2) * (1 - t ^ 2)) := by
    have hne1 : b ^ 2 - c ^ 2 ≠ 0 := ne_of_gt hb2c2_pos
    have hne2 : 1 - t ^ 2 ≠ 0 := ne_of_gt h1t2_pos
    field_simp
    ring
  have htan_le : Real.tan ω ≤ 2 * b * c / (b ^ 2 - c ^ 2) := by
    rw [htan_ω]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hb2c2_pos)
  have h_le : b * t ≤ c := by
    have h0 : 0 ≤ 2 * (c - b * t) * (b + c * t) / ((b ^ 2 - c ^ 2) * (1 - t ^ 2)) := by
      rw [← hdiff_id, ← htan_double]
      linarith
    have hden : 0 < (b ^ 2 - c ^ 2) * (1 - t ^ 2) := mul_pos hb2c2_pos h1t2_pos
    have hnum : 0 ≤ 2 * (c - b * t) * (b + c * t) := by
      have := mul_nonneg h0 (le_of_lt hden)
      rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at this
    nlinarith only [hnum, hbct_pos]
  refine ⟨hlt, h_le, ?_⟩
  rw [← hq_iff_angle, ← hp_eq_iff]
  constructor
  · intro hp
    have h0 : 2 * (c - b * t) * (b + c * t) / ((b ^ 2 - c ^ 2) * (1 - t ^ 2)) = 0 := by
      rw [← hdiff_id, ← htan_double, htan_ω, hp]
      ring
    have hden : (b ^ 2 - c ^ 2) * (1 - t ^ 2) ≠ 0 :=
      ne_of_gt (mul_pos hb2c2_pos h1t2_pos)
    have hnum : 2 * (c - b * t) * (b + c * t) = 0 := by
      rwa [div_eq_zero_iff, or_iff_left hden] at h0
    rcases mul_eq_zero.mp hnum with h2 | hbc
    · have : c - b * t = 0 := by linarith
      linarith
    · exfalso; linarith
  · intro hceq
    have h0 : 2 * b * c / (b ^ 2 - c ^ 2) - Real.tan ω = 0 := by
      rw [htan_double, hdiff_id, hceq]
      ring
    have h1 : 2 * |p| / (b ^ 2 - c ^ 2) = 2 * b * c / (b ^ 2 - c ^ 2) := by
      linarith [htan_ω]
    have h2 : |p| = b * c := by
      have hne : b ^ 2 - c ^ 2 ≠ 0 := ne_of_gt hb2c2_pos
      have := congr_arg (· * (b ^ 2 - c ^ 2) / 2) h1
      field_simp at this
      exact this
    exact h2

private lemma sufficient_of_cond {b c ω : ℝ}
    (hb : 0 < b) (hc : 0 < c) (hω0 : 0 < ω) (hω1 : ω < Real.pi / 2)
    (hle : b * Real.tan (ω / 2) ≤ c) (hlt : c < b) :
    ∃ A B C M : Plane, validConfig b c ω A B C M := by
  obtain ⟨ht_pos, ht_lt, htan_double⟩ := tan_double_half hω0 hω1
  set t : ℝ := Real.tan (ω / 2)
  set h : ℝ := (b ^ 2 - c ^ 2) / (2 * b) * Real.tan ω
  have htan_pos : 0 < Real.tan ω := Real.tan_pos_of_pos_of_lt_pi_div_two hω0 hω1
  have hb2c2_pos : 0 < b ^ 2 - c ^ 2 := by nlinarith
  have hh_pos : 0 < h := by
    apply mul_pos
    · exact div_pos hb2c2_pos (by linarith)
    · exact htan_pos
  have hh_le : h ≤ c := by
    have hdiff : c - h = (c - b * t) * (b + c * t) / (b * (1 - t ^ 2)) := by
      dsimp only [h]
      rw [htan_double]
      have hb0 : b ≠ 0 := ne_of_gt hb
      have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
      field_simp
      ring
    have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hden_pos : 0 < b * (1 - t ^ 2) := mul_pos hb h1t2_pos
    have hnum_nonneg : 0 ≤ (c - b * t) * (b + c * t) :=
      mul_nonneg (by linarith) (by nlinarith)
    have : 0 ≤ c - h := by
      rw [hdiff]
      exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
    linarith
  set x : ℝ := Real.sqrt (c ^ 2 - h ^ 2)
  have hx2 : x ^ 2 + h ^ 2 = c ^ 2 := by
    have hsq : 0 ≤ c ^ 2 - h ^ 2 := by nlinarith
    rw [Real.sq_sqrt hsq]
    ring
  let A : Plane := !₂[0, 0]
  let C : Plane := !₂[b, 0]
  let B : Plane := !₂[x, h]
  let M : Plane := midpoint B C
  refine ⟨A, B, C, M, ?_, ?_, ?_, rfl, ?_⟩
  · -- noncollinear A B C
    rw [noncollinear, cross]
    simp only [A, B, C, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, sub_zero, mul_zero, zero_sub]
    nlinarith
  · -- dist A C = b
    rw [dist_eq_norm, ← Real.sqrt_sq (le_of_lt hb)]
    have hnorm : ‖A - C‖ ^ 2 = b ^ 2 := by
      rw [norm_sq_plane]
      simp only [A, C, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  · -- dist A B = c
    rw [dist_eq_norm, ← Real.sqrt_sq (le_of_lt hc)]
    have hnorm : ‖A - B‖ ^ 2 = c ^ 2 := by
      rw [norm_sq_plane]
      simp only [A, B, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  · -- angleAt M A B = ω
    set θ : ℝ := angleAt M A B
    have hAM0 : (A - M) 0 = -(x + b) / 2 := by
      simp only [A, M, midpoint, B, C, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_zero]
      ring
    have hAM1 : (A - M) 1 = -h / 2 := by
      simp only [A, M, midpoint, B, C, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hBM0 : (B - M) 0 = (x - b) / 2 := by
      simp only [B, M, midpoint, C, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_zero]
      ring
    have hBM1 : (B - M) 1 = h / 2 := by
      simp only [B, M, midpoint, C, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hinner_val : inner ℝ (A - M) (B - M) = (b ^ 2 - c ^ 2) / 4 := by
      rw [inner_plane, hAM0, hAM1, hBM0, hBM1]
      nlinarith
    have hcross_val : cross (A - M) (B - M) = -(b * h) / 2 := by
      rw [cross, hAM0, hAM1, hBM0, hBM1]
      ring
    have hAM_ne : A - M ≠ 0 := by
      intro hz
      have := congr_arg (fun z : Plane => z 1) hz
      simp only [PiLp.zero_apply] at this
      rw [hAM1] at this
      linarith
    have hBM_ne : B - M ≠ 0 := by
      intro hz
      have := congr_arg (fun z : Plane => z 1) hz
      simp only [PiLp.zero_apply] at this
      rw [hBM1] at this
      linarith
    have hnorm_prod_pos : 0 < ‖A - M‖ * ‖B - M‖ :=
      mul_pos (norm_pos_iff.mpr hAM_ne) (norm_pos_iff.mpr hBM_ne)
    have hcos_θ : Real.cos θ = ((b ^ 2 - c ^ 2) / 4) / (‖A - M‖ * ‖B - M‖) := by
      rw [← hinner_val]
      exact InnerProductGeometry.cos_angle (A - M) (B - M)
    have hcos_θ_pos : 0 < Real.cos θ := by
      rw [hcos_θ]
      exact div_pos (by linarith) hnorm_prod_pos
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
    have hθ1 : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    have hθ_lt : θ < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 2) := by
        rcases eq_or_lt_of_le hge with heq | hgt
        · rw [heq]
        · exact le_of_lt (Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hθ0, hθ1⟩ hgt)
      rw [Real.cos_pi_div_two] at hcos_le
      linarith
    have hθ_pos : 0 < θ := by
      by_contra hle0
      have hθ_eq0 : θ = 0 := le_antisymm (by linarith) hθ0
      have hcos_eq1 : Real.cos θ = 1 := by rw [hθ_eq0, Real.cos_zero]
      have hlag := lagrange_plane (A - M) (B - M)
      have h1 : (inner ℝ (A - M) (B - M)) ^ 2 = ‖A - M‖ ^ 2 * ‖B - M‖ ^ 2 := by
        have := InnerProductGeometry.cos_angle (A - M) (B - M)
        change Real.cos θ = inner ℝ (A - M) (B - M) / (‖A - M‖ * ‖B - M‖) at this
        rw [hcos_eq1] at this
        have hne : ‖A - M‖ * ‖B - M‖ ≠ 0 := ne_of_gt hnorm_prod_pos
        have heq := (div_eq_iff hne).mp this.symm
        rw [heq]
        ring
      have hcross0 : cross (A - M) (B - M) = 0 := by nlinarith only [h1, hlag]
      rw [hcross_val] at hcross0
      have hbh0 : b * h = 0 := by linarith only [hcross0]
      exact (mul_pos hb hh_pos).ne' hbh0
    have hsin_θ_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hsin_θ : Real.sin θ = (b * h / 2) / (‖A - M‖ * ‖B - M‖) := by
      have hsq : Real.sin θ ^ 2 = ((b * h / 2) / (‖A - M‖ * ‖B - M‖)) ^ 2 := by
        rw [Real.sin_sq, hcos_θ]
        have hlag := lagrange_plane (A - M) (B - M)
        rw [hinner_val, hcross_val] at hlag
        have hne : ‖A - M‖ * ‖B - M‖ ≠ 0 := ne_of_gt hnorm_prod_pos
        field_simp
        linarith only [hlag]
      have h_rhs_pos : 0 < (b * h / 2) / (‖A - M‖ * ‖B - M‖) :=
        div_pos (by positivity) hnorm_prod_pos
      exact (sq_eq_sq₀ (le_of_lt hsin_θ_pos) (le_of_lt h_rhs_pos)).mp hsq
    have htan_eq : Real.tan θ = Real.tan ω := by
      rw [Real.tan_eq_sin_div_cos, hsin_θ, hcos_θ]
      have hne1 : ‖A - M‖ * ‖B - M‖ ≠ 0 := ne_of_gt hnorm_prod_pos
      have hne2 : b ^ 2 - c ^ 2 ≠ 0 := ne_of_gt hb2c2_pos
      have hb0 : b ≠ 0 := ne_of_gt hb
      dsimp only [h]
      field_simp
      ring
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos], hθ_lt⟩
      ⟨by linarith [Real.pi_pos], hω1⟩
      htan_eq

public theorem imo_1961_p5 : statement := by
  intro b c ω hb hc hω0 hω1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨A, B, C, M, hvalid⟩
      obtain ⟨hlt, hle, _⟩ := necessary_of_validConfig hb hc hω0 hω1 hvalid
      exact ⟨hle, hlt⟩
    · rintro ⟨hle, hlt⟩
      exact sufficient_of_cond hb hc hω0 hω1 hle hlt
  · constructor
    · rintro ⟨A, B, C, M, hvalid, hright⟩
      obtain ⟨_, _, hiff⟩ := necessary_of_validConfig hb hc hω0 hω1 hvalid
      exact hiff.mp hright
    · intro hceq
      obtain ⟨ht_pos, ht_lt, _⟩ := tan_double_half hω0 hω1
      have hlt : c < b := by nlinarith
      obtain ⟨A, B, C, M, hvalid⟩ :=
        sufficient_of_cond hb hc hω0 hω1 (le_of_eq hceq.symm) hlt
      obtain ⟨_, _, hiff⟩ := necessary_of_validConfig hb hc hω0 hω1 hvalid
      exact ⟨A, B, C, M, hvalid, hiff.mpr hceq⟩
  · intro hceq A B C M hvalid
    obtain ⟨_, _, hiff⟩ := necessary_of_validConfig hb hc hω0 hω1 hvalid
    exact hiff.mpr hceq

end Imo1961P5
