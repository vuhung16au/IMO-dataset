/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1997/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1997P1` -> `Imo1997P1`; `public theorem main`
-> `public theorem imo_1997_p1`; this provenance header added.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace Imo1997P1

/-- The closed right triangle with vertices `(0,0)`, `(m,0)`, `(0,n)`, which is
the canonical position of a lattice right triangle whose legs of lengths `m`
and `n` lie along grid edges. Every such triangle is obtained from this one by
a lattice symmetry and a translation; these preserve the board (possibly
swapping the two colors), so the absolute discrepancy is unchanged. -/
public noncomputable def triangleRegion (m n : ℕ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / (m : ℝ) + p.2 / (n : ℝ) ≤ 1}

/-- The closed unit cell `[i,i+1] × [j,j+1]`. -/
public noncomputable def cell (i j : ℤ) : Set (ℝ × ℝ) :=
  {p | (i : ℝ) ≤ p.1 ∧ p.1 < (i : ℝ) + 1 ∧
       (j : ℝ) ≤ p.2 ∧ p.2 < (j : ℝ) + 1}

/-- The sign attached to cell `(i,j)`: `+1` for black cells (chosen here as
those with `i+j` even) and `-1` for white cells. -/
public def cellSign (i j : ℤ) : ℝ :=
  if Even (i + j) then 1 else -1

/-- The signed discrepancy `S₁ - S₂` of the canonical triangle: the sum over
all cells in the bounding box of the cell sign times the area of the part of
the triangle inside that cell. The area is the two-dimensional Lebesgue
measure `volume`. -/
public noncomputable def discrepancy (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
    cellSign (i : ℤ) (j : ℤ) *
      (MeasureTheory.volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal

/-- The problem's function `f(m,n) = |S₁ - S₂|`. -/
public noncomputable def f (m n : ℕ) : ℝ := |discrepancy m n|

/-- Complete statement of IMO 1997 Problem 1.

The board is the standard chessboard coloring of the integer grid. Because
`f(m,n)` is the absolute discrepancy of any lattice right triangle with legs
`m,n` along grid edges, and every such triangle is a lattice isometry of the
canonical one, `f` is defined above using the triangle with vertices
`(0,0),(m,0),(0,n)`. Part (a) is split into its two parity cases: the value is
`0` when both legs are even and `1/2` when both are odd. Part (b) is the bound
`f(m,n) ≤ 1/2 max{m,n}`. Part (c) says there is no real constant `C` such
that `f(m,n) < C` for all positive `m,n`. -/
@[expose] public noncomputable def statement : Prop :=
  (∀ m n : ℕ, 0 < m → 0 < n → Even m → Even n → f m n = 0) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → Odd m → Odd n → f m n = 1 / 2) ∧
  (∀ m n : ℕ, 0 < m → 0 < n → f m n ≤ (1 / 2) * (max m n : ℝ)) ∧
  (¬ ∃ C : ℝ, ∀ m n : ℕ, 0 < m → 0 < n → f m n < C)

open MeasureTheory

private lemma cell_eq_prod (i j : ℤ) :
    cell i j = Set.Ico (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ico (j : ℝ) ((j : ℝ) + 1) := by
  ext p
  simp [cell, Set.mem_Ico, Set.mem_prod, and_assoc]

private lemma measurableSet_cell (i j : ℤ) : MeasurableSet (cell i j) := by
  rw [cell_eq_prod]
  exact measurableSet_Ico.prod measurableSet_Ico

private lemma volume_cell (i j : ℤ) : volume (cell i j) = 1 := by
  rw [cell_eq_prod]
  change (volume.prod volume) (Set.Ico (i : ℝ) ((i : ℝ) + 1) ×ˢ Set.Ico (j : ℝ) ((j : ℝ) + 1)) = 1
  rw [Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  simp

private lemma measurableSet_triangleRegion (m n : ℕ) :
    MeasurableSet (triangleRegion m n) := by
  change MeasurableSet ({p : ℝ × ℝ | 0 ≤ p.1} ∩
    ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 / (m : ℝ) + p.2 / (n : ℝ) ≤ 1}))
  refine MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))) ?_
  refine MeasurableSet.inter
    (measurableSet_le measurable_const (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))) ?_
  exact measurableSet_le
    (((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).div_const (m : ℝ)).add
      ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).div_const (n : ℝ)))
    measurable_const

private lemma volume_line_snd_eq_zero (a b c : ℝ) (hb : b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  let S : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}
  have hS : MeasurableSet S :=
    measurableSet_eq_fun
      (((measurable_const.mul (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))).add
        (measurable_const.mul (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)))))
      measurable_const
  change (volume.prod volume) S = 0
  rw [Measure.prod_apply hS]
  have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := by
    intro x
    have hset : Prod.mk x ⁻¹' S = {(c - a * x) / b} := by
      ext y
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        apply eq_div_of_mul_eq hb
        linarith
      · intro h
        rw [h]
        have : b * ((c - a * x) / b) = c - a * x := mul_div_cancel₀ _ hb
        linarith
    rw [hset, Real.volume_singleton]
  simp [h0]

private lemma volume_line_fst_eq_zero (c : ℝ) :
    volume {p : ℝ × ℝ | p.1 = c} = 0 := by
  have h : {p : ℝ × ℝ | p.1 = c} = {c} ×ˢ Set.univ := by
    ext p
    simp
  rw [h]
  change (volume.prod volume) ({c} ×ˢ Set.univ) = 0
  rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_triangle_scaled (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / u + p.2 / v ≤ 1} =
      ENNReal.ofReal (u * v / 2) := by
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / u + p.2 / v ≤ 1}
  have hS_meas : MeasurableSet S := by
    change MeasurableSet ({p : ℝ × ℝ | 0 ≤ p.1} ∩
      ({p : ℝ × ℝ | 0 ≤ p.2} ∩ {p : ℝ × ℝ | p.1 / u + p.2 / v ≤ 1}))
    refine MeasurableSet.inter
      (measurableSet_le measurable_const (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))) ?_
    refine MeasurableSet.inter
      (measurableSet_le measurable_const (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ))) ?_
    exact measurableSet_le
      (((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).div_const u).add
        ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).div_const v))
      measurable_const
  change (volume.prod volume) S = _
  rw [Measure.prod_apply hS_meas]
  have h_fiber : (fun x : ℝ => volume (Prod.mk x ⁻¹' S)) =ᵐ[volume]
      Set.indicator (Set.Ioc 0 u) (fun x => ENNReal.ofReal (v * (1 - x / u))) := by
    have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl, Real.volume_singleton]
    filter_upwards [h0] with x hx0
    have hx_ne : x ≠ 0 := hx0
    by_cases hx : x ∈ Set.Ioc 0 u
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' S = Set.Icc 0 (v * (1 - x / u)) := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, hy0, hxy⟩
          refine ⟨hy0, ?_⟩
          have : y / v ≤ 1 - x / u := by linarith
          exact (div_le_iff₀ hv).mp this |>.trans_eq (by ring)
        · rintro ⟨hy0, hyu⟩
          refine ⟨le_of_lt hx.1, hy0, ?_⟩
          have : y / v ≤ 1 - x / u := (div_le_iff₀ hv).mpr (by linarith)
          linarith
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and, not_le]
        intro hx0' hy0
        have hxu : u < x := by
          by_contra hle
          push Not at hle
          exact hx ⟨lt_of_le_of_ne hx0' (Ne.symm hx_ne), hle⟩
        have h1 : 1 < x / u := (one_lt_div hu).mpr hxu
        have h2 : 0 ≤ y / v := div_nonneg hy0 (le_of_lt hv)
        linarith
      rw [hset, measure_empty]
  rw [lintegral_congr_ae h_fiber, lintegral_indicator measurableSet_Ioc]
  have hf_cont : Continuous (fun x => v * (1 - x / u)) := by fun_prop
  have hf_int : IntegrableOn (fun x => v * (1 - x / u)) (Set.Ioc 0 u) volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 u)] (fun x => v * (1 - x / u)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have : x / u ≤ 1 := (div_le_one hu).mpr hx.2
    exact mul_nonneg (le_of_lt hv) (sub_nonneg.mpr this)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  rw [← intervalIntegral.integral_of_le (le_of_lt hu)]
  let F : ℝ → ℝ := fun x => v * (x - (2 * u)⁻¹ * x ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc 0 u, HasDerivAt F (v * (1 - x / u)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => x - (2 * u)⁻¹ * x ^ 2)
        (1 - (2 * u)⁻¹ * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).const_mul (2 * u)⁻¹)
    have h2 : HasDerivAt F (v * (1 - (2 * u)⁻¹ * ((2 : ℕ) * x ^ (2 - 1)))) x := h1.const_mul v
    refine h2.congr_deriv ?_
    have hu0 : u ≠ 0 := ne_of_gt hu
    field_simp
    ring
  have hint : IntervalIntegrable (fun x => v * (1 - x / u)) volume 0 u :=
    hf_cont.intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  congr 1
  simp only [F]
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp
  ring

private lemma volume_triangleRegion (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (volume (triangleRegion m n)).toReal = (m : ℝ) * (n : ℝ) / 2 := by
  have h := volume_triangle_scaled (m : ℝ) (n : ℝ) (by positivity) (by positivity)
  change volume (triangleRegion m n) = ENNReal.ofReal ((m : ℝ) * (n : ℝ) / 2) at h
  rw [h, ENNReal.toReal_ofReal (by positivity)]

private lemma measurePreserving_sub_left_real (a : ℝ) :
    MeasurePreserving (fun t : ℝ => a - t) volume volume := by
  have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have h := Real.volume_preimage_mul_left (a := -1) (by norm_num) s
    simpa [neg_one_mul] using h
  have hadd := measurePreserving_add_left volume a
  have hc : ((fun x : ℝ => a + x) ∘ fun t : ℝ => -t) = (fun t : ℝ => a - t) := by
    ext t
    simp [sub_eq_add_neg]
  rw [← hc]
  exact hadd.comp hneg

private lemma measurePreserving_sub_pair (a b : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (a - p.1, b - p.2)) volume volume :=
  (measurePreserving_sub_left_real a).prod (measurePreserving_sub_left_real b)

private lemma measurePreserving_add_pair (a b : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => (a + p.1, b + p.2)) volume volume :=
  (measurePreserving_add_left volume a).prod (measurePreserving_add_left volume b)

private lemma volume_line_snd_eq_zero' (c : ℝ) :
    volume {p : ℝ × ℝ | p.2 = c} = 0 := by
  have h : {p : ℝ × ℝ | p.2 = c} = {p : ℝ × ℝ | 0 * p.1 + 1 * p.2 = c} := by
    ext p; simp
  rw [h]
  exact volume_line_snd_eq_zero 0 1 c one_ne_zero

private lemma volume_eq_of_diff_null {S T : Set (ℝ × ℝ)}
    (hST : volume (S \ T) = 0) (hTS : volume (T \ S) = 0) :
    volume S = volume T := by
  have h1 : volume S ≤ volume T := by
    calc volume S ≤ volume (T ∪ (S \ T)) :=
          measure_mono (fun x hx => by by_cases h : x ∈ T <;> simp [hx, h])
      _ ≤ volume T + volume (S \ T) := measure_union_le T (S \ T)
      _ = volume T := by rw [hST, add_zero]
  have h2 : volume T ≤ volume S := by
    calc volume T ≤ volume (S ∪ (T \ S)) :=
          measure_mono (fun x hx => by by_cases h : x ∈ S <;> simp [hx, h])
      _ ≤ volume S + volume (T \ S) := measure_union_le S (T \ S)
      _ = volume S := by rw [hTS, add_zero]
  exact le_antisymm h1 h2

private lemma cell_half_turn_sum (m n i j : ℕ) (hm : 0 < m) (hn : 0 < n) (hi : i < m) (hj : j < n) :
    (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal +
      (volume (triangleRegion m n ∩ cell ((m - 1 - i : ℕ) : ℤ) ((n - 1 - j : ℕ) : ℤ))).toReal = 1 := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p => ((m : ℝ) - p.1, (n : ℝ) - p.2)
  have hφ : MeasurePreserving φ volume volume := measurePreserving_sub_pair m n
  let i' : ℕ := m - 1 - i
  let j' : ℕ := n - 1 - j
  have hi' : (i' : ℝ) = (m : ℝ) - 1 - (i : ℝ) := by
    have : i ≤ m - 1 := Nat.le_pred_of_lt hi
    simp [i', Nat.cast_sub (Nat.le_sub_one_of_lt hi), Nat.cast_sub hm]
  have hj' : (j' : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
    simp [j', Nat.cast_sub (Nat.le_sub_one_of_lt hj), Nat.cast_sub hn]
  let S₁ : Set (ℝ × ℝ) := triangleRegion m n ∩ cell (i : ℤ) (j : ℤ)
  let S₂ : Set (ℝ × ℝ) := triangleRegion m n ∩ cell (i' : ℤ) (j' : ℤ)
  let U : Set (ℝ × ℝ) := {p ∈ cell (i : ℤ) (j : ℤ) | 1 ≤ p.1 / (m : ℝ) + p.2 / (n : ℝ)}
  have hS₂_meas : MeasurableSet S₂ :=
    (measurableSet_triangleRegion m n).inter (measurableSet_cell (i' : ℤ) (j' : ℤ))
  have h_pre : volume S₂ = volume (φ ⁻¹' S₂) :=
    (hφ.measure_preimage hS₂_meas.nullMeasurableSet).symm
  have h_union_null : volume ({p : ℝ × ℝ | p.1 = (i : ℝ)} ∪
      ({p : ℝ × ℝ | p.1 = (i : ℝ) + 1} ∪
      ({p : ℝ × ℝ | p.2 = (j : ℝ)} ∪ {p : ℝ × ℝ | p.2 = (j : ℝ) + 1}))) = 0 :=
    (measure_union_null (volume_line_fst_eq_zero _)
      (measure_union_null (volume_line_fst_eq_zero _)
        (measure_union_null (volume_line_snd_eq_zero' _) (volume_line_snd_eq_zero' _))))
  have h_pre_eq_U : volume (φ ⁻¹' S₂) = volume U := by
    apply volume_eq_of_diff_null
    · refine measure_mono_null (fun p hp => ?_) h_union_null
      simp only [Set.mem_sdiff, Set.mem_preimage, S₂, triangleRegion, cell, U, φ,
        Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Int.cast_natCast, hi', hj',
        not_and, not_le] at hp ⊢
      rcases hp with ⟨⟨⟨_, _, hline⟩, hx1, hx2, hy1, hy2⟩, hnot⟩
      have hxm : p.1 / (m : ℝ) + p.2 / (n : ℝ) ≥ 1 := by
        have hm0 : (0 : ℝ) < m := by positivity
        have hn0 : (0 : ℝ) < n := by positivity
        have : ((m : ℝ) - p.1) / (m : ℝ) + ((n : ℝ) - p.2) / (n : ℝ) =
            2 - (p.1 / (m : ℝ) + p.2 / (n : ℝ)) := by
          field_simp; ring
        linarith
      by_cases hx_lo : (i : ℝ) ≤ p.1
      · by_cases hx_hi : p.1 < (i : ℝ) + 1
        · by_cases hy_lo : (j : ℝ) ≤ p.2
          · by_cases hy_hi : p.2 < (j : ℝ) + 1
            · exact absurd hxm (not_le.mpr (hnot ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩))
            · push Not at hy_hi; right; right; right; linarith
          · push Not at hy_lo; right; right; left; linarith
        · push Not at hx_hi; right; left; linarith
      · push Not at hx_lo; left; linarith
    · refine measure_mono_null (fun p hp => ?_) h_union_null
      simp only [Set.mem_sdiff, Set.mem_preimage, S₂, triangleRegion, cell, U, φ,
        Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Int.cast_natCast, hi', hj',
        not_and] at hp ⊢
      rcases hp with ⟨⟨⟨hx_lo, hx_hi, hy_lo, hy_hi⟩, hline⟩, hnot⟩
      have hm0 : (0 : ℝ) < m := by positivity
      have hn0 : (0 : ℝ) < n := by positivity
      have hx_le_m : p.1 ≤ (m : ℝ) := by
        have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
        linarith
      have hy_le_n : p.2 ≤ (n : ℝ) := by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        linarith
      have hline' : ((m : ℝ) - p.1) / (m : ℝ) + ((n : ℝ) - p.2) / (n : ℝ) ≤ 1 := by
        have : ((m : ℝ) - p.1) / (m : ℝ) + ((n : ℝ) - p.2) / (n : ℝ) =
            2 - (p.1 / (m : ℝ) + p.2 / (n : ℝ)) := by
          field_simp; ring
        linarith
      by_cases h1 : p.1 = (i : ℝ)
      · left; exact h1
      · by_cases h2 : p.2 = (j : ℝ)
        · right; right; left; exact h2
        · exfalso
          have hx_gt : (i : ℝ) < p.1 := lt_of_le_of_ne hx_lo (Ne.symm h1)
          have hy_gt : (j : ℝ) < p.2 := lt_of_le_of_ne hy_lo (Ne.symm h2)
          exact hnot ⟨sub_nonneg.mpr hx_le_m, sub_nonneg.mpr hy_le_n, hline'⟩
            (by linarith) (by linarith) (by linarith) (by linarith)
  have hS₂_eq_U : volume S₂ = volume U := h_pre.trans h_pre_eq_U
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_triangleRegion m n).inter (measurableSet_cell (i : ℤ) (j : ℤ))
  have hU_meas : MeasurableSet U := by
    change MeasurableSet (cell (i : ℤ) (j : ℤ) ∩ {p : ℝ × ℝ | 1 ≤ p.1 / (m : ℝ) + p.2 / (n : ℝ)})
    exact (measurableSet_cell (i : ℤ) (j : ℤ)).inter
      (measurableSet_le measurable_const
        (((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).div_const (m : ℝ)).add
          ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).div_const (n : ℝ))))
  have h_union : S₁ ∪ U = cell (i : ℤ) (j : ℤ) := by
    ext p
    simp only [S₁, U, triangleRegion, cell, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨_, hp⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hx0 : 0 ≤ p.1 := le_trans (Nat.cast_nonneg i) hp.1
      have hy0 : 0 ≤ p.2 := le_trans (Nat.cast_nonneg j) hp.2.2.1
      rcases le_total (p.1 / (m : ℝ) + p.2 / (n : ℝ)) 1 with hle | hge
      · left; exact ⟨⟨hx0, hy0, hle⟩, hp⟩
      · right; exact ⟨hp, hge⟩
  have h_inter_null : volume (S₁ ∩ U) = 0 := by
    refine measure_mono_null (fun p hp => ?_)
      (volume_line_snd_eq_zero (1 / (m : ℝ)) (1 / (n : ℝ)) 1 (by positivity))
    simp only [S₁, U, triangleRegion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
    have : p.1 / (m : ℝ) + p.2 / (n : ℝ) = 1 := le_antisymm hp.1.1.2.2 hp.2.2
    change (1 / (m : ℝ)) * p.1 + (1 / (n : ℝ)) * p.2 = 1
    linarith [show (1 / (m : ℝ)) * p.1 + (1 / (n : ℝ)) * p.2 = p.1 / (m : ℝ) + p.2 / (n : ℝ) by ring]
  have h_add : volume S₁ + volume U = 1 := by
    have h := measure_union_add_inter (μ := volume) S₁ hU_meas
    rw [h_union, h_inter_null, add_zero, volume_cell] at h
    exact h.symm
  have hS₁_lt : volume S₁ ≠ ⊤ := by
    have : volume S₁ ≤ 1 := by rw [← volume_cell (i : ℤ) (j : ℤ)]; exact measure_mono Set.inter_subset_right
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  have hU_lt : volume U ≠ ⊤ := by
    have : volume U ≤ 1 := by rw [← volume_cell (i : ℤ) (j : ℤ)]; exact measure_mono (fun p hp => hp.1)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  rw [hS₂_eq_U, ← ENNReal.toReal_add hS₁_lt hU_lt, h_add, ENNReal.toReal_one]

private lemma cellSign_nat_eq (i j : ℕ) :
    cellSign (i : ℤ) (j : ℤ) = (-1 : ℝ) ^ i * (-1 : ℝ) ^ j := by
  simp only [cellSign]
  have h : Even ((i : ℤ) + (j : ℤ)) ↔ Even (i + j) := by
    exact_mod_cast Iff.rfl
  rw [if_congr h rfl rfl]
  by_cases hij : Even (i + j)
  · simp [hij, ← pow_add, hij.neg_one_pow]
  · simp [hij, ← pow_add, (Nat.not_even_iff_odd.mp hij).neg_one_pow]

private lemma sum_neg_one_pow_range (m : ℕ) :
    (∑ i ∈ Finset.range m, (-1 : ℝ) ^ i) = if Even m then 0 else 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by
        rw [Nat.even_add_one]; exact not_not.mpr hk
      simp [hk, hk1, hk.neg_one_pow]
    · have hk1 : Even (k + 1) := by
        rw [Nat.even_add_one]; exact hk
      simp [hk, hk1, (Nat.not_even_iff_odd.mp hk).neg_one_pow]

private lemma cellSign_half_turn (m n i j : ℕ) (hi : i < m) (hj : j < n) (heven : Even (m + n)) :
    cellSign ((m - 1 - i : ℕ) : ℤ) ((n - 1 - j : ℕ) : ℤ) = cellSign (i : ℤ) (j : ℤ) := by
  rw [cellSign_nat_eq, cellSign_nat_eq]
  rw [← pow_add, ← pow_add]
  have hsum : (m - 1 - i) + (n - 1 - j) + (i + j) = m + n - 2 := by omega
  have h2 : Even ((m - 1 - i) + (n - 1 - j) + (i + j)) := by
    rw [hsum]
    obtain ⟨k, hk⟩ := heven
    have hmn : 2 ≤ m + n := by omega
    refine ⟨k - 1, by omega⟩
  by_cases h1 : Even (i + j)
  · have h3 : Even ((m - 1 - i) + (n - 1 - j)) := by
      rwa [Nat.even_add, iff_true_intro h1, iff_true] at h2
    rw [h1.neg_one_pow, h3.neg_one_pow]
  · have h3 : ¬ Even ((m - 1 - i) + (n - 1 - j)) := by
      intro h3'
      exact h1 ((Nat.even_add.mp h2).mp h3')
    rw [(Nat.not_even_iff_odd.mp h1).neg_one_pow, (Nat.not_even_iff_odd.mp h3).neg_one_pow]

private lemma two_mul_discrepancy_of_even_add (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (heven : Even (m + n)) :
    2 * discrepancy m n = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) := by
  let A : ℕ → ℕ → ℝ := fun i j => (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal
  have hrefl : discrepancy m n = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      cellSign (i : ℤ) (j : ℤ) * A (m - 1 - i) (n - 1 - j) := by
    unfold discrepancy
    rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range n,
      cellSign (i : ℤ) (j : ℤ) * A i j) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_range_reflect (fun j =>
      cellSign ((m - 1 - i : ℕ) : ℤ) (j : ℤ) * A (m - 1 - i) j) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [cellSign_half_turn m n i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heven]
  calc 2 * discrepancy m n = discrepancy m n + discrepancy m n := by ring
    _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) * A i j) +
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          cellSign (i : ℤ) (j : ℤ) * A (m - 1 - i) (n - 1 - j)) := by
        conv_lhs => rhs; rw [hrefl]
        rfl
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          cellSign (i : ℤ) (j : ℤ) * (A i j + A (m - 1 - i) (n - 1 - j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [cell_half_turn_sum m n i j hm hn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj),
          mul_one]

private lemma part_a_even (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hem : Even m) (hen : Even n) :
    f m n = 0 := by
  have h2 := two_mul_discrepancy_of_even_add m n hm hn (hem.add hen)
  have hsum : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ)) = 0 := by
    simp_rw [cellSign_nat_eq, ← Finset.mul_sum, ← Finset.sum_mul, sum_neg_one_pow_range]
    simp [hem]
  rw [hsum] at h2
  have hd : discrepancy m n = 0 := by linarith
  simp [f, hd]

private lemma part_a_odd (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hom : Odd m) (hon : Odd n) :
    f m n = 1 / 2 := by
  have heven : Even (m + n) := hom.add_odd hon
  have h2 := two_mul_discrepancy_of_even_add m n hm hn heven
  have hsum : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ)) = 1 := by
    simp_rw [cellSign_nat_eq, ← Finset.mul_sum, ← Finset.sum_mul, sum_neg_one_pow_range]
    simp [Nat.not_even_iff_odd.mpr hom, Nat.not_even_iff_odd.mpr hon]
  rw [hsum] at h2
  have hd : discrepancy m n = 1 / 2 := by linarith
  simp [f, hd]

private lemma triangleRegion_subset_box (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∀ p ∈ triangleRegion m n, 0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (n : ℝ) := by
  intro p ⟨hx, hy, hxy⟩
  have hm0 : (0 : ℝ) < m := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hx1 : p.1 / (m : ℝ) ≤ 1 := by
    have : 0 ≤ p.2 / (n : ℝ) := div_nonneg hy (le_of_lt hn0)
    linarith
  have hy1 : p.2 / (n : ℝ) ≤ 1 := by
    have : 0 ≤ p.1 / (m : ℝ) := div_nonneg hx (le_of_lt hm0)
    linarith
  exact ⟨hx, (div_le_one hm0).mp hx1, hy, (div_le_one hn0).mp hy1⟩

private lemma sum_cells_inter_eq (m n : ℕ) (S : Set (ℝ × ℝ))
    (hS_meas : MeasurableSet S)
    (hS_sub : ∀ p ∈ S, 0 ≤ p.1 ∧ p.1 ≤ (m : ℝ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (n : ℝ)) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      (volume (S ∩ cell (i : ℤ) (j : ℤ))).toReal = (volume S).toReal := by
  let B : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 < (m : ℝ) ∧ 0 ≤ p.2 ∧ p.2 < (n : ℝ)}
  have hB_eq : (⋃ p ∈ (Finset.range m ×ˢ Finset.range n), cell (p.1 : ℤ) (p.2 : ℤ)) = B := by
    ext ⟨x, y⟩
    simp only [B, Set.mem_iUnion, Finset.mem_product, Finset.mem_range, exists_prop,
      cell, Set.mem_ofPred_eq, Int.cast_natCast]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, hx1, hx2, hy1, hy2⟩
      have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg i) hx1
      have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg j) hy1
      have hxm : x < (m : ℝ) := lt_of_lt_of_le hx2 (by exact_mod_cast hi)
      have hyn : y < (n : ℝ) := lt_of_lt_of_le hy2 (by exact_mod_cast hj)
      exact ⟨hx0, hxm, hy0, hyn⟩
    · rintro ⟨hx0, hxm, hy0, hyn⟩
      refine ⟨(Nat.floor x, Nat.floor y), ⟨?_, ?_⟩, ?_⟩
      · exact Nat.floor_lt hx0 |>.mpr hxm
      · exact Nat.floor_lt hy0 |>.mpr hyn
      · refine ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x, Nat.floor_le hy0, Nat.lt_floor_add_one y⟩
  have h_disj : Set.PairwiseDisjoint (↑(Finset.range m ×ˢ Finset.range n) : Set (ℕ × ℕ))
      (fun p => S ∩ cell (p.1 : ℤ) (p.2 : ℤ)) := by
    intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ⟨x, y⟩ ⟨⟨_, hx1, hx2, hy1, hy2⟩, ⟨_, hx1', hx2', hy1', hy2'⟩⟩
    simp only [Int.cast_natCast] at hx1 hx2 hy1 hy2 hx1' hx2' hy1' hy2'
    have hi : i₁ = i₂ := by
      by_contra h
      rcases Nat.lt_or_gt_of_ne h with hlt | hlt
      · have : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hlt
        linarith
    have hj : j₁ = j₂ := by
      by_contra h
      rcases Nat.lt_or_gt_of_ne h with hlt | hlt
      · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
        linarith
    exact hne (Prod.ext hi hj)
  have hSB_eq : S ∩ B = ⋃ p ∈ (Finset.range m ×ˢ Finset.range n), S ∩ cell (p.1 : ℤ) (p.2 : ℤ) := by
    rw [← hB_eq, Set.inter_iUnion₂]
  have h_vol_SB : volume (S ∩ B) =
      ∑ p ∈ Finset.range m ×ˢ Finset.range n, volume (S ∩ cell (p.1 : ℤ) (p.2 : ℤ)) := by
    rw [hSB_eq]
    exact measure_biUnion_finset h_disj (fun p _ => hS_meas.inter (measurableSet_cell _ _))
  have h_vol_S : volume S = volume (S ∩ B) := by
    apply volume_eq_of_diff_null
    · refine measure_mono_null (fun p hp => ?_)
        (measure_union_null (volume_line_fst_eq_zero (m : ℝ)) (volume_line_snd_eq_zero' (n : ℝ)))
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, B, Set.mem_ofPred_eq,
        not_and, not_lt] at hp ⊢
      rcases hp with ⟨hpS, hnot⟩
      have hbox := hS_sub p hpS
      by_cases hxm : p.1 < (m : ℝ)
      · right; have := hnot hpS hbox.1 hxm hbox.2.2.1; linarith [hbox.2.2.2]
      · left; push Not at hxm; linarith [hbox.2.1]
    · simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]
  have h_lt_top : ∀ p ∈ Finset.range m ×ˢ Finset.range n,
      volume (S ∩ cell (p.1 : ℤ) (p.2 : ℤ)) ≠ ⊤ := by
    intro p _
    have : volume (S ∩ cell (p.1 : ℤ) (p.2 : ℤ)) ≤ 1 := by
      rw [← volume_cell (p.1 : ℤ) (p.2 : ℤ)]
      exact measure_mono Set.inter_subset_right
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  rw [h_vol_S, h_vol_SB, ENNReal.toReal_sum h_lt_top, Finset.sum_product]

private lemma abs_cellSign (i j : ℤ) : |cellSign i j| = 1 := by
  simp only [cellSign]
  split_ifs <;> norm_num

private lemma abs_discrepancy_le_volume (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    f m n ≤ (m : ℝ) * (n : ℝ) / 2 := by
  unfold f discrepancy
  calc |∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        cellSign (i : ℤ) (j : ℤ) * (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal|
      ≤ ∑ i ∈ Finset.range m, |∑ j ∈ Finset.range n,
        cellSign (i : ℤ) (j : ℤ) * (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        |cellSign (i : ℤ) (j : ℤ) * (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_cellSign, one_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ = (volume (triangleRegion m n)).toReal :=
        sum_cells_inter_eq m n (triangleRegion m n) (measurableSet_triangleRegion m n)
          (triangleRegion_subset_box m n hm hn)
    _ = (m : ℝ) * (n : ℝ) / 2 := volume_triangleRegion m n hm hn

private lemma discrepancy_extend (m n m' n' : ℕ) (hm' : 0 < m') (hn' : 0 < n')
    (hm : m' ≤ m) (hn : n' ≤ n) :
    discrepancy m' n' = ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
      cellSign (i : ℤ) (j : ℤ) * (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal := by
  have hzero : ∀ i j : ℕ, ¬ (i < m' ∧ j < n') →
      volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ)) = 0 := by
    intro i j hnot
    refine measure_mono_null (fun p hp => ?_)
      (measure_union_null (volume_line_fst_eq_zero (m' : ℝ)) (volume_line_snd_eq_zero' (n' : ℝ)))
    have hbox := triangleRegion_subset_box m' n' hm' hn' p hp.1
    simp only [cell, Int.cast_natCast] at hp
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases hi : i < m'
    · have hj : n' ≤ j := by omega
      have hnj : (n' : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      right; linarith [hp.2.2.2.1, hbox.2.2.2]
    · have hmi : (m' : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show m' ≤ i by omega)
      left; linarith [hp.2.1, hbox.2.1]
  unfold discrepancy
  symm
  rw [← Finset.sum_subset (Finset.range_mono hm)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_subset (Finset.range_mono hn)]
    intro j _ hj'
    rw [hzero i j (fun h => hj' (Finset.mem_range.mpr h.2)), ENNReal.toReal_zero, mul_zero]
  · intro i _ hi'
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hzero i j (fun h => hi' (Finset.mem_range.mpr h.1)), ENNReal.toReal_zero, mul_zero]

private lemma abs_discrepancy_sub_le_of_subset (m n m' n' : ℕ)
    (hm : 0 < m) (hn : 0 < n) (hm' : 0 < m') (hn' : 0 < n')
    (hle_m : m' ≤ m) (hle_n : n' ≤ n)
    (hsub : triangleRegion m' n' ⊆ triangleRegion m n) :
    |discrepancy m n - discrepancy m' n'| ≤ (m : ℝ) * (n : ℝ) / 2 - (m' : ℝ) * (n' : ℝ) / 2 := by
  rw [discrepancy_extend m n m' n' hm' hn' hle_m hle_n]
  unfold discrepancy
  rw [← Finset.sum_sub_distrib]
  calc |∑ i ∈ Finset.range m,
        ((∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) *
          (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal) -
         (∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) *
          (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal))|
      ≤ ∑ i ∈ Finset.range m,
        |(∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) *
          (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal) -
         (∑ j ∈ Finset.range n, cellSign (i : ℤ) (j : ℤ) *
          (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
        |cellSign (i : ℤ) (j : ℤ) *
          ((volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal -
           (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        ring_nf
    _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal) -
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n,
          (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hle : (volume (triangleRegion m' n' ∩ cell (i : ℤ) (j : ℤ))).toReal ≤
            (volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ))).toReal := by
          apply ENNReal.toReal_mono
          · have : volume (triangleRegion m n ∩ cell (i : ℤ) (j : ℤ)) ≤ 1 := by
              rw [← volume_cell (i : ℤ) (j : ℤ)]
              exact measure_mono Set.inter_subset_right
            exact ne_top_of_le_ne_top ENNReal.one_ne_top this
          · exact measure_mono (Set.inter_subset_inter_left _ hsub)
        rw [abs_mul, abs_cellSign, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
    _ = (volume (triangleRegion m n)).toReal - (volume (triangleRegion m' n')).toReal := by
        congr 1
        · exact sum_cells_inter_eq m n (triangleRegion m n) (measurableSet_triangleRegion m n)
            (triangleRegion_subset_box m n hm hn)
        · exact sum_cells_inter_eq m n (triangleRegion m' n') (measurableSet_triangleRegion m' n')
            (fun p hp => by
              have h := triangleRegion_subset_box m' n' hm' hn' p hp
              exact ⟨h.1, h.2.1.trans (by exact_mod_cast hle_m),
                h.2.2.1, h.2.2.2.trans (by exact_mod_cast hle_n)⟩)
    _ = (m : ℝ) * (n : ℝ) / 2 - (m' : ℝ) * (n' : ℝ) / 2 := by
        rw [volume_triangleRegion m n hm hn, volume_triangleRegion m' n' hm' hn']

private lemma triangleRegion_mono {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 0 < m₁) (hn₁ : 0 < n₁)
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    triangleRegion m₁ n₁ ⊆ triangleRegion m₂ n₂ := by
  intro p ⟨hx, hy, hxy⟩
  refine ⟨hx, hy, ?_⟩
  have h1 : p.1 / (m₂ : ℝ) ≤ p.1 / (m₁ : ℝ) :=
    div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast hm)
  have h2 : p.2 / (n₂ : ℝ) ≤ p.2 / (n₁ : ℝ) :=
    div_le_div_of_nonneg_left hy (by positivity) (by exact_mod_cast hn)
  linarith

private lemma part_b (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    f m n ≤ (1 / 2) * (max m n : ℝ) := by
  rcases Nat.even_or_odd m with hem | hom
  · rcases Nat.even_or_odd n with hen | hon
    · rw [part_a_even m n hm hn hem hen]
      positivity
    · by_cases hn1 : n = 1
      · subst hn1
        have h := abs_discrepancy_le_volume m 1 hm Nat.one_pos
        have hm_le : (m : ℝ) ≤ max (m : ℝ) (1 : ℝ) := le_max_left _ _
        simp only [Nat.cast_one, mul_one] at h
        linarith
      · have hn2 : 2 ≤ n := by omega
        have hn' : 0 < n - 1 := by omega
        have hen' : Even (n - 1) := by
          obtain ⟨k, hk⟩ := hon
          refine ⟨k, by omega⟩
        have h0 : f m (n - 1) = 0 := part_a_even m (n - 1) hm hn' hem hen'
        have hd0 : discrepancy m (n - 1) = 0 := by simpa [f] using h0
        have hle := abs_discrepancy_sub_le_of_subset m n m (n - 1) hm hn hm hn'
          le_rfl (Nat.sub_le n 1) (triangleRegion_mono hm hn' le_rfl (Nat.sub_le n 1))
        rw [hd0, sub_zero] at hle
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hle
        have hmax : (m : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_left _ _
        change f m n ≤ _ at hle
        have hring : (m : ℝ) * (n : ℝ) / 2 - (m : ℝ) * ((n : ℝ) - 1) / 2 = (m : ℝ) / 2 := by ring
        linarith
  · rcases Nat.even_or_odd n with hen | hon
    · by_cases hm1 : m = 1
      · subst hm1
        have h := abs_discrepancy_le_volume 1 n Nat.one_pos hn
        have hn_le : (n : ℝ) ≤ max (1 : ℝ) (n : ℝ) := le_max_right _ _
        simp only [Nat.cast_one, one_mul] at h
        linarith
      · have hm2 : 2 ≤ m := by omega
        have hm' : 0 < m - 1 := by omega
        have hem' : Even (m - 1) := by
          obtain ⟨k, hk⟩ := hom
          refine ⟨k, by omega⟩
        have h0 : f (m - 1) n = 0 := part_a_even (m - 1) n hm' hn hem' hen
        have hd0 : discrepancy (m - 1) n = 0 := by simpa [f] using h0
        have hle := abs_discrepancy_sub_le_of_subset m n (m - 1) n hm hn hm' hn
          (Nat.sub_le m 1) le_rfl (triangleRegion_mono hm' hn (Nat.sub_le m 1) le_rfl)
        rw [hd0, sub_zero] at hle
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast] at hle
        have hmax : (n : ℝ) ≤ max (m : ℝ) (n : ℝ) := le_max_right _ _
        change f m n ≤ _ at hle
        have hring : (m : ℝ) * (n : ℝ) / 2 - ((m : ℝ) - 1) * (n : ℝ) / 2 = (n : ℝ) / 2 := by ring
        linarith
    · rw [part_a_odd m n hm hn hom hon]
      have hmax : (1 : ℝ) ≤ max (m : ℝ) (n : ℝ) :=
        le_trans (by exact_mod_cast hm) (le_max_left _ _)
      linarith

private lemma part_c_cell_full (k i j : ℕ) (hk : 1 ≤ k) (hij : i + j + 1 < 2 * k) :
    (volume (triangleRegion (2 * k + 1) (2 * k) ∩ cell (i : ℤ) (j : ℤ))).toReal = 1 := by
  have hsub : cell (i : ℤ) (j : ℤ) ⊆ triangleRegion (2 * k + 1) (2 * k) := by
    intro p ⟨hx1, hx2, hy1, hy2⟩
    simp only [Int.cast_natCast] at hx1 hx2 hy1 hy2
    refine ⟨le_trans (Nat.cast_nonneg i) hx1, le_trans (Nat.cast_nonneg j) hy1, ?_⟩
    have ha : (0 : ℝ) < (2 * k : ℕ) := by positivity
    have hb : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
    have hx_lt : p.1 / ((2 * k + 1 : ℕ) : ℝ) < ((i + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_right _ hb
      push_cast; exact hx2
    have hy_lt : p.2 / ((2 * k : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) := by
      apply div_lt_div_of_pos_right _ ha
      push_cast; exact hy2
    have hsum_nat : (i + 1) * (2 * k) + (2 * k + 1) * (j + 1) ≤ (2 * k + 1) * (2 * k) := by
      have : i + j + 2 ≤ 2 * k := hij
      nlinarith
    have hsum_real : ((i + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) +
        ((j + 1 : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ≤ 1 := by
      rw [div_add_div _ _ (ne_of_gt hb) (ne_of_gt ha), div_le_one (mul_pos hb ha)]
      exact_mod_cast hsum_nat
    linarith
  rw [Set.inter_eq_right.mpr hsub, volume_cell, ENNReal.toReal_one]

private lemma part_c_cell_empty (k i j : ℕ) (hk : 1 ≤ k) (hi : i < 2 * k + 1)
    (hij : 2 * k + 1 ≤ i + j) :
    (volume (triangleRegion (2 * k + 1) (2 * k) ∩ cell (i : ℤ) (j : ℤ))).toReal = 0 := by
  have hempty : triangleRegion (2 * k + 1) (2 * k) ∩ cell (i : ℤ) (j : ℤ) = ∅ := by
    ext p
    simp only [triangleRegion, cell, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and, Int.cast_natCast]
    intro ⟨_, _, hle⟩ hx1 _ hy1 _
    have ha : (0 : ℝ) < (2 * k : ℕ) := by positivity
    have hb : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
    have hx_ge : (i : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ≤ p.1 / ((2 * k + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hx1 (le_of_lt hb)
    have hy_ge : (j : ℝ) / ((2 * k : ℕ) : ℝ) ≤ p.2 / ((2 * k : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hy1 (le_of_lt ha)
    have hsum_nat : (2 * k + 1) * (2 * k) < i * (2 * k) + (2 * k + 1) * j := by
      have : 2 * k + 1 ≤ i + j := hij
      nlinarith
    have hsum_real : 1 < (i : ℝ) / ((2 * k + 1 : ℕ) : ℝ) + (j : ℝ) / ((2 * k : ℕ) : ℝ) := by
      rw [div_add_div _ _ (ne_of_gt hb) (ne_of_gt ha), one_lt_div (mul_pos hb ha)]
      exact_mod_cast hsum_nat
    linarith
  rw [hempty, measure_empty, ENNReal.toReal_zero]

private lemma part_c_cell_top (k i : ℕ) (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k) :
    (volume (triangleRegion (2 * k + 1) (2 * k) ∩ cell (i : ℤ) ((2 * k - i : ℕ) : ℤ))).toReal =
      (i : ℝ) ^ 2 / (2 * ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
  let a : ℕ := 2 * k
  let b : ℕ := 2 * k + 1
  have ha : (0 : ℝ) < a := by positivity
  have hb : (0 : ℝ) < b := by positivity
  have hi0 : (0 : ℝ) < i := by positivity
  let u : ℝ := (i : ℝ) / (a : ℝ)
  let v : ℝ := (i : ℝ) / (b : ℝ)
  have hu : 0 < u := div_pos hi0 ha
  have hv : 0 < v := div_pos hi0 hb
  let τ : ℝ × ℝ → ℝ × ℝ := fun p => ((i : ℝ) + p.1, ((a - i : ℕ) : ℝ) + p.2)
  have hτ : MeasurePreserving τ volume volume :=
    measurePreserving_add_pair (i : ℝ) ((a - i : ℕ) : ℝ)
  let S : Set (ℝ × ℝ) := triangleRegion b a ∩ cell (i : ℤ) ((a - i : ℕ) : ℤ)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / u + p.2 / v ≤ 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_triangleRegion b a).inter (measurableSet_cell _ _)
  have hpre : volume S = volume (τ ⁻¹' S) := (hτ.measure_preimage hS_meas.nullMeasurableSet).symm
  have hai : ((a - i : ℕ) : ℝ) = (a : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub hi2]
  have heq : volume (τ ⁻¹' S) = volume T := by
    apply volume_eq_of_diff_null
    · refine measure_mono_null (fun p hp => ?_) (volume_line_fst_eq_zero 1)
      simp only [Set.mem_sdiff, Set.mem_preimage, S, T, τ, triangleRegion, cell,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_natCast, hai, not_and, not_le] at hp ⊢
      rcases hp with ⟨⟨⟨_, _, hline⟩, hx1, hx2, hy1, hy2⟩, hnot⟩
      exfalso
      have hp1 : 0 ≤ p.1 := by linarith
      have hp2 : 0 ≤ p.2 := by linarith
      have hline' : p.1 / u + p.2 / v ≤ 1 := by
        have h1 : ((i : ℝ) + p.1) / (b : ℝ) + ((a : ℝ) - (i : ℝ) + p.2) / (a : ℝ) =
            1 - (i : ℝ) / ((a : ℝ) * (b : ℝ)) + (p.1 / (b : ℝ) + p.2 / (a : ℝ)) := by
          have ha0 := ne_of_gt ha
          have hb0 := ne_of_gt hb
          have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [a, b]
          rw [hba]
          field_simp
          ring
        have h2 : p.1 / (b : ℝ) + p.2 / (a : ℝ) ≤ (i : ℝ) / ((a : ℝ) * (b : ℝ)) := by linarith
        have h3 : p.1 / u + p.2 / v =
            (p.1 / (b : ℝ) + p.2 / (a : ℝ)) * (((a : ℝ) * (b : ℝ)) / (i : ℝ)) := by
          simp only [u, v]
          have ha0 := ne_of_gt ha
          have hb0 := ne_of_gt hb
          have hi0' := ne_of_gt hi0
          field_simp
        rw [h3]
        calc (p.1 / (b : ℝ) + p.2 / (a : ℝ)) * (((a : ℝ) * (b : ℝ)) / (i : ℝ))
            ≤ ((i : ℝ) / ((a : ℝ) * (b : ℝ))) * (((a : ℝ) * (b : ℝ)) / (i : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := by
              have ha0 := ne_of_gt ha
              have hb0 := ne_of_gt hb
              have hi0' := ne_of_gt hi0
              field_simp
      linarith [hnot hp1 hp2]
    · refine measure_mono_null (fun p hp => ?_) (volume_line_fst_eq_zero 1)
      simp only [Set.mem_sdiff, Set.mem_preimage, S, T, τ, triangleRegion, cell,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_natCast, hai, not_and] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2, hline⟩, hnot⟩
      have hu1 : u ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast hi2)
      have hv1 : v < 1 := (div_lt_one hb).mpr (by exact_mod_cast (by omega : i < b))
      have hp1_le : p.1 ≤ u := by
        have : 0 ≤ p.2 / v := div_nonneg hp2 (le_of_lt hv)
        have : p.1 / u ≤ 1 := by linarith
        exact (div_le_one hu).mp this
      have hp2_le : p.2 ≤ v := by
        have : 0 ≤ p.1 / u := div_nonneg hp1 (le_of_lt hu)
        have : p.2 / v ≤ 1 := by linarith
        exact (div_le_one hv).mp this
      have hline' : ((i : ℝ) + p.1) / (b : ℝ) + ((a : ℝ) - (i : ℝ) + p.2) / (a : ℝ) ≤ 1 := by
        have h1 : ((i : ℝ) + p.1) / (b : ℝ) + ((a : ℝ) - (i : ℝ) + p.2) / (a : ℝ) =
            1 - (i : ℝ) / ((a : ℝ) * (b : ℝ)) + (p.1 / (b : ℝ) + p.2 / (a : ℝ)) := by
          have ha0 := ne_of_gt ha
          have hb0 := ne_of_gt hb
          have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [a, b]
          rw [hba]
          field_simp
          ring
        have h3 : p.1 / (b : ℝ) + p.2 / (a : ℝ) =
            (p.1 / u + p.2 / v) * ((i : ℝ) / ((a : ℝ) * (b : ℝ))) := by
          simp only [u, v]
          have ha0 := ne_of_gt ha
          have hb0 := ne_of_gt hb
          have hi0' := ne_of_gt hi0
          field_simp
        have h4 : p.1 / (b : ℝ) + p.2 / (a : ℝ) ≤ (i : ℝ) / ((a : ℝ) * (b : ℝ)) := by
          rw [h3]
          calc (p.1 / u + p.2 / v) * ((i : ℝ) / ((a : ℝ) * (b : ℝ)))
              ≤ 1 * ((i : ℝ) / ((a : ℝ) * (b : ℝ))) :=
                mul_le_mul_of_nonneg_right hline (by positivity)
            _ = (i : ℝ) / ((a : ℝ) * (b : ℝ)) := one_mul _
        linarith
      by_cases h1 : p.1 = 1
      · exact h1
      · exfalso
        have hp1_lt : p.1 < 1 := lt_of_le_of_ne (hp1_le.trans hu1) h1
        have hp2_lt : p.2 < 1 := lt_of_le_of_lt hp2_le hv1
        have hx0 : 0 ≤ (i : ℝ) + p.1 := by positivity
        have hy0 : 0 ≤ (a : ℝ) - (i : ℝ) + p.2 := by
          have : (i : ℝ) ≤ a := by exact_mod_cast hi2
          linarith
        exact hnot ⟨hx0, hy0, hline'⟩ (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hpre, heq, volume_triangle_scaled u v hu hv, ENNReal.toReal_ofReal (by positivity)]
  simp only [u, v]
  ring

private lemma part_c_cell_bot (k i : ℕ) (hk : 1 ≤ k) (hi : i < 2 * k) :
    (volume (triangleRegion (2 * k + 1) (2 * k) ∩ cell (i : ℤ) ((2 * k - i - 1 : ℕ) : ℤ))).toReal =
      1 - ((2 * k - i : ℕ) : ℝ) ^ 2 / (2 * ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
  let a : ℕ := 2 * k
  let b : ℕ := 2 * k + 1
  have ha : (0 : ℝ) < a := by positivity
  have hb : (0 : ℝ) < b := by positivity
  have hmi : 0 < a - i := by omega
  have hmi_r : (0 : ℝ) < ((a - i : ℕ) : ℝ) := by positivity
  let u : ℝ := ((a - i : ℕ) : ℝ) / (a : ℝ)
  let v : ℝ := ((a - i : ℕ) : ℝ) / (b : ℝ)
  have hu : 0 < u := div_pos hmi_r ha
  have hv : 0 < v := div_pos hmi_r hb
  let j : ℕ := a - i - 1
  let C : Set (ℝ × ℝ) := cell (i : ℤ) (j : ℤ)
  let S₁ : Set (ℝ × ℝ) := triangleRegion b a ∩ C
  let S₂ : Set (ℝ × ℝ) := {p ∈ C | 1 ≤ p.1 / (b : ℝ) + p.2 / (a : ℝ)}
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_triangleRegion b a).inter (measurableSet_cell _ _)
  have hS₂_meas : MeasurableSet S₂ := by
    change MeasurableSet (C ∩ {p : ℝ × ℝ | 1 ≤ p.1 / (b : ℝ) + p.2 / (a : ℝ)})
    exact (measurableSet_cell _ _).inter
      (measurableSet_le measurable_const
        (((measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).div_const (b : ℝ)).add
          ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).div_const (a : ℝ))))
  have h_union : S₁ ∪ S₂ = C := by
    ext p
    simp only [S₁, S₂, triangleRegion, C, cell, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Int.cast_natCast]
    constructor
    · rintro (⟨_, hp⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hx0 : 0 ≤ p.1 := le_trans (Nat.cast_nonneg i) hp.1
      have hy0 : 0 ≤ p.2 := le_trans (Nat.cast_nonneg j) hp.2.2.1
      rcases le_total (p.1 / (b : ℝ) + p.2 / (a : ℝ)) 1 with hle | hge
      · left; exact ⟨⟨hx0, hy0, hle⟩, hp⟩
      · right; exact ⟨hp, hge⟩
  have h_inter_null : volume (S₁ ∩ S₂) = 0 := by
    refine measure_mono_null (fun p hp => ?_)
      (volume_line_snd_eq_zero (1 / (b : ℝ)) (1 / (a : ℝ)) 1 (by positivity))
    simp only [S₁, S₂, triangleRegion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hp
    have : p.1 / (b : ℝ) + p.2 / (a : ℝ) = 1 := le_antisymm hp.1.1.2.2 hp.2.2
    change (1 / (b : ℝ)) * p.1 + (1 / (a : ℝ)) * p.2 = 1
    linarith [show (1 / (b : ℝ)) * p.1 + (1 / (a : ℝ)) * p.2 = p.1 / (b : ℝ) + p.2 / (a : ℝ) by ring]
  have h_add : volume S₁ + volume S₂ = 1 := by
    have h := measure_union_add_inter (μ := volume) S₁ hS₂_meas
    rw [h_union, h_inter_null, add_zero, volume_cell] at h
    exact h.symm
  have hS₁_lt : volume S₁ ≠ ⊤ := by
    have : volume S₁ ≤ 1 := by rw [← volume_cell (i : ℤ) (j : ℤ)]; exact measure_mono Set.inter_subset_right
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  have hS₂_lt : volume S₂ ≠ ⊤ := by
    have : volume S₂ ≤ 1 := by rw [← volume_cell (i : ℤ) (j : ℤ)]; exact measure_mono (fun _ hp => hp.1)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top this
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => ((i : ℝ) + 1 - p.1, ((a - i : ℕ) : ℝ) - p.2)
  have hψ : MeasurePreserving ψ volume volume :=
    measurePreserving_sub_pair ((i : ℝ) + 1) ((a - i : ℕ) : ℝ)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / u + p.2 / v ≤ 1}
  have hpre : volume S₂ = volume (ψ ⁻¹' S₂) := (hψ.measure_preimage hS₂_meas.nullMeasurableSet).symm
  have hj1 : ((j : ℕ) : ℝ) + 1 = ((a - i : ℕ) : ℝ) := by
    simp only [j]
    have : a - i - 1 + 1 = a - i := by omega
    exact_mod_cast this
  have hj0 : ((j : ℕ) : ℝ) = ((a - i : ℕ) : ℝ) - 1 := by linarith
  have hmi_cast : ((a - i : ℕ) : ℝ) = (a : ℝ) - (i : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hi)]
  have h_union_null : volume ({p : ℝ × ℝ | p.1 = 0} ∪
      ({p : ℝ × ℝ | p.1 = 1} ∪
      ({p : ℝ × ℝ | p.2 = 0} ∪ {p : ℝ × ℝ | p.2 = 1}))) = 0 :=
    measure_union_null (volume_line_fst_eq_zero _)
      (measure_union_null (volume_line_fst_eq_zero _)
        (measure_union_null (volume_line_snd_eq_zero' _) (volume_line_snd_eq_zero' _)))
  have heq : volume (ψ ⁻¹' S₂) = volume T := by
    apply volume_eq_of_diff_null
    · refine measure_mono_null (fun p hp => ?_) h_union_null
      simp only [Set.mem_sdiff, Set.mem_preimage, S₂, T, ψ, C, cell,
        Set.mem_union, Set.mem_ofPred_eq, Int.cast_natCast, hj0, not_and, not_le] at hp ⊢
      rcases hp with ⟨⟨⟨hx1, hx2, hy1, hy2⟩, hline⟩, hnot⟩
      have h1 : ((i : ℝ) + 1 - p.1) / (b : ℝ) + (((a - i : ℕ) : ℝ) - p.2) / (a : ℝ) =
          1 + ((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) - (p.1 / (b : ℝ) + p.2 / (a : ℝ)) := by
        rw [hmi_cast]
        have ha0 := ne_of_gt ha
        have hb0 := ne_of_gt hb
        have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [a, b]
        rw [hba]
        field_simp
        ring
      have h2 : p.1 / (b : ℝ) + p.2 / (a : ℝ) ≤ ((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) := by linarith
      have h3 : p.1 / u + p.2 / v =
          (p.1 / (b : ℝ) + p.2 / (a : ℝ)) * (((a : ℝ) * (b : ℝ)) / ((a - i : ℕ) : ℝ)) := by
        simp only [u, v]
        have ha0 := ne_of_gt ha
        have hb0 := ne_of_gt hb
        have hmi0 := ne_of_gt hmi_r
        field_simp
      have hline' : p.1 / u + p.2 / v ≤ 1 := by
        rw [h3]
        calc (p.1 / (b : ℝ) + p.2 / (a : ℝ)) * (((a : ℝ) * (b : ℝ)) / ((a - i : ℕ) : ℝ))
            ≤ (((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ))) *
                (((a : ℝ) * (b : ℝ)) / ((a - i : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := by
              have ha0 := ne_of_gt ha
              have hb0 := ne_of_gt hb
              have hmi0 := ne_of_gt hmi_r
              field_simp
      by_cases hp1 : 0 ≤ p.1
      · by_cases hp2 : 0 ≤ p.2
        · exact absurd hline' (not_le.mpr (hnot hp1 hp2))
        · push Not at hp2; right; right; left; linarith
      · push Not at hp1; left; linarith
    · refine measure_mono_null (fun p hp => ?_) h_union_null
      simp only [Set.mem_sdiff, Set.mem_preimage, S₂, T, ψ, C, cell,
        Set.mem_union, Set.mem_ofPred_eq, Int.cast_natCast, hj0, not_and] at hp ⊢
      rcases hp with ⟨⟨hp1, hp2, hline⟩, hnot⟩
      have hu1 : u ≤ 1 := (div_le_one ha).mpr (by exact_mod_cast Nat.sub_le a i)
      have hv1 : v < 1 := (div_lt_one hb).mpr (by exact_mod_cast (by omega : a - i < b))
      have hp1_le : p.1 ≤ u := by
        have : 0 ≤ p.2 / v := div_nonneg hp2 (le_of_lt hv)
        have : p.1 / u ≤ 1 := by linarith
        exact (div_le_one hu).mp this
      have hp2_le : p.2 ≤ v := by
        have : 0 ≤ p.1 / u := div_nonneg hp1 (le_of_lt hu)
        have : p.2 / v ≤ 1 := by linarith
        exact (div_le_one hv).mp this
      have h1 : ((i : ℝ) + 1 - p.1) / (b : ℝ) + (((a - i : ℕ) : ℝ) - p.2) / (a : ℝ) =
          1 + ((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) - (p.1 / (b : ℝ) + p.2 / (a : ℝ)) := by
        rw [hmi_cast]
        have ha0 := ne_of_gt ha
        have hb0 := ne_of_gt hb
        have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [a, b]
        rw [hba]
        field_simp
        ring
      have h3 : p.1 / (b : ℝ) + p.2 / (a : ℝ) =
          (p.1 / u + p.2 / v) * (((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ))) := by
        simp only [u, v]
        have ha0 := ne_of_gt ha
        have hb0 := ne_of_gt hb
        have hmi0 := ne_of_gt hmi_r
        field_simp
      have h2 : p.1 / (b : ℝ) + p.2 / (a : ℝ) ≤ ((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        rw [h3]
        calc (p.1 / u + p.2 / v) * (((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)))
            ≤ 1 * (((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ))) :=
              mul_le_mul_of_nonneg_right hline (by positivity)
          _ = ((a - i : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) := one_mul _
      have hline' : 1 ≤ ((i : ℝ) + 1 - p.1) / (b : ℝ) + (((a - i : ℕ) : ℝ) - p.2) / (a : ℝ) := by
        linarith
      by_cases h0x : p.1 = 0
      · left; exact h0x
      · by_cases h0y : p.2 = 0
        · right; right; left; exact h0y
        · by_cases h1x : p.1 = 1
          · right; left; exact h1x
          · exfalso
            have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm h0x)
            have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm h0y)
            have hp1_lt : p.1 < 1 := lt_of_le_of_ne (hp1_le.trans hu1) h1x
            have hp2_lt : p.2 < 1 := lt_of_le_of_lt hp2_le hv1
            exact hnot ⟨by linarith, by linarith, by linarith, by linarith⟩ hline'
  have hS₂_val : (volume S₂).toReal =
      ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
    rw [hpre, heq, volume_triangle_scaled u v hu hv, ENNReal.toReal_ofReal (by positivity)]
    simp only [u, v]
    ring
  have hsum_real : (volume S₁).toReal + (volume S₂).toReal = 1 := by
    rw [← ENNReal.toReal_add hS₁_lt hS₂_lt, h_add, ENNReal.toReal_one]
  linarith

private lemma sum_sq_range_succ (n : ℕ) :
    6 * (∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_complete_col (k i : ℕ) (hi : i < 2 * k) :
    (∑ j ∈ Finset.range (2 * k - 1 - i), cellSign (i : ℤ) (j : ℤ)) =
      if Even i then 1 else 0 := by
  simp_rw [cellSign_nat_eq, ← Finset.mul_sum, sum_neg_one_pow_range]
  by_cases hei : Even i
  · have hodd : ¬ Even (2 * k - 1 - i) := by
      obtain ⟨r, rfl⟩ := hei
      intro ⟨s, hs⟩
      omega
    simp [hei, hodd, hei.neg_one_pow]
  · have hev : Even (2 * k - 1 - i) := by
      have ho := Nat.not_even_iff_odd.mp hei
      obtain ⟨r, hr⟩ := ho
      refine ⟨k - 1 - r, by omega⟩
    simp [hei, hev]

private lemma sum_even_indicator (k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), (if Even i then (1 : ℝ) else 0)) = (k : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : Even (2 * m) := ⟨m, by ring⟩
    have hodd : ¬ Even (2 * m + 1) := by
      rw [Nat.even_add_one]; exact not_not.mpr hev
    simp [hev, hodd]

private lemma discrepancy_2k1_2k (k : ℕ) (hk : 1 ≤ k) :
    discrepancy (2 * k + 1) (2 * k) = -((2 * (k : ℝ) - 1) / 6) := by
  let a : ℕ := 2 * k
  let b : ℕ := 2 * k + 1
  let A : ℕ → ℕ → ℝ := fun i j => (volume (triangleRegion b a ∩ cell (i : ℤ) (j : ℤ))).toReal
  have ha_pos : 0 < a := by omega
  have hcol_0 : (∑ j ∈ Finset.range a, cellSign (0 : ℤ) (j : ℤ) * A 0 j) =
      (∑ j ∈ Finset.range (a - 1), cellSign (0 : ℤ) (j : ℤ)) -
        (1 - (a : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) := by
    have ha1 : a = (a - 1) + 1 := by omega
    conv_lhs => rw [ha1, Finset.sum_range_succ]
    have hfull : (∑ j ∈ Finset.range (a - 1), cellSign (0 : ℤ) (j : ℤ) * A 0 j) =
        ∑ j ∈ Finset.range (a - 1), cellSign (0 : ℤ) (j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : 0 + j + 1 < 2 * k := by
        have := Finset.mem_range.mp hj
        omega
      rw [show A 0 j = 1 from part_c_cell_full k 0 j hk hj', mul_one]
    have hbot : A 0 (a - 1) = 1 - ((2 * k - 0 : ℕ) : ℝ) ^ 2 /
        (2 * ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) :=
      part_c_cell_bot k 0 hk ha_pos
    have hsign : cellSign (0 : ℤ) ((a - 1 : ℕ) : ℤ) = -1 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cellSign_nat_eq]
      have hodd : ¬ Even (a - 1) := by
        intro ⟨r, hr⟩; omega
      simp [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]
    rw [hfull, hbot, hsign]
    simp only [Nat.sub_zero, a, b]
    ring
  have hcol_last : (∑ j ∈ Finset.range a, cellSign (a : ℤ) (j : ℤ) * A a j) =
      (a : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
    have hsum : (∑ j ∈ Finset.range a, cellSign (a : ℤ) (j : ℤ) * A a j) =
        cellSign (a : ℤ) (0 : ℤ) * A a 0 := by
      refine Finset.sum_eq_single 0 (fun j hj hj0 => ?_) (fun h0 => ?_)
      · have : 2 * k + 1 ≤ a + j := by omega
        rw [show A a j = 0 from part_c_cell_empty k a j hk (by omega) this, mul_zero]
      · exfalso; exact h0 (Finset.mem_range.mpr ha_pos)
    have htop : A a 0 = (a : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
      simpa [A, a, b] using part_c_cell_top k a hk (by omega) (by omega)
    have hsign : cellSign (a : ℤ) (0 : ℤ) = 1 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cellSign_nat_eq]
      have hev : Even a := ⟨k, by simp [a]; ring⟩
      simp [hev.neg_one_pow]
    rw [hsum, htop, hsign, one_mul]
  have hcol_mid : ∀ i ∈ Finset.Ico 1 a,
      (∑ j ∈ Finset.range a, cellSign (i : ℤ) (j : ℤ) * A i j) =
        (∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ)) -
          (1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) +
          (i : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hsplit1 : Finset.range a = Finset.range (a - i + 1) ∪
        (Finset.range a \ Finset.range (a - i + 1)) := by
      rw [Finset.union_sdiff_of_subset (Finset.range_mono (by omega))]
    have hsplit1_disj : Disjoint (Finset.range (a - i + 1))
        (Finset.range a \ Finset.range (a - i + 1)) := disjoint_sdiff_self_right
    have h_tail_zero : (∑ j ∈ Finset.range a \ Finset.range (a - i + 1),
        cellSign (i : ℤ) (j : ℤ) * A i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
      have : 2 * k + 1 ≤ i + j := by omega
      rw [show A i j = 0 from part_c_cell_empty k i j hk (by omega) this, mul_zero]
    rw [hsplit1, Finset.sum_union hsplit1_disj, h_tail_zero, add_zero]
    have h_ai1 : a - i + 1 = (a - 1 - i) + 1 + 1 := by omega
    rw [h_ai1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hfull : (∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ) * A i j) =
        ∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : i + j + 1 < 2 * k := by
        have := Finset.mem_range.mp hj
        omega
      rw [show A i j = 1 from part_c_cell_full k i j hk hj', mul_one]
    have hbot : A i (a - 1 - i) = 1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
      simpa [a, b, show 2 * k - i - 1 = a - 1 - i by omega] using
        part_c_cell_bot k i hk (by omega)
    have htop : A i (a - 1 - i + 1) = (i : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
      simpa [a, b, show a - 1 - i + 1 = 2 * k - i by omega] using
        part_c_cell_top k i hk hi.1 (le_of_lt hi.2)
    have hsign_bot : cellSign (i : ℤ) ((a - 1 - i : ℕ) : ℤ) = -1 := by
      rw [cellSign_nat_eq, ← pow_add]
      have hodd : Odd (i + (a - 1 - i)) := by
        rw [show i + (a - 1 - i) = 2 * k - 1 by omega]
        exact ⟨k - 1, by omega⟩
      exact hodd.neg_one_pow
    have hsign_top : cellSign (i : ℤ) ((a - 1 - i + 1 : ℕ) : ℤ) = 1 := by
      rw [cellSign_nat_eq, ← pow_add]
      have hev : Even (i + (a - 1 - i + 1)) := by
        rw [show i + (a - 1 - i + 1) = 2 * k by omega]
        exact ⟨k, by ring⟩
      exact hev.neg_one_pow
    rw [hfull, hbot, htop, hsign_bot, hsign_top]
    ring
  have hdisc : discrepancy b a =
      (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ)) -
      (∑ i ∈ Finset.range a, (1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)))) +
      (∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) := by
    unfold discrepancy
    change (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range a, cellSign (i : ℤ) (j : ℤ) * A i j) = _
    rw [Finset.sum_range_succ, hcol_last]
    have ha_split : Finset.range a = {0} ∪ Finset.Ico 1 a := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have ha_disj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 a) := by simp
    have hsum1 : (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range a, cellSign (i : ℤ) (j : ℤ) * A i j) =
        (∑ j ∈ Finset.range a, cellSign (0 : ℤ) (j : ℤ) * A 0 j) +
          ∑ i ∈ Finset.Ico 1 a, ∑ j ∈ Finset.range a, cellSign (i : ℤ) (j : ℤ) * A i j := by
      conv_lhs => arg 1; rw [ha_split]
      rw [Finset.sum_union ha_disj, Finset.sum_singleton]
      rfl
    rw [hsum1, hcol_0, Finset.sum_congr rfl hcol_mid]
    have h_comp : (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ)) =
        (∑ j ∈ Finset.range (a - 1), cellSign (0 : ℤ) (j : ℤ)) +
          ∑ i ∈ Finset.Ico 1 a, ∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ) := by
      conv_lhs => rw [ha_split, Finset.sum_union ha_disj, Finset.sum_singleton]
      simp
    have h_bot_sum : (∑ i ∈ Finset.range a, (1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)))) =
        (1 - (a : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) +
          ∑ i ∈ Finset.Ico 1 a, (1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) := by
      conv_lhs => rw [ha_split, Finset.sum_union ha_disj, Finset.sum_singleton]
      simp
    have h_top_sum : (∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) =
        (∑ i ∈ Finset.Ico 1 a, (i : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) +
          (a : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)) := by
      have h_inner : (∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2) =
          (∑ i ∈ Finset.Ico 1 a, (i : ℝ) ^ 2) + (a : ℝ) ^ 2 := by
        have ha1 : a = (a - 1) + 1 := by omega
        conv_lhs => rw [ha1, Finset.sum_range_succ]
        have hsub : (∑ i ∈ Finset.range (a - 1), ((i + 1 : ℕ) : ℝ) ^ 2) =
            ∑ i ∈ Finset.Ico 1 a, (i : ℝ) ^ 2 := by
          have ha1' : a = (a - 1) + 1 := by omega
          have hL : (∑ i ∈ Finset.range a, (i : ℝ) ^ 2) =
              ∑ i ∈ Finset.range (a - 1), ((i + 1 : ℕ) : ℝ) ^ 2 := by
            conv_lhs => rw [ha1', Finset.sum_range_succ']
            simp
          have hR : (∑ i ∈ Finset.range a, (i : ℝ) ^ 2) =
              ∑ i ∈ Finset.Ico 1 a, (i : ℝ) ^ 2 := by
            conv_lhs => rw [ha_split, Finset.sum_union ha_disj, Finset.sum_singleton]
            simp
          linarith
        rw [hsub, show (a - 1 + 1 : ℕ) = a by omega]
      rw [← Finset.sum_div, ← Finset.sum_div, h_inner, add_div]
    rw [h_comp, h_bot_sum, h_top_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdisc]
  have h1 : (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ)) =
      (k : ℝ) := by
    have hcongr : ∀ i ∈ Finset.range a,
        (∑ j ∈ Finset.range (a - 1 - i), cellSign (i : ℤ) (j : ℤ)) = if Even i then 1 else 0 :=
      fun i hi => sum_complete_col k i (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl hcongr]
    exact sum_even_indicator k
  have hsq : (∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2) =
      (a : ℝ) * ((a : ℝ) + 1) * (2 * (a : ℝ) + 1) / 6 := by
    have h0 : (∑ i ∈ Finset.range (a + 1), (i : ℝ) ^ 2) =
        ∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp
    have h6 := sum_sq_range_succ a
    linarith
  have h_bot_sq : (∑ i ∈ Finset.range a, ((a - i : ℕ) : ℝ) ^ 2) =
      ∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2 := by
    rw [← Finset.sum_range_reflect (fun i => ((i + 1 : ℕ) : ℝ) ^ 2) a]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [show a - 1 - i + 1 = a - i by omega]
  have ha0 : (a : ℝ) ≠ 0 := by positivity
  have hb0 : (b : ℝ) ≠ 0 := by positivity
  have hba : (b : ℝ) = (a : ℝ) + 1 := by simp [a, b]
  have h_top_val : (∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ))) =
      (2 * (a : ℝ) + 1) / 12 := by
    rw [← Finset.sum_div, hsq, hba]
    field_simp
    ring
  have h_bot_val : (∑ i ∈ Finset.range a, (1 - ((a - i : ℕ) : ℝ) ^ 2 / (2 * (a : ℝ) * (b : ℝ)))) =
      (a : ℝ) - (2 * (a : ℝ) + 1) / 12 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, h_bot_sq, hsq, hba]
    field_simp
    ring
  rw [h1, h_bot_val, h_top_val]
  have ha_cast : (a : ℝ) = 2 * (k : ℝ) := by simp [a]
  rw [ha_cast]
  ring

private lemma part_c : ¬ ∃ C : ℝ, ∀ m n : ℕ, 0 < m → 0 < n → f m n < C := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 * C + 1) 1)
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    exact_mod_cast le_of_lt this
  have hval := discrepancy_2k1_2k k hk1
  have hf : f (2 * k + 1) (2 * k) = (2 * (k : ℝ) - 1) / 6 := by
    unfold f
    rw [hval, abs_neg, abs_of_nonneg]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hlt := hC (2 * k + 1) (2 * k) (by omega) (by omega)
  rw [hf] at hlt
  have hC_lt : 3 * C + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  linarith

public theorem imo_1997_p1 : statement :=
  ⟨part_a_even, part_a_odd, part_b, part_c⟩

end Imo1997P1
