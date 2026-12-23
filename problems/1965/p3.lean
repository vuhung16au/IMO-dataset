/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1965/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1965P3` -> `Imo1965P3`; `public theorem main`
-> `public theorem imo_1965_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace Imo1965P3

/-- Three-dimensional space, represented by Cartesian triples. -/
public abbrev Space3 := ℝ × ℝ × ℝ

/-- The vertex `A = (0, 0, 0)`. -/
@[expose] public def pointA : Space3 := (0, 0, 0)

/-- The vertex `B = (a, 0, 0)`, so that `AB = a` lies on the `x`-axis. -/
@[expose] public def pointB (a : ℝ) : Space3 := (a, 0, 0)

/-- The vertex `C = (c₁, c₂, d)`, lying in the plane `z = d`. -/
@[expose] public def pointC (c1 c2 d : ℝ) : Space3 := (c1, c2, d)

/-- The vertex `D = C + (b cos ω, b sin ω, 0)`, so that `CD = b` makes the
angle `ω` with the direction of `AB`. -/
@[expose] public noncomputable def pointD (b c1 c2 d omega : ℝ) : Space3 :=
  (c1 + b * Real.cos omega, c2 + b * Real.sin omega, d)

/-- The tetrahedron `ABCD` as the convex hull of the four vertices in the
coordinate model of IMO 1965 Problem 3. -/
@[expose] public noncomputable def tetrahedron
    (a b c1 c2 d omega : ℝ) : Set Space3 :=
  convexHull ℝ ({pointA, pointB a, pointC c1 c2 d,
    pointD b c1 c2 d omega} : Set Space3)

/-- The solid cut off by the plane `z = h` which contains `AB` (the part with
`z ≤ h`). -/
@[expose] public noncomputable def solidAB
    (a b c1 c2 d omega h : ℝ) : Set Space3 :=
  tetrahedron a b c1 c2 d omega ∩ {X : Space3 | X.2.2 ≤ h}

/-- The solid cut off by the plane `z = h` which contains `CD` (the part with
`z ≥ h`). -/
@[expose] public noncomputable def solidCD
    (a b c1 c2 d omega h : ℝ) : Set Space3 :=
  tetrahedron a b c1 c2 d omega ∩ {X : Space3 | h ≤ X.2.2}

/-- The three-dimensional Lebesgue volume of the solid containing `AB`. -/
@[expose] public noncomputable def volumeAB
    (a b c1 c2 d omega h : ℝ) : ℝ :=
  (MeasureTheory.volume (solidAB a b c1 c2 d omega h)).toReal

/-- The three-dimensional Lebesgue volume of the solid containing `CD`. -/
@[expose] public noncomputable def volumeCD
    (a b c1 c2 d omega h : ℝ) : ℝ :=
  (MeasureTheory.volume (solidCD a b c1 c2 d omega h)).toReal

/-- Complete statement of IMO 1965 Problem 3 in the coordinate model.

After a rigid motion we may take `A = (0,0,0)`, `B = (a,0,0)` and the common
perpendicular of the skew lines `AB` and `CD` as the `z`-axis; after possibly
interchanging `C`, `D` and reflecting, `C = (c₁,c₂,d)` and
`D = (c₁ + b cos ω, c₂ + b sin ω, d)` with `0 < ω ≤ π/2`. This is the general
configuration of two skew segments of lengths `a`, `b`, distance `d` and
angle `ω`. A plane parallel to both lines is a plane `z = h` with `0 < h < d`;
it divides the tetrahedron into `solidAB` (the part containing `AB`) and
`solidCD` (the part containing `CD`). The distances from the plane to `AB`
and `CD` are `h` and `d - h`, so the hypothesis `d(ε,AB)/d(ε,CD) = k` is
`h = k (d - h)`.

The conclusion is the volume-ratio formula `V_AB / V_CD = k²(k+3)/(3k+1)`,
written without division as
`volumeAB * (3k + 1) = volumeCD * k²(k+3)`. The parameters `c₁, c₂` are
arbitrary: the volume ratio is independent of them. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ a b c1 c2 d omega k h : ℝ,
    0 < a → 0 < b → 0 < d →
      0 < omega → omega ≤ Real.pi / 2 →
        0 < k → 0 < h → h < d →
          h = k * (d - h) →
            volumeAB a b c1 c2 d omega h * (3 * k + 1) =
              volumeCD a b c1 c2 d omega h * (k ^ 2 * (k + 3))

private lemma mem_tetrahedron_iff_exists_weights
    (a b c1 c2 d omega : ℝ) (X : Space3) :
    X ∈ tetrahedron a b c1 c2 d omega ↔
      ∃ l m n r : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ r ∧ l + m + n + r = 1 ∧
        X = l • pointA + m • pointB a + n • pointC c1 c2 d + r • pointD b c1 c2 d omega := by
  constructor
  · intro hX
    let T : Set Space3 :=
      {Y | ∃ l m n r : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ r ∧ l + m + n + r = 1 ∧
        Y = l • pointA + m • pointB a + n • pointC c1 c2 d + r • pointD b c1 c2 d omega}
    have hconv : Convex ℝ T := by
      rintro Y1 ⟨l1, m1, n1, r1, hl1, hm1, hn1, hr1, hs1, rfl⟩
        Y2 ⟨l2, m2, n2, r2, hl2, hm2, hn2, hr2, hs2, rfl⟩ p q hp hq hpq
      refine ⟨p * l1 + q * l2, p * m1 + q * m2, p * n1 + q * n2, p * r1 + q * r2,
        by positivity, by positivity, by positivity, by positivity,
          by linear_combination p * hs1 + q * hs2 + hpq, ?_⟩
      ext <;> simp [pointA, pointB, pointC, pointD] <;> ring
    have hsub : ({pointA, pointB a, pointC c1 c2 d, pointD b c1 c2 d omega} : Set Space3) ⊆ T := by
      rintro Y (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
      · exact ⟨0, 0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by ext <;> simp⟩
    exact convexHull_min hsub hconv hX
  · rintro ⟨l, m, n, r, hl, hm, hn, hr, hsum, rfl⟩
    let w : Fin 4 → ℝ := ![l, m, n, r]
    let z : Fin 4 → Space3 := ![pointA, pointB a, pointC c1 c2 d, pointD b c1 c2 d omega]
    have hw0 : ∀ i, 0 ≤ w i := by
      intro i
      fin_cases i <;> assumption
    have hw1 : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_four]
      exact hsum
    have hz : ∀ i, z i ∈ ({pointA, pointB a, pointC c1 c2 d, pointD b c1 c2 d omega} : Set Space3) := by
      intro i
      fin_cases i <;> simp [z]
    have hmem := mem_convexHull_of_exists_fintype w z hw0 hw1 hz rfl
    have heq : ∑ i, w i • z i =
        l • pointA + m • pointB a + n • pointC c1 c2 d + r • pointD b c1 c2 d omega := by
      rw [Fin.sum_univ_four]
      simp [w, z, add_assoc]
    rw [← heq]
    exact hmem

private lemma mem_tetrahedron_iff_coords
    {a b c1 c2 d omega : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hsin : 0 < Real.sin omega)
    (x y z : ℝ) :
    (x, y, z) ∈ tetrahedron a b c1 c2 d omega ↔
      0 ≤ z ∧ z ≤ d ∧
      (z / d) * c2 ≤ y ∧ y ≤ (z / d) * c2 + (z / d) * (b * Real.sin omega) ∧
      (z / d) * c1 + ((y - (z / d) * c2) / (b * Real.sin omega)) * (b * Real.cos omega) ≤ x ∧
      x ≤ (z / d) * c1 + ((y - (z / d) * c2) / (b * Real.sin omega)) * (b * Real.cos omega) +
        (1 - z / d) * a := by
  have hbsin : 0 < b * Real.sin omega := mul_pos hb hsin
  rw [mem_tetrahedron_iff_exists_weights]
  constructor
  · rintro ⟨l, m, n, r, hl, hm, hn, hr, hsum, hxyz⟩
    have hx : x = m * a + n * c1 + r * (c1 + b * Real.cos omega) := by
      have := congrArg Prod.fst hxyz
      simpa [pointA, pointB, pointC, pointD] using this
    have hy : y = n * c2 + r * (c2 + b * Real.sin omega) := by
      have := congrArg (fun p : Space3 => p.2.1) hxyz
      simpa [pointA, pointB, pointC, pointD] using this
    have hz : z = (n + r) * d := by
      have htmp := congrArg (fun p : Space3 => p.2.2) hxyz
      simp only [pointA, pointB, pointC, pointD, Prod.smul_mk, smul_eq_mul, Prod.snd_add] at htmp
      linarith
    have hzd : z / d = n + r := by
      rw [hz, mul_div_cancel_right₀ _ hd.ne']
    have hnr_le : n + r ≤ 1 := by linarith
    have hy_eq : (y - (z / d) * c2) / (b * Real.sin omega) = r := by
      rw [hzd, hy]
      field_simp [hbsin.ne']
      ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hz]; positivity
    · rw [hz]; nlinarith
    · rw [hzd, hy]; nlinarith
    · rw [hzd, hy]; nlinarith
    · rw [hy_eq, hzd, hx]
      have : 0 ≤ m * a := mul_nonneg hm ha.le
      linarith
    · rw [hy_eq, hzd, hx]
      have hml : m ≤ 1 - (n + r) := by linarith
      nlinarith
  · rintro ⟨hz0, hzd_le, hy0, hy1, hx0, hx1⟩
    set t := z / d
    set v := (y - t * c2) / (b * Real.sin omega)
    set u := (x - t * c1 - v * (b * Real.cos omega)) / a
    have ht0 : 0 ≤ t := div_nonneg hz0 hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr hzd_le
    have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hy0) hbsin.le
    have hv1 : v ≤ t := (div_le_iff₀ hbsin).mpr (by linarith)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) ha.le
    have hu1 : u ≤ 1 - t := (div_le_iff₀ ha).mpr (by linarith)
    refine ⟨1 - t - u, u, t - v, v, by linarith, hu0, by linarith, hv0, by ring, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [pointA, pointB, pointC, pointD, Prod.smul_mk, smul_eq_mul, Prod.fst_add]
      have : u * a = x - t * c1 - v * (b * Real.cos omega) :=
        div_mul_cancel₀ _ ha.ne'
      linarith
    · simp only [pointA, pointB, pointC, pointD, Prod.smul_mk, smul_eq_mul, Prod.snd_add, Prod.fst_add]
      have : v * (b * Real.sin omega) = y - t * c2 :=
        div_mul_cancel₀ _ hbsin.ne'
      linarith
    · simp only [pointA, pointB, pointC, pointD, Prod.smul_mk, smul_eq_mul, Prod.snd_add]
      have : t * d = z := div_mul_cancel₀ _ hd.ne'
      linarith

private lemma measurableSet_tetrahedron_slice
    (a b c1 c2 d omega z1 z2 : ℝ) :
    MeasurableSet
      (tetrahedron a b c1 c2 d omega ∩ {X : Space3 | z1 ≤ X.2.2 ∧ X.2.2 ≤ z2}) := by
  have hcomp : IsCompact (tetrahedron a b c1 c2 d omega) :=
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))).isCompact_convexHull ℝ
  have hz_cont : Continuous (fun X : Space3 => X.2.2) :=
    continuous_snd.comp continuous_snd
  have hclosed : IsClosed {X : Space3 | z1 ≤ X.2.2 ∧ X.2.2 ≤ z2} :=
    (isClosed_le continuous_const hz_cont).inter (isClosed_le hz_cont continuous_const)
  exact (hcomp.inter_right hclosed).measurableSet

private lemma volume_tetrahedron_slice
    {a b c1 c2 d omega z1 z2 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hsin : 0 < Real.sin omega)
    (hz1 : 0 ≤ z1) (hz12 : z1 ≤ z2) (hz2 : z2 ≤ d) :
    (MeasureTheory.volume
      (tetrahedron a b c1 c2 d omega ∩ {X : Space3 | z1 ≤ X.2.2 ∧ X.2.2 ≤ z2})).toReal =
      a * b * Real.sin omega * ((z2 ^ 2 - z1 ^ 2) / (2 * d) - (z2 ^ 3 - z1 ^ 3) / (3 * d ^ 2)) := by
  let S : Set Space3 :=
    tetrahedron a b c1 c2 d omega ∩ {X : Space3 | z1 ≤ X.2.2 ∧ X.2.2 ≤ z2}
  let y0 (z : ℝ) : ℝ := (z / d) * c2
  let y1 (z : ℝ) : ℝ := (z / d) * c2 + (z / d) * (b * Real.sin omega)
  let x0 (y z : ℝ) : ℝ :=
    (z / d) * c1 + ((y - (z / d) * c2) / (b * Real.sin omega)) * (b * Real.cos omega)
  let K : Set (ℝ × ℝ) := {yz : ℝ × ℝ | yz.2 ∈ Set.Icc z1 z2 ∧ yz.1 ∈ Set.Icc (y0 yz.2) (y1 yz.2)}
  have hK_meas : MeasurableSet K := by
    have h1 : MeasurableSet {yz : ℝ × ℝ | z1 ≤ yz.2 ∧ yz.2 ≤ z2} :=
      (measurableSet_Icc.preimage measurable_snd)
    have hy0_meas : Measurable (fun yz : ℝ × ℝ => y0 yz.2) :=
      ((measurable_snd.div_const d).mul_const c2)
    have hy1_meas : Measurable (fun yz : ℝ × ℝ => y1 yz.2) :=
      hy0_meas.add ((measurable_snd.div_const d).mul_const (b * Real.sin omega))
    have h2 : MeasurableSet {yz : ℝ × ℝ | y0 yz.2 ≤ yz.1 ∧ yz.1 ≤ y1 yz.2} :=
      (measurableSet_le hy0_meas measurable_fst).inter (measurableSet_le measurable_fst hy1_meas)
    exact h1.inter h2
  let f_yz : ℝ × ℝ → ENNReal :=
    K.indicator (fun yz => ENNReal.ofReal ((1 - yz.2 / d) * a))
  have hf_meas : Measurable f_yz :=
    (Measurable.ennreal_ofReal
      ((measurable_const.sub (measurable_snd.div_const d)).mul_const a)).indicator hK_meas
  have hslice_eq : ∀ yz : ℝ × ℝ,
      MeasureTheory.volume ((fun x : ℝ => (x, yz)) ⁻¹' S) = f_yz yz := by
    intro yz
    by_cases hyz : yz ∈ K
    · have hz_range : 0 ≤ yz.2 ∧ yz.2 ≤ d := ⟨hz1.trans hyz.1.1, hyz.1.2.trans hz2⟩
      have hpre : (fun x : ℝ => (x, yz)) ⁻¹' S =
          Set.Icc (x0 yz.1 yz.2) (x0 yz.1 yz.2 + (1 - yz.2 / d) * a) := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_ofPred_eq,
          mem_tetrahedron_iff_coords ha hb hd hsin, Set.mem_Icc]
        constructor
        · rintro ⟨⟨_, _, _, _, hx0, hx1⟩, hz1', hz2'⟩
          exact ⟨hx0, hx1⟩
        · rintro ⟨hx0, hx1⟩
          exact ⟨⟨hz_range.1, hz_range.2, hyz.2.1, hyz.2.2, hx0, hx1⟩, hyz.1.1, hyz.1.2⟩
      rw [hpre, Real.volume_Icc]
      dsimp [f_yz]
      rw [Set.indicator_of_mem hyz]
      ring_nf
    · have hpre : (fun x : ℝ => (x, yz)) ⁻¹' S = ∅ := by
        ext x
        simp only [Set.mem_preimage, S, Set.mem_inter_iff, Set.mem_ofPred_eq,
          mem_tetrahedron_iff_coords ha hb hd hsin, Set.mem_empty_iff_false, iff_false, not_and]
        intro htet hz1' hz2'
        apply hyz
        exact ⟨⟨hz1', hz2'⟩, htet.2.2.1, htet.2.2.2.1⟩
      rw [hpre, MeasureTheory.measure_empty]
      dsimp [f_yz]
      rw [Set.indicator_of_notMem hyz]
  have hvol_prod : MeasureTheory.volume S =
      ∫⁻ z : ℝ, (Set.Icc z1 z2).indicator
        (fun z => ENNReal.ofReal (a * b * Real.sin omega * ((z / d) * (1 - z / d)))) z ∂MeasureTheory.volume := by
    change (MeasureTheory.volume.prod MeasureTheory.volume) S = _
    rw [MeasureTheory.Measure.prod_apply_symm (measurableSet_tetrahedron_slice a b c1 c2 d omega z1 z2)]
    rw [MeasureTheory.lintegral_congr hslice_eq]
    rw [MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.lintegral_prod_symm f_yz hf_meas.aemeasurable]
    congr 1
    ext z
    by_cases hz : z ∈ Set.Icc z1 z2
    · have hinner : (fun y : ℝ => f_yz (y, z)) =
          (Set.Icc (y0 z) (y1 z)).indicator (fun _ => ENNReal.ofReal ((1 - z / d) * a)) := by
        ext y
        by_cases hy : y ∈ Set.Icc (y0 z) (y1 z)
        · have hyz : (y, z) ∈ K := ⟨hz, hy⟩
          simp [f_yz, hyz, hy]
        · have hyz : (y, z) ∉ K := fun h => hy h.2
          simp [f_yz, hyz, hy]
      rw [hinner, MeasureTheory.lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
      rw [Set.indicator_of_mem hz]
      have h1 : 0 ≤ (1 - z / d) * a := by
        have hzd : z / d ≤ 1 := (div_le_one hd).mpr (hz.2.trans hz2)
        exact mul_nonneg (sub_nonneg.mpr hzd) ha.le
      rw [← ENNReal.ofReal_mul h1]
      congr 1
      simp only [y0, y1]
      ring
    · have hinner : (fun y : ℝ => f_yz (y, z)) = fun _ => 0 := by
        ext y
        have hyz : (y, z) ∉ K := fun h => hz h.1
        simp [f_yz, hyz]
      rw [hinner, MeasureTheory.lintegral_zero, Set.indicator_of_notMem hz]
  let g : ℝ → ℝ := fun z => a * b * Real.sin omega * ((z / d) * (1 - z / d))
  have hg_cont : Continuous g := by fun_prop
  have hg_int : MeasureTheory.IntegrableOn g (Set.Icc z1 z2) MeasureTheory.volume :=
    hg_cont.continuousOn.integrableOn_Icc
  have hg_nn : ∀ z ∈ Set.Icc z1 z2, 0 ≤ g z := by
    intro z hz
    have hz0 : 0 ≤ z := hz1.trans hz.1
    have hzd : z / d ≤ 1 := (div_le_one hd).mpr (hz.2.trans hz2)
    have h1 : 0 ≤ z / d := div_nonneg hz0 hd.le
    have h2 : 0 ≤ 1 - z / d := sub_nonneg.mpr hzd
    have h3 : 0 ≤ a * b * Real.sin omega := mul_nonneg (mul_nonneg ha.le hb.le) hsin.le
    exact mul_nonneg h3 (mul_nonneg h1 h2)
  have hg_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc z1 z2)] g :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hg_nn)
  have hvol_eq : MeasureTheory.volume S = ENNReal.ofReal (∫ z in Set.Icc z1 z2, g z) := by
    rw [hvol_prod, MeasureTheory.lintegral_indicator measurableSet_Icc]
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int hg_ae).symm
  have hint_nn : 0 ≤ ∫ z in Set.Icc z1 z2, g z :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc hg_nn
  change (MeasureTheory.volume S).toReal = _
  rw [hvol_eq, ENNReal.toReal_ofReal hint_nn, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hz12]
  have hg_eq : (fun z => g z) =
      fun z => (a * b * Real.sin omega) * (z / d - z ^ 2 / d ^ 2) := by
    ext z
    simp only [g]
    ring
  rw [hg_eq, intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun z : ℝ => z / d) MeasureTheory.volume z1 z2 :=
    (continuous_id.div_const d).intervalIntegrable z1 z2
  have hint2 : IntervalIntegrable (fun z : ℝ => z ^ 2 / d ^ 2) MeasureTheory.volume z1 z2 :=
    ((continuous_pow 2).div_const (d ^ 2)).intervalIntegrable z1 z2
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_div d (fun z : ℝ => z),
    intervalIntegral.integral_div (d ^ 2) (fun z : ℝ => z ^ 2),
    integral_id, integral_pow 2]
  have h21 : (2 : ℕ) + 1 = 3 := rfl
  rw [h21]
  push_cast
  field_simp [hd.ne']
  ring

public theorem imo_1965_p3 : statement := by
  intro a b c1 c2 d omega k h ha hb hd homega homega2 hk hh0 hhd hkd
  have hsin : 0 < Real.sin omega :=
    Real.sin_pos_of_pos_of_lt_pi homega (lt_of_le_of_lt homega2 (by linarith [Real.pi_pos]))
  have hAB_set : solidAB a b c1 c2 d omega h =
      tetrahedron a b c1 c2 d omega ∩ {X : Space3 | 0 ≤ X.2.2 ∧ X.2.2 ≤ h} := by
    ext ⟨x, y, z⟩
    simp only [solidAB, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨htet, hz⟩
      have hcoords := (mem_tetrahedron_iff_coords ha hb hd hsin x y z).mp htet
      exact ⟨htet, hcoords.1, hz⟩
    · rintro ⟨htet, _, hz⟩
      exact ⟨htet, hz⟩
  have hCD_set : solidCD a b c1 c2 d omega h =
      tetrahedron a b c1 c2 d omega ∩ {X : Space3 | h ≤ X.2.2 ∧ X.2.2 ≤ d} := by
    ext ⟨x, y, z⟩
    simp only [solidCD, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨htet, hz⟩
      have hcoords := (mem_tetrahedron_iff_coords ha hb hd hsin x y z).mp htet
      exact ⟨htet, hz, hcoords.2.1⟩
    · rintro ⟨htet, hz, _⟩
      exact ⟨htet, hz⟩
  have hAB_vol : volumeAB a b c1 c2 d omega h =
      a * b * Real.sin omega * ((h ^ 2 - 0 ^ 2) / (2 * d) - (h ^ 3 - 0 ^ 3) / (3 * d ^ 2)) := by
    unfold volumeAB
    rw [hAB_set]
    exact volume_tetrahedron_slice ha hb hd hsin le_rfl hh0.le hhd.le
  have hCD_vol : volumeCD a b c1 c2 d omega h =
      a * b * Real.sin omega * ((d ^ 2 - h ^ 2) / (2 * d) - (d ^ 3 - h ^ 3) / (3 * d ^ 2)) := by
    unfold volumeCD
    rw [hCD_set]
    exact volume_tetrahedron_slice ha hb hd hsin hh0.le hhd.le le_rfl
  rw [hAB_vol, hCD_vol]
  have hd_eq : k * d = (k + 1) * h := by linarith
  have hk1 : 0 < k + 1 := by linarith
  have hd_val : d = ((k + 1) / k) * h := by
    field_simp [hk.ne']
    linarith
  rw [hd_val]
  field_simp [hk.ne', hk1.ne', hh0.ne']
  ring

end Imo1965P3
