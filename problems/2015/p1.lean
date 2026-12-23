/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2015/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2015P1` -> `Imo2015P1`; `public theorem main`
-> `public theorem imo_2015_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

namespace Imo2015P1


/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A finite set `S` of points is balanced if for any two different points
`A, B ∈ S` there is a point `C ∈ S` with `AC = BC`. -/
@[expose] public def balanced (S : Finset Plane) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∃ C ∈ S, dist A C = dist B C

/-- A finite set `S` is centre-free if for any three different points
`A, B, C ∈ S` there is no point `P ∈ S` with `PA = PB = PC`. -/
@[expose] public def centreFree (S : Finset Plane) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → A ≠ C → B ≠ C →
    ¬ ∃ P ∈ S, dist P A = dist P B ∧ dist P B = dist P C

/-- Complete statement of IMO 2015 Problem 1.

Part (a): for every integer `n ≥ 3` there is a balanced set of `n` points.
Part (b): a balanced centre-free set of `n ≥ 3` points exists exactly when
`n` is odd. The cardinality `n` is a natural number, matching the fact that
it counts points. -/
@[expose] public noncomputable def statement : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∃ S : Finset Plane, S.card = n ∧ balanced S) ∧
  (∀ n : ℕ, 3 ≤ n →
    ((∃ S : Finset Plane, S.card = n ∧ balanced S ∧ centreFree S) ↔ Odd n))


/-! ### Proof-stage auxiliary lemmas -/

private noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

private lemma dist_pt_sq (x y z w : ℝ) : dist (pt x y) (pt z w) ^ 2 = (x - z)^2 + (y - w)^2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two]
  simp [pt, Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity)]

private lemma chord_sq (a b : ℝ) :
    (Real.cos a - Real.cos b)^2 + (Real.sin a - Real.sin b)^2 = 2 - 2 * Real.cos (a - b) := by
  rw [Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq a
  have h2 := Real.cos_sq_add_sin_sq b
  nlinarith [h1, h2]

private noncomputable def ang (M k : ℕ) : ℝ := 2 * Real.pi * (k:ℝ) / (M:ℝ)

private noncomputable def z (M k : ℕ) : ℂ := Complex.exp ((ang M k : ℂ) * Complex.I)

private noncomputable def P (M k : ℕ) : Plane := pt (z M k).re (z M k).im

private lemma P_eq (M k : ℕ) : P M k = pt (Real.cos (ang M k)) (Real.sin (ang M k)) := by
  simp [P, z, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma P_inj {M i j : ℕ} (hi : i < M) (hj : j < M) (h : P M i = P M j) : i = j := by
  have hMpos : 0 < M := by omega
  have h0 : (z M i).re = (z M j).re := by
    have := congrArg (fun p : Plane => p.ofLp 0) h
    simpa [P, pt] using this
  have h1 : (z M i).im = (z M j).im := by
    have := congrArg (fun p : Plane => p.ofLp 1) h
    simpa [P, pt] using this
  have hz : z M i = z M j := Complex.ext h0 h1
  have hexp := Complex.exp_eq_exp_iff_exists_int.mp hz
  rcases hexp with ⟨q, hq⟩
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hq' : (ang M i : ℂ) = (ang M j : ℂ) + (q : ℂ) * (2 * Real.pi) := by
    have hq2 : ((ang M i : ℂ) * Complex.I)
        = ((ang M j : ℂ) + (q : ℂ) * (2 * Real.pi)) * Complex.I := by
      rw [hq]
      ring
    exact mul_right_cancel₀ hI hq2
  have hreal : ang M i = ang M j + (q : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.re hq'
    simpa using this
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hMpos)
  have hmul : (i : ℝ) = (j : ℝ) + (q : ℝ) * (M : ℝ) := by
    unfold ang at hreal
    field_simp at hreal
    nlinarith [hreal]
  have hlt1 : (i : ℝ) - (j : ℝ) < (M : ℝ) := by
    have hi' : (i : ℝ) < (M : ℝ) := by exact_mod_cast hi
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hlt2 : -((M : ℝ)) < (i : ℝ) - (j : ℝ) := by
    have hj' : (j : ℝ) < (M : ℝ) := by exact_mod_cast hj
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hdiff : (i : ℝ) - (j : ℝ) = (q : ℝ) * (M : ℝ) := by linarith
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have habs : |(q : ℝ)| * (M : ℝ) < (M : ℝ) := by
    have h_abs : |(i : ℝ) - (j : ℝ)| < (M : ℝ) := abs_lt.mpr ⟨hlt2, hlt1⟩
    have h_abs1 : |(i : ℝ) - (j : ℝ)| = |(q : ℝ)| * |(M : ℝ)| := by
      rw [hdiff, abs_mul]
    have hMabs : |(M : ℝ)| = (M : ℝ) := abs_of_pos hMposR
    rw [h_abs1, hMabs] at h_abs
    exact h_abs
  have hqabs : |(q : ℝ)| < 1 := by
    nlinarith [habs]
  have hq0 : q = 0 := by
    have h1' : (-1 : ℝ) < (q : ℝ) := (abs_lt.mp hqabs).1
    have h2' : (q : ℝ) < 1 := (abs_lt.mp hqabs).2
    have h1'' : (-1 : ℤ) < q := by exact_mod_cast h1'
    have h2'' : q < (1 : ℤ) := by exact_mod_cast h2'
    omega
  have hreal_eq : (i : ℝ) = (j : ℝ) := by
    rw [hq0] at hmul
    simpa using hmul
  exact_mod_cast hreal_eq


private lemma dist_P_sq (M i j : ℕ) :
    dist (P M i) (P M j)^2 = 2 - 2 * Real.cos (2 * Real.pi * ((i:ℝ) - (j:ℝ)) / (M:ℝ)) := by
  rw [P_eq, P_eq, dist_pt_sq]
  have h := chord_sq (ang M i) (ang M j)
  have hsub : ang M i - ang M j = 2 * Real.pi * ((i:ℝ) - (j:ℝ)) / (M:ℝ) := by
    unfold ang
    field_simp
  rw [hsub] at h
  exact h

private noncomputable def angIdx (n : ℕ) (t : ℤ) : ℝ := 2 * Real.pi * (t : ℝ) / (n : ℝ)

private lemma angIdx_sub (n i k : ℕ) : angIdx n ((i:ℤ) - (k:ℤ)) = 2 * Real.pi * ((i:ℝ) - (k:ℝ)) / (n:ℝ) := by
  unfold angIdx
  push_cast
  ring

private lemma dist_P_sq_idx (n i k : ℕ) :
    dist (P n i) (P n k)^2 = 2 - 2 * Real.cos (angIdx n ((i:ℤ) - (k:ℤ))) := by
  rw [dist_P_sq, angIdx_sub]

private lemma dist_eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 = b^2) : a = b := by
  exact (sq_eq_sq₀ ha hb).mp h

private lemma cos_angIdx_eq_of_dvd_sum {n : ℕ} (hn : 0 < n) {t1 t2 : ℤ}
    (h : (n : ℤ) ∣ (t1 + t2)) :
    Real.cos (angIdx n t1) = Real.cos (angIdx n t2) := by
  rcases h with ⟨q, hq⟩
  have hq' : t1 + t2 = (n : ℤ) * q := by omega
  have harg : angIdx n t1 = -angIdx n t2 + ((q : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold angIdx
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
    have hqR : (t1 : ℝ) + (t2 : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq'
    field_simp
    nlinarith [hqR]
  rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private lemma cos_angIdx_eq_iff {n : ℕ} (hn : 0 < n) {t1 t2 : ℤ}
    (h : Real.cos (angIdx n t1) = Real.cos (angIdx n t2)) :
    (n : ℤ) ∣ (t2 - t1) ∨ (n : ℤ) ∣ (t1 + t2) := by
  rw [Real.cos_eq_cos_iff] at h
  rcases h with ⟨k, hk | hk⟩
  · left
    have hR : (t2 : ℝ) = (t1 : ℝ) + (k : ℝ) * (n : ℝ) := by
      unfold angIdx at hk
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      field_simp at hk
      nlinarith [Real.pi_pos]
    have hZ : t2 = t1 + k * (n : ℤ) := by exact_mod_cast hR
    exact ⟨k, by rw [hZ]; ring⟩
  · right
    have hR : (t1 : ℝ) + (t2 : ℝ) = (k : ℝ) * (n : ℝ) := by
      unfold angIdx at hk
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
      field_simp at hk
      nlinarith [Real.pi_pos]
    have hZ : t1 + t2 = k * (n : ℤ) := by exact_mod_cast hR
    exact ⟨k, by rw [hZ]; ring⟩

private lemma int_eq_of_dvd_sub {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (n : ℤ) ∣ ((a : ℤ) - (b : ℤ))) : a = b := by
  have hlt : (((a : ℤ) - (b : ℤ))).natAbs < ((n : ℤ)).natAbs := by
    rw [Int.natAbs_natCast]
    exact Int.natAbs_coe_sub_coe_lt_of_lt ha hb
  have hzero : (a : ℤ) - (b : ℤ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hlt
  have : (a : ℤ) = (b : ℤ) := by linarith
  exact_mod_cast this

private lemma exists_k_of_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) (i j : ℕ) :
    ∃ k : ℕ, k < n ∧ (n : ℤ) ∣ ((i : ℤ) + (j : ℤ) - 2 * (k : ℤ)) := by
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  let t : ZMod n := (2⁻¹ : ZMod n) * ((i : ZMod n) + (j : ZMod n))
  refine ⟨t.val, ZMod.val_lt t, ?_⟩
  have ht : (2 : ZMod n) * t = (i : ZMod n) + (j : ZMod n) := by
    dsimp [t]
    rw [← mul_assoc]
    have h2 : (2 : ZMod n) * (2⁻¹ : ZMod n) = 1 :=
      ZMod.mul_inv_of_unit 2 ((ZMod.isUnit_iff_coprime 2 n).mpr hcop)
    rw [h2, one_mul]
  have hkv : ((t.val : ℕ) : ZMod n) = t := ZMod.natCast_zmod_val t
  have hz : ((2 * t.val : ℕ) : ZMod n) = ((i + j : ℕ) : ZMod n) := by
    push_cast
    rw [hkv]
    simpa [mul_comm] using ht
  have hint : ((2 * t.val : ℤ) : ZMod n) = ((i + j : ℤ) : ZMod n) := by
    simpa using hz
  have hme := (ZMod.intCast_eq_intCast_iff _ _ n).mp hint
  have hdvd : (n : ℤ) ∣ ((i : ℤ) + (j : ℤ)) - 2 * (t.val : ℤ) := Int.modEq_iff_dvd.mp hme
  simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hdvd

private lemma balance_odd {n i j : ℕ} (hn : 0 < n) (hodd : Odd n) :
    ∃ k : ℕ, k < n ∧ dist (P n i) (P n k) = dist (P n j) (P n k) := by
  obtain ⟨k, hk, hdiv⟩ := exists_k_of_odd hn hodd i j
  refine ⟨k, hk, ?_⟩
  have hsum : (n : ℤ) ∣ (((i:ℤ) - (k:ℤ)) + ((j:ℤ) - (k:ℤ))) := by
    have : ((i:ℤ) - (k:ℤ)) + ((j:ℤ) - (k:ℤ)) = (i:ℤ) + (j:ℤ) - 2*(k:ℤ) := by ring
    rwa [this]
  have hcos := cos_angIdx_eq_of_dvd_sum hn hsum
  apply dist_eq_of_sq_eq (dist_nonneg) (dist_nonneg)
  rw [dist_P_sq_idx, dist_P_sq_idx, hcos]

private lemma centreFree_odd {n i a b c : ℕ} (hn : 0 < n)
    (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAB : dist (P n i) (P n a) = dist (P n i) (P n b))
    (hAC : dist (P n i) (P n a) = dist (P n i) (P n c)) : False := by
  have h1 : (n : ℤ) ∣ (2 * (i : ℤ) - (a : ℤ) - (b : ℤ)) := by
    have hsq : dist (P n i) (P n a)^2 = dist (P n i) (P n b)^2 := by rw [hAB]
    rw [dist_P_sq_idx, dist_P_sq_idx] at hsq
    have hcos : Real.cos (angIdx n ((i:ℤ) - (a:ℤ))) = Real.cos (angIdx n ((i:ℤ) - (b:ℤ))) := by
      linarith
    have hcase := cos_angIdx_eq_iff hn hcos
    rcases hcase with hd | hd
    · exfalso
      have hsub : ((i:ℤ) - (b:ℤ)) - ((i:ℤ) - (a:ℤ)) = (a:ℤ) - (b:ℤ) := by ring
      rw [hsub] at hd
      exact hab (int_eq_of_dvd_sub ha hb hd)
    · have : ((i:ℤ) - (a:ℤ)) + ((i:ℤ) - (b:ℤ)) = 2*(i:ℤ) - (a:ℤ) - (b:ℤ) := by ring
      rwa [this] at hd
  have h2 : (n : ℤ) ∣ (2 * (i : ℤ) - (a : ℤ) - (c : ℤ)) := by
    have hsq : dist (P n i) (P n a)^2 = dist (P n i) (P n c)^2 := by rw [hAC]
    rw [dist_P_sq_idx, dist_P_sq_idx] at hsq
    have hcos : Real.cos (angIdx n ((i:ℤ) - (a:ℤ))) = Real.cos (angIdx n ((i:ℤ) - (c:ℤ))) := by
      linarith
    have hcase := cos_angIdx_eq_iff hn hcos
    rcases hcase with hd | hd
    · exfalso
      have hsub : ((i:ℤ) - (c:ℤ)) - ((i:ℤ) - (a:ℤ)) = (a:ℤ) - (c:ℤ) := by ring
      rw [hsub] at hd
      exact hac (int_eq_of_dvd_sub ha hc hd)
    · have : ((i:ℤ) - (a:ℤ)) + ((i:ℤ) - (c:ℤ)) = 2*(i:ℤ) - (a:ℤ) - (c:ℤ) := by ring
      rwa [this] at hd
  have hdiff : (n : ℤ) ∣ ((b:ℤ) - (c:ℤ)) := by
    have hsub : (2 * (i : ℤ) - (a : ℤ) - (b : ℤ)) - (2 * (i : ℤ) - (a : ℤ) - (c : ℤ)) = (c:ℤ) - (b:ℤ) := by ring
    have := dvd_sub h1 h2
    rw [hsub] at this
    -- n | c - b -> n | b - c
    have hneg : ((b:ℤ) - (c:ℤ)) = -((c:ℤ) - (b:ℤ)) := by ring
    rw [hneg]
    exact dvd_neg.mpr this
  exact hbc (int_eq_of_dvd_sub hb hc hdiff)



private lemma dist_origin_P (M k : ℕ) : dist (pt 0 0) (P M k) = 1 := by
  have hsq : dist (pt 0 0) (P M k) ^ 2 = 1 := by
    rw [P_eq, dist_pt_sq]
    have h := Real.cos_sq_add_sin_sq (ang M k)
    simp only [zero_sub, neg_sq]
    nlinarith [h]
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact h
  · have := dist_nonneg (x := pt 0 0) (y := P M k)
    linarith



private lemma cos_equilateral_m {m : ℕ} (hm : 2 ≤ m) {t : ℤ}
    (ht : t = (m : ℤ) - 1 ∨ t = -((m : ℤ) - 1)) :
    Real.cos (2 * Real.pi * (t : ℝ) / ((3 * ((m + m) : ℕ) - 6 : ℕ) : ℝ)) = 1 / 2 := by
  have hM : 3 * (m + m) - 6 = 6 * (m - 1) := by omega
  have hm1cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    norm_num
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rcases ht with ht | ht
  · have harg : 2 * Real.pi * (t : ℝ) / ((3 * ((m + m) : ℕ) - 6 : ℕ) : ℝ) = Real.pi / 3 := by
      rw [ht, hM]
      push_cast
      rw [hm1cast]
      field_simp
      ring
    rw [harg, Real.cos_pi_div_three]
  · have harg : 2 * Real.pi * (t : ℝ) / ((3 * ((m + m) : ℕ) - 6 : ℕ) : ℝ) = -(Real.pi / 3) := by
      rw [ht, hM]
      push_cast
      rw [hm1cast]
      field_simp
      ring
    rw [harg, Real.cos_neg, Real.cos_pi_div_three]

private lemma dist_P_equilateral_m {m j k : ℕ} (hm : 2 ≤ m)
    (ht : ((j : ℤ) - (k : ℤ)) = (m : ℤ) - 1 ∨
      ((j : ℤ) - (k : ℤ)) = -((m : ℤ) - 1)) :
    dist (P (3 * (m + m) - 6) j) (P (3 * (m + m) - 6) k) = 1 := by
  have hcos := cos_equilateral_m hm ht
  have hcast : ((j : ℝ) - (k : ℝ)) = ((((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) := by
    push_cast
    ring
  have hsq : dist (P (3 * (m + m) - 6) j) (P (3 * (m + m) - 6) k) ^ 2 = 1 := by
    rw [dist_P_sq, hcast, hcos]
    norm_num
  exact (sq_eq_sq₀ (dist_nonneg) (by norm_num : (0 : ℝ) ≤ 1)).mp (by rw [hsq]; norm_num)

private noncomputable def evenSet (n : ℕ) : Finset Plane :=
  insert (pt 0 0) ((Finset.Icc 1 (n - 1)).image (fun k => P (3 * n - 6) k))

private lemma evenSet_card {n : ℕ} (hn : 4 ≤ n) : (evenSet n).card = n := by
  unfold evenSet
  have hO : pt 0 0 ∉ (Finset.Icc 1 (n - 1)).image (fun k => P (3 * n - 6) k) := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨k, hk, hkO⟩ := hmem
    have h1 := dist_origin_P (3 * n - 6) k
    rw [hkO] at h1
    simp at h1
  have hinj : Set.InjOn (fun k => P (3 * n - 6) k) ↑(Finset.Icc 1 (n - 1)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    exact P_inj (by omega) (by omega) hab
  rw [Finset.card_insert_of_notMem hO, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

private lemma evenSet_balanced {n : ℕ} (hn : 4 ≤ n) (heven : Even n) : balanced (evenSet n) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  intro A hA B hB hAB
  unfold evenSet at hA hB
  rw [Finset.mem_insert, Finset.mem_image] at hA hB
  rcases hA with rfl | ⟨i, hi, rfl⟩
  · rcases hB with hB | ⟨j, hj, rfl⟩
    · exact (hAB hB.symm).elim
    · rw [Finset.mem_Icc] at hj
      let k := if j ≤ m then m - 1 + j else j - m + 1
      have hkIcc : k ∈ Finset.Icc 1 (m + m - 1) := by
        rw [Finset.mem_Icc]
        have h1 := hj.1
        have h2 := hj.2
        dsimp [k]
        split_ifs <;> omega
      refine ⟨P (3 * (m + m) - 6) k, ?_, ?_⟩
      · rw [evenSet]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hkIcc, rfl⟩)
      · rw [dist_origin_P]
        have hd : dist (P (3 * (m + m) - 6) j) (P (3 * (m + m) - 6) k) = 1 := by
          apply dist_P_equilateral_m (m := m) hm2
          have hmcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]
            norm_num
          dsimp [k]
          split_ifs with hjm
          · right
            omega
          · left
            omega
        rw [hd]
  · rcases hB with hB | ⟨j, hj, rfl⟩
    · rw [hB]
      rw [Finset.mem_Icc] at hi
      let k := if i ≤ m then m - 1 + i else i - m + 1
      have hkIcc : k ∈ Finset.Icc 1 (m + m - 1) := by
        rw [Finset.mem_Icc]
        have h1 := hi.1
        have h2 := hi.2
        dsimp [k]
        split_ifs <;> omega
      refine ⟨P (3 * (m + m) - 6) k, ?_, ?_⟩
      · rw [evenSet]
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hkIcc, rfl⟩)
      · have hd : dist (P (3 * (m + m) - 6) i) (P (3 * (m + m) - 6) k) = 1 := by
          apply dist_P_equilateral_m (m := m) hm2
          have hmcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m)]
            norm_num
          dsimp [k]
          split_ifs with him
          · right
            omega
          · left
            omega
        rw [hd, dist_origin_P]
    · refine ⟨pt 0 0, ?_, ?_⟩
      · rw [evenSet]
        exact Finset.mem_insert_self (pt 0 0) _
      · rw [dist_comm (P (3 * (m + m) - 6) i) (pt 0 0),
          dist_comm (P (3 * (m + m) - 6) j) (pt 0 0), dist_origin_P, dist_origin_P]



private lemma witness_exists {S : Finset Plane} (hbal : balanced S) {T : Finset Plane}
    (hT : T ∈ S.powersetCard 2) :
    ∃ C ∈ S, ∀ A ∈ T, ∀ B ∈ T, A ≠ B → dist A C = dist B C := by
  rw [Finset.mem_powersetCard] at hT
  obtain ⟨hTS, hTcard⟩ := hT
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hTcard
  obtain ⟨C, hCS, hdist⟩ := hbal A (hTS (by simp)) B (hTS (by simp)) hAB
  refine ⟨C, hCS, ?_⟩
  intro A' hA' B' hB' hA'B'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA' hB'
  rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
  · exact (hA'B' rfl).elim
  · exact hdist
  · exact hdist.symm
  · exact (hA'B' rfl).elim

private noncomputable def guard (S : Finset Plane) (hbal : balanced S) (T : Finset Plane) : Plane :=
  if hT : T ∈ S.powersetCard 2 then Classical.choose (witness_exists hbal hT) else 0

private lemma guard_mem {S : Finset Plane} {hbal : balanced S} {T : Finset Plane}
    (hT : T ∈ S.powersetCard 2) : guard S hbal T ∈ S := by
  unfold guard
  rw [dite_eq_left hT]
  exact (Classical.choose_spec (witness_exists hbal hT)).1

private lemma guard_eq {S : Finset Plane} {hbal : balanced S} {T : Finset Plane}
    (hT : T ∈ S.powersetCard 2) {A B : Plane} (hA : A ∈ T) (hB : B ∈ T) (hAB : A ≠ B) :
    dist A (guard S hbal T) = dist B (guard S hbal T) := by
  unfold guard
  rw [dite_eq_left hT]
  exact (Classical.choose_spec (witness_exists hbal hT)).2 A hA B hB hAB

private lemma choose_two_add_self (m : ℕ) : (m + m).choose 2 = m * (2 * m - 1) := by
  rw [Nat.choose_two_right]
  have hm : 2 * m - 1 = m + m - 1 := by omega
  rw [hm]
  have h2 : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
  rw [h2]
  exact Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)

private lemma exists_large_fiber {S : Finset Plane} {m : ℕ} (hm1 : 1 ≤ m) (hcard : S.card = m + m)
    (hbal : balanced S) :
    ∃ P ∈ S, m ≤ ((S.powersetCard 2).filter (fun T => guard S hbal T = P)).card := by
  let P2 := S.powersetCard 2
  let fib : Plane → Finset (Finset Plane) :=
    fun P => P2.filter (fun T => guard S hbal T = P)
  have hdisj : (S : Set Plane).PairwiseDisjoint fib := by
    intro P1 hP1 P2' hP2' hne
    change Disjoint (fib P1) (fib P2')
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    simp only [fib, Finset.mem_filter] at hT1 hT2
    exact hne (hT1.2.symm.trans hT2.2)
  have hunion : S.biUnion fib = P2 := by
    ext T
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨P, hP, hT⟩
      exact (Finset.mem_filter.mp hT).1
    · intro hT
      refine ⟨guard S hbal T, guard_mem hT, ?_⟩
      simp only [fib, Finset.mem_filter]
      exact ⟨hT, trivial⟩
  have hsum : ∑ P ∈ S, (fib P).card = P2.card := by
    have h := Finset.card_biUnion hdisj
    rw [hunion] at h
    exact h.symm
  have htotal : P2.card = m * (2 * m - 1) := by
    simp only [P2]
    rw [Finset.card_powersetCard, hcard, choose_two_add_self]
  by_contra hno
  push Not at hno
  change ∀ P ∈ S, (fib P).card < m at hno
  have hle : P2.card ≤ S.card * (m - 1) := by
    calc P2.card = ∑ P ∈ S, (fib P).card := hsum.symm
      _ ≤ ∑ P ∈ S, (m - 1) := Finset.sum_le_sum (fun P hP => by have := hno P hP; omega)
      _ = S.card • (m - 1) := Finset.sum_const _
      _ = S.card * (m - 1) := by simp
  rw [htotal, hcard] at hle
  have hm1cast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by
    rw [Nat.cast_sub hm1]
    norm_num
  have h2m1cast : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have hleZ : (m : ℤ) * (2 * (m : ℤ) - 1) ≤
      ((m + m : ℕ) : ℤ) * ((m : ℤ) - 1) := by
    have hcast : ((m * (2 * m - 1) : ℕ) : ℤ) ≤ (((m + m) * (m - 1) : ℕ) : ℤ) := by
      exact_mod_cast hle
    push_cast at hcast
    rw [h2m1cast, hm1cast] at hcast
    exact hcast
  have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
  nlinarith [hleZ, hm1Z]



private lemma no_balanced_centreFree_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    (S : Finset Plane) (hcard : S.card = n) (hbal : balanced S) :
    ¬ centreFree S := by
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by omega
  intro hcf
  obtain ⟨P, hPS, hPfiber⟩ := exists_large_fiber (S := S) (m := m) hm1 hcard hbal
  let F := (S.powersetCard 2).filter (fun T => guard S hbal T = P)
  have hFcard : m ≤ F.card := hPfiber
  have hPnotin : ∀ T ∈ F, P ∉ T := by
    intro T hT hPT
    have hT' := hT
    simp only [F, Finset.mem_filter] at hT'
    have hT2 : T ∈ S.powersetCard 2 := hT'.1
    have hTguard : guard S hbal T = P := hT'.2
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT2
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hTcard
    rw [Finset.mem_insert, Finset.mem_singleton] at hPT
    have hd := guard_eq (S := S) (hbal := hbal) hT2 (A := A) (B := B)
      (by simp) (by simp) hAB
    rw [hTguard] at hd
    rcases hPT with hPA | hPB
    · rw [hPA] at hd
      rw [dist_self] at hd
      have hBA : B = A := dist_eq_zero.mp hd.symm
      exact hAB hBA.symm
    · rw [hPB] at hd
      rw [dist_self] at hd
      have hAB' : A = B := dist_eq_zero.mp hd
      exact hAB hAB'
  have hdisjF : (F : Set (Finset Plane)).PairwiseDisjoint id := by
    intro T1 hT1 T2 hT2 hne
    change Disjoint T1 T2
    rw [Finset.disjoint_left]
    intro A hAT1 hAT2
    have hT1' : T1 ∈ F := hT1
    have hT2' : T2 ∈ F := hT2
    simp only [F, Finset.mem_filter] at hT1' hT2'
    have hT1mem : T1 ∈ S.powersetCard 2 := hT1'.1
    have hT1guard : guard S hbal T1 = P := hT1'.2
    have hT2mem : T2 ∈ S.powersetCard 2 := hT2'.1
    have hT2guard : guard S hbal T2 = P := hT2'.2
    obtain ⟨hT1sub, hT1card⟩ := Finset.mem_powersetCard.mp hT1mem
    obtain ⟨hT2sub, hT2card⟩ := Finset.mem_powersetCard.mp hT2mem
    have hAcard : (T1.erase A).card = 1 := by
      rw [Finset.card_erase_of_mem hAT1, hT1card]
    obtain ⟨B, hBerase⟩ := Finset.card_eq_one.mp hAcard
    have hBmem : B ∈ T1.erase A := by
      rw [hBerase]
      simp
    obtain ⟨hBA, hBT1⟩ := Finset.mem_erase.mp hBmem
    have hAB : A ≠ B := hBA.symm
    have hT1AB : T1 = {A, B} := by
      have h := Finset.insert_erase hAT1
      rw [hBerase] at h
      exact h.symm
    have hAcard2 : (T2.erase A).card = 1 := by
      rw [Finset.card_erase_of_mem hAT2, hT2card]
    obtain ⟨C, hCerase⟩ := Finset.card_eq_one.mp hAcard2
    have hCmem : C ∈ T2.erase A := by
      rw [hCerase]
      simp
    obtain ⟨hCA, hCT2⟩ := Finset.mem_erase.mp hCmem
    have hAC : A ≠ C := hCA.symm
    have hT2AC : T2 = {A, C} := by
      have h := Finset.insert_erase hAT2
      rw [hCerase] at h
      exact h.symm
    have hBC : B ≠ C := by
      intro hBCeq
      apply hne
      rw [hT1AB, hT2AC, hBCeq]
    have hAS : A ∈ S := hT1sub (by rw [hT1AB]; simp)
    have hBS : B ∈ S := hT1sub (by rw [hT1AB]; simp)
    have hCS : C ∈ S := hT2sub (by rw [hT2AC]; simp)
    have hg1 := guard_eq (S := S) (hbal := hbal) hT1mem (A := A) (B := B)
      (by rw [hT1AB]; simp) (by rw [hT1AB]; simp) hAB
    rw [hT1guard] at hg1
    have hg2 := guard_eq (S := S) (hbal := hbal) hT2mem (A := A) (B := C)
      (by rw [hT2AC]; simp) (by rw [hT2AC]; simp) hAC
    rw [hT2guard] at hg2
    have h1 : dist P A = dist P B := by
      rw [dist_comm P A, dist_comm P B]
      exact hg1
    have h2 : dist P B = dist P C := by
      rw [dist_comm P B, dist_comm P C]
      exact hg1.symm.trans hg2
    exact hcf A hAS B hBS C hCS hAB hAC hBC ⟨P, hPS, h1, h2⟩
  let U := F.biUnion id
  have hUcard : U.card = F.card * 2 := by
    change (F.biUnion id).card = F.card * 2
    rw [Finset.card_biUnion hdisjF]
    calc ∑ T ∈ F, T.card = ∑ T ∈ F, 2 := by
          apply Finset.sum_congr rfl
          intro T hT
          have hT' := hT
          simp only [F, Finset.mem_filter] at hT'
          exact (Finset.mem_powersetCard.mp hT'.1).2
      _ = F.card * 2 := by
          rw [Finset.sum_const]
          simp
  have hUsub : U ⊆ S.erase P := by
    intro x hx
    rw [Finset.mem_erase]
    constructor
    · intro hxP
      simp only [U, Finset.mem_biUnion] at hx
      obtain ⟨T, hT, hxT⟩ := hx
      have hxT' : P ∈ T := by rwa [hxP] at hxT
      exact hPnotin T hT hxT'
    · simp only [U, Finset.mem_biUnion] at hx
      obtain ⟨T, hT, hxT⟩ := hx
      have hT' := hT
      simp only [F, Finset.mem_filter] at hT'
      exact (Finset.mem_powersetCard.mp hT'.1).1 hxT
  have hUle : U.card ≤ (S.erase P).card := Finset.card_le_card hUsub
  rw [Finset.card_erase_of_mem hPS, hcard] at hUle
  have hlow : m + m ≤ U.card := by
    rw [hUcard]
    omega
  omega



private noncomputable def oddSet (n : ℕ) : Finset Plane :=
  (Finset.univ : Finset (Fin n)).image (fun k : Fin n => P n k.val)

private lemma oddSet_card {n : ℕ} : (oddSet n).card = n := by
  rw [oddSet]
  have hinj : Set.InjOn (fun k : Fin n => P n k.val) ↑(Finset.univ : Finset (Fin n)) := by
    intro i _ j _ h
    apply Fin.ext
    exact P_inj i.isLt j.isLt h
  rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]

private lemma oddSet_balanced {n : ℕ} (hn : 0 < n) (hodd : Odd n) : balanced (oddSet n) := by
  intro A hA B hB hAB
  rw [oddSet] at hA hB
  rw [Finset.mem_image] at hA hB
  obtain ⟨i, _, rfl⟩ := hA
  obtain ⟨j, _, rfl⟩ := hB
  obtain ⟨k, hk, hdist⟩ := balance_odd (n := n) hn hodd (i := i.val) (j := j.val)
  refine ⟨P n k, ?_, hdist⟩
  rw [oddSet, Finset.mem_image]
  exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩

private lemma oddSet_centreFree {n : ℕ} (hn : 0 < n) : centreFree (oddSet n) := by
  intro A hA B hB C hC hAB hAC hBC ⟨P, hP, hPA, hPB⟩
  rw [oddSet] at hA hB hC hP
  rw [Finset.mem_image] at hA hB hC hP
  obtain ⟨i, _, rfl⟩ := hA
  obtain ⟨a, _, rfl⟩ := hB
  obtain ⟨b, _, rfl⟩ := hC
  obtain ⟨c, _, rfl⟩ := hP
  have hia : i.val ≠ a.val := by
    intro h
    apply hAB
    rw [h]
  have hib : i.val ≠ b.val := by
    intro h
    apply hAC
    rw [h]
  have hab : a.val ≠ b.val := by
    intro h
    apply hBC
    rw [h]
  have hdistAB : dist (P n c.val) (P n i.val) = dist (P n c.val) (P n a.val) := hPA
  have hdistAC : dist (P n c.val) (P n i.val) = dist (P n c.val) (P n b.val) := by
    rw [hdistAB, hPB]
  exact centreFree_odd (n := n) (i := c.val) (a := i.val) (b := a.val) (c := b.val)
    hn i.isLt a.isLt b.isLt hia hib hab hdistAB hdistAC


public theorem imo_2015_p1 : statement := by
  constructor
  · intro n hn
    by_cases hodd : Odd n
    · exact ⟨oddSet n, oddSet_card, oddSet_balanced (by omega) hodd⟩
    · have heven : Even n := Nat.not_odd_iff_even.mp hodd
      have hn4 : 4 ≤ n := by
        rcases heven with ⟨m, hm⟩
        omega
      exact ⟨evenSet n, evenSet_card hn4, evenSet_balanced hn4 heven⟩
  · intro n hn
    constructor
    · rintro ⟨S, hcard, hbal, hcf⟩
      by_contra hodd
      have heven : Even n := Nat.not_odd_iff_even.mp hodd
      exact no_balanced_centreFree_even hn heven S hcard hbal hcf
    · intro hodd
      exact ⟨oddSet n, oddSet_card, oddSet_balanced (by omega) hodd,
        oddSet_centreFree (by omega)⟩


end Imo2015P1
