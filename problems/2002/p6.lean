/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2002/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2002P6` -> `Imo2002P6`; `public theorem main`
-> `public theorem imo_2002_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace Imo2002P6

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `P` lies on the line through `A` and `B`. -/
@[expose] public noncomputable def onLine (A B P : Plane) : Prop :=
  ∃ t : ℝ, P = (1 - t) • A + t • B

/-- A line through two distinct points `A`, `B` meets the unit circle
centered at `O`. Since a line meets a unit circle exactly when its distance
from the center is at most `1`, this is expressed by the existence of a point
`P` on the line with `dist P O ≤ 1`. -/
@[expose] public noncomputable def lineMeetsCircle (A B O : Plane) : Prop :=
  ∃ P : Plane, onLine A B P ∧ dist P O ≤ 1

/-- No line meets more than two of the unit circles centered at
`O : Fin n → Plane`. A line is represented by two distinct points `A, B`;
the condition says that if it meets the circles centered at `O i`, `O j`,
`O k`, then two of the indices `i, j, k` coincide. -/
@[expose] public def lineMeetsAtMostTwo (n : ℕ) (O : Fin n → Plane) : Prop :=
  ∀ A B : Plane, A ≠ B → ∀ i j k : Fin n,
    lineMeetsCircle A B (O i) →
    lineMeetsCircle A B (O j) →
    lineMeetsCircle A B (O k) →
      i = j ∨ i = k ∨ j = k

/-- Complete statement of IMO 2002 Problem 6.

The `n > 2` unit circles have centers `O_1, ..., O_n`, indexed by
`Fin n`. The hypothesis `lineMeetsAtMostTwo n O` says that no line meets more
than two of the circles. The conclusion is the full inequality
`∑_{i<j} 1/O_iO_j ≤ (n-1)π/4`; here the double sum over `Fin n` restricted
by `i < j` is the official sum over `1 ≤ i < j ≤ n`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ O : Fin n → Plane,
    lineMeetsAtMostTwo n O →
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then (1 : ℝ) / dist (O i) (O j) else 0)
      ≤ ((n : ℝ) - 1) * Real.pi / 4

/-! ### Part 1: Complex-plane translation and altitude bound -/

private noncomputable def toC (P : Plane) : ℂ := ⟨P 0, P 1⟩

private noncomputable def ofC (z : ℂ) : Plane := !₂[z.re, z.im]

private lemma toC_ofC (z : ℂ) : toC (ofC z) = z := by
  apply Complex.ext <;> simp [toC, ofC]

private lemma ofC_toC (P : Plane) : ofC (toC P) = P := by
  ext i
  fin_cases i <;> simp [toC, ofC]

private lemma dist_toC (P Q : Plane) : dist (toC P) (toC Q) = dist P Q := by
  rw [Complex.dist_eq, EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp [toC, Fin.sum_univ_two, Real.dist_eq, sq]

private lemma toC_inj {P Q : Plane} (h : toC P = toC Q) : P = Q := by
  rw [← ofC_toC P, ← ofC_toC Q, h]

private lemma ofC_inj {a b : ℂ} (h : ofC a = ofC b) : a = b := by
  rw [← toC_ofC a, ← toC_ofC b, h]

private lemma lineMeetsCircle_of_complex {a b : ℂ} (P : Plane)
    (t : ℝ) (ht : ‖((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b - toC P‖ ≤ 1) :
    lineMeetsCircle (ofC a) (ofC b) P := by
  refine ⟨(1 - t) • ofC a + t • ofC b, ⟨t, rfl⟩, ?_⟩
  rw [← dist_toC, Complex.dist_eq]
  have h1 : toC ((1 - t) • ofC a + t • ofC b) = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b := by
    apply Complex.ext <;> simp [toC, ofC]
  rw [h1]
  exact ht

private def detC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

private lemma detC_self (u : ℂ) : detC u u = 0 := by
  simp [detC]; ring

private lemma detC_anticomm (u v : ℂ) : detC u v = -detC v u := by
  simp [detC]; ring

private lemma detC_neg_left (u v : ℂ) : detC (-u) v = -detC u v := by
  simp [detC]; ring

private lemma detC_neg_right (u v : ℂ) : detC u (-v) = -detC u v := by
  simp [detC]; ring

private lemma detC_sub_right (u v w : ℂ) : detC u (v - w) = detC u v - detC u w := by
  simp [detC]; ring

private lemma detC_eq_im_div {u v : ℂ} :
    (v / u).im = detC u v / ‖u‖ ^ 2 := by
  rw [Complex.div_im]
  have hsq : Complex.normSq u = ‖u‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
  rw [hsq, detC]
  ring

private lemma detC_eq_norm_mul_sin {u v : ℂ} :
    detC u v = ‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg) := by
  have hu := Complex.norm_mul_cos_add_sin_mul_I u
  have hv := Complex.norm_mul_cos_add_sin_mul_I v
  have hure : u.re = ‖u‖ * Real.cos u.arg := by
    conv_lhs => rw [← hu]
    simp
  have huim : u.im = ‖u‖ * Real.sin u.arg := by
    conv_lhs => rw [← hu]
    simp
  have hvre : v.re = ‖v‖ * Real.cos v.arg := by
    conv_lhs => rw [← hv]
    simp
  have hvim : v.im = ‖v‖ * Real.sin v.arg := by
    conv_lhs => rw [← hv]
    simp
  rw [detC, hure, huim, hvre, hvim, Real.sin_sub]
  ring

private lemma centers_inj {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {i j : Fin n} (hij : i ≠ j) :
    toC (O i) ≠ toC (O j) := by
  intro heq
  have hk_ex : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i, j} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨k, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hk' := hk.2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    exact ⟨k, hk'.1, hk'.2⟩
  obtain ⟨k, hki, hkj⟩ := hk_ex
  let a := toC (O i)
  let b : ℂ := if toC (O k) = a then a + 1 else toC (O k)
  have hab : a ≠ b := by
    dsimp [b]
    split_ifs with h
    · intro h0
      have : (1 : ℂ) = 0 := by linear_combination -h0
      exact one_ne_zero this
    · exact Ne.symm h
  have hAB : ofC a ≠ ofC b := fun h => hab (ofC_inj h)
  have hi : lineMeetsCircle (ofC a) (ofC b) (O i) :=
    lineMeetsCircle_of_complex (O i) 0 (by simp [a])
  have hj : lineMeetsCircle (ofC a) (ofC b) (O j) :=
    lineMeetsCircle_of_complex (O j) 0 (by simp [a, heq])
  have hk : lineMeetsCircle (ofC a) (ofC b) (O k) := by
    by_cases h : toC (O k) = a
    · exact lineMeetsCircle_of_complex (O k) 0 (by simp [a, h])
    · have hb : b = toC (O k) := by simp [b, h]
      exact lineMeetsCircle_of_complex (O k) 1 (by simp [hb])
  rcases hO (ofC a) (ofC b) hAB i j k hi hj hk with h1 | h2 | h3
  · exact hij h1
  · exact hki.symm h2
  · exact hkj.symm h3

private lemma alt_ge_two {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {i j m : Fin n}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    2 ≤ |detC (toC (O j) - toC (O m)) (toC (O i) - toC (O m))| /
      ‖toC (O j) - toC (O m)‖ := by
  set u := toC (O j) - toC (O m)
  set v := toC (O i) - toC (O m)
  have hu : u ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hjm)
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  by_contra hlt
  push Not at hlt
  set d := detC u v / ‖u‖
  have hd : |d| / 2 < 1 := by
    have : |d| = |detC u v| / ‖u‖ := by
      simp [d, abs_div, abs_of_pos hu_norm]
    linarith
  set nvec : ℂ := Complex.I * u / (‖u‖ : ℂ)
  have hnvec_norm : ‖nvec‖ = 1 := by
    simp [nvec, div_self hu_norm.ne']
  set a : ℂ := toC (O m) + ((d / 2 : ℝ) : ℂ) * nvec
  set b : ℂ := a + u
  have hab : a ≠ b := by
    intro h
    apply hu
    linear_combination -h
  have hAB : ofC a ≠ ofC b := fun h => hab (ofC_inj h)
  have hm_meet : lineMeetsCircle (ofC a) (ofC b) (O m) := by
    refine lineMeetsCircle_of_complex (O m) 0 ?_
    have h1 : ((1 - (0 : ℝ) : ℝ) : ℂ) * a + ((0 : ℝ) : ℂ) * b - toC (O m) =
        ((d / 2 : ℝ) : ℂ) * nvec := by
      simp [a]
    rw [h1, norm_mul, Complex.norm_real, hnvec_norm, mul_one, Real.norm_eq_abs, abs_div, abs_two]
    exact hd.le
  have hj_meet : lineMeetsCircle (ofC a) (ofC b) (O j) := by
    refine lineMeetsCircle_of_complex (O j) 1 ?_
    have h1 : ((1 - (1 : ℝ) : ℝ) : ℂ) * a + ((1 : ℝ) : ℂ) * b - toC (O j) =
        ((d / 2 : ℝ) : ℂ) * nvec := by
      simp [a, b, u]; ring
    rw [h1, norm_mul, Complex.norm_real, hnvec_norm, mul_one, Real.norm_eq_abs, abs_div, abs_two]
    exact hd.le
  have hi_meet : lineMeetsCircle (ofC a) (ofC b) (O i) := by
    set c : ℝ := (u.re * v.re + u.im * v.im) / ‖u‖ ^ 2
    refine lineMeetsCircle_of_complex (O i) c ?_
    have hdecomp : (c : ℂ) * u + (d : ℂ) * nvec = v := by
      have hu2 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, nvec, Complex.div_ofReal_re, Complex.I_re, Complex.I_im]
        dsimp [c, d, detC]
        field_simp [hu_norm.ne']
        rw [← hu2]; ring
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero, nvec, Complex.div_ofReal_im, Complex.I_re, Complex.I_im]
        dsimp [c, d, detC]
        field_simp [hu_norm.ne']
        rw [← hu2]; ring
    have h1 : ((1 - c : ℝ) : ℂ) * a + (c : ℂ) * b - toC (O i) =
        -((d / 2 : ℝ) : ℂ) * nvec := by
      have h_lin : ((1 - c : ℝ) : ℂ) * a + (c : ℂ) * b = a + (c : ℂ) * u := by
        simp [b]; ring
      rw [h_lin]
      have hv_eq : toC (O i) = toC (O m) + v := by simp [v]
      rw [hv_eq, ← hdecomp]
      dsimp [a]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h1, norm_mul, norm_neg, Complex.norm_real, hnvec_norm, mul_one, Real.norm_eq_abs,
      abs_div, abs_two]
    exact hd.le
  rcases hO (ofC a) (ofC b) hAB i j m hi_meet hj_meet hm_meet with h1 | h2 | h3
  · exact hij h1
  · exact him h2
  · exact hjm h3

private lemma not_collinear {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {i j m : Fin n}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    detC (toC (O j) - toC (O m)) (toC (O i) - toC (O m)) ≠ 0 := by
  have h := alt_ge_two hn hO hij him hjm
  intro h0
  rw [h0, abs_zero, zero_div] at h
  linarith

private lemma two_div_dist_le_abs_sin {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {i j m : Fin n}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) :
    2 / dist (O i) (O m) ≤
      |Real.sin ((toC (O i) - toC (O m)).arg - (toC (O j) - toC (O m)).arg)| := by
  set u := toC (O j) - toC (O m)
  set v := toC (O i) - toC (O m)
  have hu : u ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hjm)
  have hv : v ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO him)
  have hu_norm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hdist : dist (O i) (O m) = ‖v‖ := by
    rw [← dist_toC, Complex.dist_eq]
  rw [hdist]
  have halt := alt_ge_two hn hO hij him hjm
  rw [detC_eq_norm_mul_sin] at halt
  have h1 : |‖u‖ * ‖v‖ * Real.sin (v.arg - u.arg)| / ‖u‖ =
      ‖v‖ * |Real.sin (v.arg - u.arg)| := by
    rw [abs_mul, abs_mul, abs_of_pos hu_norm, abs_of_pos hv_norm]
    field_simp [hu_norm.ne']
  rw [h1] at halt
  exact (div_le_iff₀ hv_norm).mpr (by linarith)

/-! ### Part 2: Elementary adjacent-gap inequality -/

private lemma sum_min_le_of_idx {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ)
    (t : Fin m) :
    a ⟨0, hm⟩ + a ⟨m - 1, Nat.sub_lt hm one_pos⟩ +
      ∑ j : Fin (m - 1), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) ≤
      (∑ j : Fin m, a j) + a t := by
  have hsplit :
      ∑ j : Fin (m - 1), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) ≤
      ∑ j : Fin (m - 1), if j.1 < t.1 then a ⟨j.1 + 1, by omega⟩ else a ⟨j.1, by omega⟩ := by
    apply Finset.sum_le_sum
    intro j _
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hid :
      a ⟨0, hm⟩ + a ⟨m - 1, Nat.sub_lt hm one_pos⟩ +
        ∑ j : Fin (m - 1), (if j.1 < t.1 then a ⟨j.1 + 1, by omega⟩ else a ⟨j.1, by omega⟩) =
        (∑ j : Fin m, a j) + a t := by
    clear hsplit
    have h1 :
        a ⟨0, hm⟩ + ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => j.1 < t.1),
          a ⟨j.1 + 1, by omega⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 ≤ t.1), a k := by
      have hsub : Finset.univ.filter (fun k : Fin m => k.1 ≤ t.1) =
          insert ⟨0, hm⟩ ((Finset.univ.filter (fun j : Fin (m - 1) => j.1 < t.1)).image
            (fun j => (⟨j.1 + 1, by omega⟩ : Fin m))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Fin.ext_iff]
        constructor
        · intro hk
          by_cases hk0 : k.1 = 0
          · left; exact hk0
          · right
            refine ⟨⟨k.1 - 1, Nat.sub_lt_sub_right (Nat.one_le_iff_ne_zero.mpr hk0) k.isLt⟩, ?_, ?_⟩
            · dsimp; omega
            · dsimp; omega
        · rintro (hk0 | ⟨j, hj, hjk⟩)
          · omega
          · omega
      rw [hsub, Finset.sum_insert]
      · congr 1
        rw [Finset.sum_image]
        intro j1 _ j2 _ h
        ext
        have := congr_arg Fin.val h
        dsimp at this
        omega
      · simp
    have h2 :
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => ¬ j.1 < t.1),
          a ⟨j.1, by omega⟩) + a ⟨m - 1, Nat.sub_lt hm one_pos⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => t.1 ≤ k.1), a k := by
      have hsub : Finset.univ.filter (fun k : Fin m => t.1 ≤ k.1) =
          insert ⟨m - 1, Nat.sub_lt hm one_pos⟩
            ((Finset.univ.filter (fun j : Fin (m - 1) => ¬ j.1 < t.1)).image
              (fun j => (⟨j.1, by omega⟩ : Fin m))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_image, Fin.ext_iff, not_lt]
        constructor
        · intro hk
          by_cases hkm : k.1 = m - 1
          · left; exact hkm
          · right
            refine ⟨⟨k.1, by omega⟩, hk, rfl⟩
        · rintro (hkm | ⟨j, hj, hjk⟩)
          · omega
          · omega
      rw [hsub, Finset.sum_insert, add_comm]
      · congr 1
        rw [Finset.sum_image]
        intro j1 _ j2 _ h
        ext
        have := congr_arg Fin.val h
        dsimp at this
        exact this
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, not_exists, not_and]
        intro j _ h
        omega
    have hsum_ite :
        ∑ j : Fin (m - 1), (if j.1 < t.1 then a ⟨j.1 + 1, by omega⟩ else a ⟨j.1, by omega⟩) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => j.1 < t.1),
          a ⟨j.1 + 1, by omega⟩) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => ¬ j.1 < t.1),
          a ⟨j.1, by omega⟩) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m - 1) => j.1 < t.1)]
      congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj
      · rw [Finset.mem_filter] at hj; simp [hj.2]
      · rw [Finset.mem_filter] at hj; simp [hj.2]
    have h3 :
        (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 ≤ t.1), a k) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin m => t.1 ≤ k.1), a k) =
        (∑ k : Fin m, a k) + a t := by
      have hunion :
          Finset.univ.filter (fun k : Fin m => k.1 ≤ t.1) ∪
          Finset.univ.filter (fun k : Fin m => t.1 ≤ k.1) = Finset.univ := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact le_total k.1 t.1
      have hinter :
          Finset.univ.filter (fun k : Fin m => k.1 ≤ t.1) ∩
          Finset.univ.filter (fun k : Fin m => t.1 ≤ k.1) = {t} := by
        ext k; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_singleton]
    linarith [h1, h2, hsum_ite, h3]
  linarith [hsplit, hid]

private lemma sum_min_le {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℝ) :
    a ⟨0, hm⟩ + a ⟨m - 1, Nat.sub_lt hm one_pos⟩ +
      ∑ j : Fin (m - 1), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) ≤
      ((m + 1 : ℝ) / m) * (∑ j : Fin m, a j) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ a hne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hat : (m : ℝ) * a t ≤ ∑ j : Fin m, a j := by
    calc (m : ℝ) * a t = ∑ _j : Fin m, a t := by simp
      _ ≤ ∑ j : Fin m, a j := Finset.sum_le_sum (fun j _ => ht j (Finset.mem_univ j))
  have hat' : a t ≤ (∑ j : Fin m, a j) / m := (le_div_iff₀ hm_pos).mpr (by linarith)
  have hbase := sum_min_le_of_idx hm a t
  have hcalc : (∑ j : Fin m, a j) + (∑ j : Fin m, a j) / m =
      ((m + 1 : ℝ) / m) * (∑ j : Fin m, a j) := by
    field_simp [hm_pos.ne']
  linarith

/-! ### Part 3: Sorted-angles lemma -/

private lemma sum_two_div_dist_le_of_angles {n : ℕ} (hn : 3 ≤ n)
    (O : Fin n → Plane) (b : Fin n) (θ : Fin n → ℝ) (U : ℝ)
    (h_inj : ∀ i ∈ Finset.univ.erase b, ∀ j ∈ Finset.univ.erase b, i ≠ j → θ i ≠ θ j)
    (h_range : ∀ i ∈ Finset.univ.erase b, 0 ≤ θ i ∧ θ i ≤ U)
    (h_sin : ∀ i ∈ Finset.univ.erase b, ∀ j ∈ Finset.univ.erase b, i ≠ j →
      2 / dist (O i) (O b) ≤ |Real.sin (θ j - θ i)|) :
    ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
      ((n : ℝ) - 1) / ((n : ℝ) - 2) * U := by
  set S := Finset.univ.erase b
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
  set T := S.image θ
  have hT_card : T.card = n - 1 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy hxy =>
      by_contra (fun hne => h_inj x hx y hy hne hxy)), hS_card]
  let emb : Fin (n - 1) ↪o ℝ := T.orderEmbOfFin hT_card
  have hp_ex : ∀ k : Fin (n - 1), ∃ i ∈ S, θ i = emb k := by
    intro k
    have hk : emb k ∈ T := Finset.orderEmbOfFin_mem T hT_card k
    exact Finset.mem_image.mp hk
  let p : Fin (n - 1) → Fin n := fun k => Classical.choose (hp_ex k)
  have hp_mem : ∀ k, p k ∈ S := fun k => (Classical.choose_spec (hp_ex k)).1
  have hp_θ : ∀ k, θ (p k) = emb k := fun k => (Classical.choose_spec (hp_ex k)).2
  have hp_inj : Function.Injective p := by
    intro k1 k2 h
    have h1 : emb k1 = emb k2 := by rw [← hp_θ k1, ← hp_θ k2, h]
    exact emb.injective h1
  have hsum_eq : ∑ i ∈ S, 2 / dist (O i) (O b) =
      ∑ k : Fin (n - 1), 2 / dist (O (p k)) (O b) := by
    have himg : Finset.univ.image p = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro i hi
        rw [Finset.mem_image] at hi
        rcases hi with ⟨k, _, rfl⟩
        exact hp_mem k
      · rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin, hS_card]
    rw [← himg, Finset.sum_image (fun x _ y _ h => hp_inj h)]
  rw [hsum_eq]
  set φ : Fin (n - 1) → ℝ := fun k => emb k
  have hφ_mono : ∀ k₁ k₂ : Fin (n - 1), k₁ < k₂ → φ k₁ < φ k₂ :=
    fun k₁ k₂ hk => emb.strictMono hk
  let a : Fin (n - 2) → ℝ := fun j =>
    φ ⟨j.1 + 1, by omega⟩ - φ ⟨j.1, by omega⟩
  have h_adj : ∀ k : Fin (n - 1), ∀ k' : Fin (n - 1), k ≠ k' →
      2 / dist (O (p k)) (O b) ≤ |φ k' - φ k| := by
    intro k k' hkk'
    have hpk_ne : p k ≠ p k' := fun h => hkk' (hp_inj h)
    have h1 := h_sin (p k) (hp_mem k) (p k') (hp_mem k') hpk_ne
    rw [hp_θ k, hp_θ k'] at h1
    exact le_trans h1 Real.abs_sin_le_abs
  have h_f0 : 2 / dist (O (p ⟨0, by omega⟩)) (O b) ≤ a ⟨0, by omega⟩ := by
    have h := h_adj ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have hlt : φ ⟨0, by omega⟩ < φ ⟨1, by omega⟩ := hφ_mono _ _ (by simp [Fin.lt_def])
    dsimp [a]
    rwa [abs_of_pos (sub_pos.mpr hlt)] at h
  have h_flast : 2 / dist (O (p ⟨n - 2, by omega⟩)) (O b) ≤ a ⟨n - 3, by omega⟩ := by
    have h := h_adj ⟨n - 2, by omega⟩ ⟨n - 3, by omega⟩ (by simp [Fin.ext_iff]; omega)
    have hlt : φ ⟨n - 3, by omega⟩ < φ ⟨n - 2, by omega⟩ :=
      hφ_mono _ _ (by simp [Fin.lt_def]; omega)
    dsimp [a]
    have habs : |φ ⟨n - 3, by omega⟩ - φ ⟨n - 2, by omega⟩| =
        φ ⟨n - 3 + 1, by omega⟩ - φ ⟨n - 3, by omega⟩ := by
      have heq : (⟨n - 3 + 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    linarith [h, habs]
  have h_fmid : ∀ j : Fin (n - 3),
      2 / dist (O (p ⟨j.1 + 1, by omega⟩)) (O b) ≤
        min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) := by
    intro j
    apply le_min
    · have h := h_adj ⟨j.1 + 1, by omega⟩ ⟨j.1, by omega⟩ (by simp [Fin.ext_iff])
      have hlt : φ ⟨j.1, by omega⟩ < φ ⟨j.1 + 1, by omega⟩ :=
        hφ_mono _ _ (by simp [Fin.lt_def])
      dsimp [a]
      rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at h
    · have h := h_adj ⟨j.1 + 1, by omega⟩ ⟨j.1 + 2, by omega⟩ (by simp [Fin.ext_iff])
      have hlt : φ ⟨j.1 + 1, by omega⟩ < φ ⟨j.1 + 2, by omega⟩ :=
        hφ_mono _ _ (by simp [Fin.lt_def])
      dsimp [a]
      have heq : (⟨j.1 + 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨j.1 + 2, by omega⟩ := rfl
      rw [heq]
      rwa [abs_of_pos (sub_pos.mpr hlt)] at h
  -- Rewrite ∑ k : Fin (n - 1) into first + last + middle (Fin (n - 3))
  have h_decomp_sum : ∀ f : Fin (n - 1) → ℝ,
      ∑ k : Fin (n - 1), f k =
        f ⟨0, by omega⟩ + f ⟨n - 2, by omega⟩ +
          ∑ j : Fin (n - 3), f ⟨j.1 + 1, by omega⟩ := by
    intro f
    have hsplit1 : Finset.univ =
        insert (⟨0, by omega⟩ : Fin (n - 1))
          (insert (⟨n - 2, by omega⟩ : Fin (n - 1))
            (Finset.univ.image (fun j : Fin (n - 3) => (⟨j.1 + 1, by omega⟩ : Fin (n - 1))))) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, Fin.ext_iff,
        true_iff]
      by_cases hk0 : k.1 = 0
      · left; exact hk0
      · by_cases hkl : k.1 = n - 2
        · right; left; exact hkl
        · right; right
          refine ⟨⟨k.1 - 1, by omega⟩, by dsimp; omega⟩
    rw [hsplit1, Finset.sum_insert, Finset.sum_insert, Finset.sum_image]
    · ring
    · intro j1 _ j2 _ h; ext; have := congr_arg Fin.val h; dsimp at this; omega
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff, not_exists]
      intro j h; omega
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
        not_or, not_exists]
      refine ⟨by omega, fun j h => by omega⟩
  rw [h_decomp_sum (fun k => 2 / dist (O (p k)) (O b))]
  have h_mid_sum :
      ∑ j : Fin (n - 3), 2 / dist (O (p ⟨j.1 + 1, by omega⟩)) (O b) ≤
        ∑ j : Fin (n - 3), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) :=
    Finset.sum_le_sum (fun j _ => h_fmid j)
  have h_n3 : (n - 2) - 1 = n - 3 := by omega
  have h_min_ineq := sum_min_le (m := n - 2) (by omega) a
  have h_a0 : a ⟨0, by omega⟩ = a ⟨0, by omega⟩ := rfl
  have h_alast : a ⟨n - 3, by omega⟩ = a ⟨(n - 2) - 1, by omega⟩ := rfl
  have h_sum_min_eq :
      ∑ j : Fin ((n - 2) - 1), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) =
        ∑ j : Fin (n - 3), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) := by
    refine Finset.sum_nbij' (fun j => ⟨j.1, by omega⟩) (fun j => ⟨j.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  -- Telescope ∑ j : Fin (n - 2), a j = φ ⟨n - 2, _⟩ - φ ⟨0, _⟩
  have h_tele : ∑ j : Fin (n - 2), a j =
      φ ⟨n - 2, by omega⟩ - φ ⟨0, by omega⟩ := by
    let ψ : ℕ → ℝ := fun k => if hk : k < n - 1 then φ ⟨k, hk⟩ else 0
    have ha_eq : ∀ j : Fin (n - 2), a j = ψ (j.1 + 1) - ψ j.1 := by
      intro j
      have h1 : j.1 + 1 < n - 1 := by omega
      have h0 : j.1 < n - 1 := by omega
      simp only [a, ψ, h1, h0, ↓reduceDIte]
    simp_rw [ha_eq]
    rw [Fin.sum_univ_eq_sum_range (fun j => ψ (j + 1) - ψ j), Finset.sum_range_sub]
    have hn2 : n - 2 < n - 1 := by omega
    have h0 : 0 < n - 1 := by omega
    simp only [ψ, hn2, h0, ↓reduceDIte]
  have h_bound_range : φ ⟨n - 2, by omega⟩ - φ ⟨0, by omega⟩ ≤ U := by
    have h0 := (h_range (p ⟨0, by omega⟩) (hp_mem _)).1
    have hlast := (h_range (p ⟨n - 2, by omega⟩) (hp_mem _)).2
    rw [hp_θ] at h0 hlast
    linarith
  have h_coeff : (((n - 2 : ℕ) : ℝ) + 1) / ((n - 2 : ℕ) : ℝ) =
      ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
    have hn2 : (2 : ℕ) ≤ n := by omega
    rw [Nat.cast_sub hn2]
    push_cast
    ring
  have h_coeff_nonneg : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  calc 2 / dist (O (p ⟨0, by omega⟩)) (O b) +
        2 / dist (O (p ⟨n - 2, by omega⟩)) (O b) +
        ∑ j : Fin (n - 3), 2 / dist (O (p ⟨j.1 + 1, by omega⟩)) (O b)
      ≤ a ⟨0, by omega⟩ + a ⟨(n - 2) - 1, by omega⟩ +
          ∑ j : Fin ((n - 2) - 1), min (a ⟨j.1, by omega⟩) (a ⟨j.1 + 1, by omega⟩) := by
        linarith [h_f0, h_flast, h_mid_sum, h_alast, h_sum_min_eq]
    _ ≤ (((n - 2 : ℕ) : ℝ) + 1) / ((n - 2 : ℕ) : ℝ) * ∑ j : Fin (n - 2), a j := h_min_ineq
    _ = ((n : ℝ) - 1) / ((n : ℝ) - 2) * (φ ⟨n - 2, by omega⟩ - φ ⟨0, by omega⟩) := by
        rw [h_coeff, h_tele]
    _ ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) * U :=
        mul_le_mul_of_nonneg_left h_bound_range h_coeff_nonneg

/-! ### Part 4: Line-angle map and Claim 2 (any center) -/

private noncomputable def lineAngle (z : ℂ) : ℝ :=
  if 0 ≤ z.arg ∧ z.arg < Real.pi then z.arg
  else if z.arg = Real.pi then 0
  else z.arg + Real.pi

private lemma lineAngle_mem_Ico (z : ℂ) :
    0 ≤ lineAngle z ∧ lineAngle z < Real.pi := by
  dsimp [lineAngle]
  split_ifs with h1 h2
  · exact h1
  · exact ⟨le_refl 0, Real.pi_pos⟩
  · have hrange := Complex.arg_mem_Ioc z
    have hlt : z.arg < 0 := by
      by_contra hge
      push Not at hge
      have hle : z.arg ≤ Real.pi := hrange.2
      rcases eq_or_lt_of_le hle with heq | hlt'
      · exact h2 heq
      · exact h1 ⟨hge, hlt'⟩
    constructor
    · linarith [hrange.1]
    · linarith

private lemma lineAngle_sin_eq_abs_sin (u v : ℂ) :
    |Real.sin (lineAngle v - lineAngle u)| = |Real.sin (v.arg - u.arg)| := by
  have hmod : ∀ z : ℂ, lineAngle z = z.arg ∨ lineAngle z = z.arg - Real.pi ∨
      lineAngle z = z.arg + Real.pi := by
    intro z
    dsimp [lineAngle]
    split_ifs with h1 h2
    · left; rfl
    · right; left; rw [h2]; ring
    · right; right; rfl
  rcases hmod u with hu | hu | hu <;> rcases hmod v with hv | hv | hv
  · rw [hu, hv]
  · rw [hu, hv, show v.arg - Real.pi - u.arg = (v.arg - u.arg) - Real.pi by ring,
      Real.sin_sub_pi, abs_neg]
  · rw [hu, hv, show v.arg + Real.pi - u.arg = (v.arg - u.arg) + Real.pi by ring,
      Real.sin_add_pi, abs_neg]
  · rw [hu, hv, show v.arg - (u.arg - Real.pi) = (v.arg - u.arg) + Real.pi by ring,
      Real.sin_add_pi, abs_neg]
  · rw [hu, hv, show v.arg - Real.pi - (u.arg - Real.pi) = v.arg - u.arg by ring]
  · rw [hu, hv, show v.arg + Real.pi - (u.arg - Real.pi) = (v.arg - u.arg) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  · rw [hu, hv, show v.arg - (u.arg + Real.pi) = (v.arg - u.arg) - Real.pi by ring,
      Real.sin_sub_pi, abs_neg]
  · rw [hu, hv, show v.arg - Real.pi - (u.arg + Real.pi) = (v.arg - u.arg) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi]
  · rw [hu, hv, show v.arg + Real.pi - (u.arg + Real.pi) = v.arg - u.arg by ring]

private lemma lineAngle_inj_of_det_ne_zero {u v : ℂ} (hdet : detC u v ≠ 0) :
    lineAngle u ≠ lineAngle v := by
  intro heq
  have h1 := lineAngle_sin_eq_abs_sin u v
  rw [heq, sub_self, Real.sin_zero, abs_zero] at h1
  have h2 : Real.sin (v.arg - u.arg) = 0 := by
    symm at h1
    exact abs_eq_zero.mp h1
  rw [detC_eq_norm_mul_sin, h2, mul_zero] at hdet
  exact hdet rfl

private lemma claim2_any_center {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) (b : Fin n) :
    ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
      ((n : ℝ) - 1) / ((n : ℝ) - 2) * Real.pi := by
  let θ : Fin n → ℝ := fun i => lineAngle (toC (O i) - toC (O b))
  refine sum_two_div_dist_le_of_angles hn O b θ Real.pi ?_ ?_ ?_
  · intro i hi j hj hij
    rw [Finset.mem_erase] at hi hj
    exact lineAngle_inj_of_det_ne_zero (not_collinear hn hO hij.symm hj.1 hi.1)
  · intro i _
    have hm := lineAngle_mem_Ico (toC (O i) - toC (O b))
    exact ⟨hm.1, hm.2.le⟩
  · intro i hi j hj hij
    rw [Finset.mem_erase] at hi hj
    have h1 := two_div_dist_le_abs_sin hn hO hij hi.1 hj.1
    rw [← lineAngle_sin_eq_abs_sin] at h1
    have h2 : |Real.sin (lineAngle (toC (O i) - toC (O b)) - lineAngle (toC (O j) - toC (O b)))| =
        |Real.sin (θ j - θ i)| := by
      dsimp [θ]
      rw [show lineAngle (toC (O i) - toC (O b)) - lineAngle (toC (O j) - toC (O b)) =
        -(lineAngle (toC (O j) - toC (O b)) - lineAngle (toC (O i) - toC (O b))) by ring,
        Real.sin_neg, abs_neg]
    linarith

/-! ### Part 5: Convex hull (angle-wrapped edge/vertex structure, Claim 1, and main) -/

private def isHullEdge {n : ℕ} (O : Fin n → Plane) (p q : Fin n) : Prop :=
  p ≠ q ∧ ∀ r : Fin n, 0 ≤ detC (toC (O q) - toC (O p)) (toC (O r) - toC (O p))

private lemma detC_rot_pos_of_noncollinear {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {p q : Fin n} (hpq : p ≠ q)
    (hedge : isHullEdge O p q) {r : Fin n} (hrp : r ≠ p) (hrq : r ≠ q) :
    0 < detC (toC (O q) - toC (O p)) (toC (O r) - toC (O p)) := by
  have h0 := hedge.2 r
  have hne : detC (toC (O q) - toC (O p)) (toC (O r) - toC (O p)) ≠ 0 :=
    not_collinear hn hO hrq hrp hpq.symm
  exact lt_of_le_of_ne h0 hne.symm

private lemma detC_div_pos_iff {u v : ℂ} (hu : u ≠ 0) :
    0 ≤ detC u v ↔ 0 ≤ (v / u).im := by
  rw [detC_eq_im_div]
  have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  constructor
  · intro h; exact div_nonneg h hsq.le
  · intro h
    by_contra hlt
    push Not at hlt
    have : detC u v / ‖u‖ ^ 2 < 0 := div_neg_of_neg_of_pos hlt hsq
    linarith

private lemma detC_div_pos_strict_iff {u v : ℂ} (hu : u ≠ 0) :
    0 < detC u v ↔ 0 < (v / u).im := by
  rw [detC_eq_im_div]
  have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  exact ⟨fun h => div_pos h hsq, fun h => by
    by_contra hle; push Not at hle
    have : detC u v / ‖u‖ ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hsq.le
    linarith⟩

private lemma detC_of_arg_lt {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.im) (hz₂ : 0 < z₂.im) :
    0 ≤ detC z₁ z₂ ↔ z₁.arg ≤ z₂.arg := by
  rw [detC_eq_norm_mul_sin]
  have hn₁ : 0 < ‖z₁‖ := norm_pos_iff.mpr (fun h => by simp [h] at hz₁)
  have hn₂ : 0 < ‖z₂‖ := norm_pos_iff.mpr (fun h => by simp [h] at hz₂)
  have ha₁ : 0 < z₁.arg ∧ z₁.arg < Real.pi := by
    have h := Complex.arg_mem_Ioc z₁
    have h0 : 0 < z₁.arg := by
      by_contra hle; push Not at hle
      have : z₁.im ≤ 0 := by
        have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [h.1])
        have him : z₁.im = ‖z₁‖ * Real.sin z₁.arg := by
          conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I z₁]
          simp
        rw [him]
        exact mul_nonpos_of_nonneg_of_nonpos hn₁.le hsin
      linarith
    have hpi : z₁.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz₁.ne')
    exact ⟨h0, hpi⟩
  have ha₂ : 0 < z₂.arg ∧ z₂.arg < Real.pi := by
    have h := Complex.arg_mem_Ioc z₂
    have h0 : 0 < z₂.arg := by
      by_contra hle; push Not at hle
      have : z₂.im ≤ 0 := by
        have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [h.1])
        have him : z₂.im = ‖z₂‖ * Real.sin z₂.arg := by
          conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I z₂]
          simp
        rw [him]
        exact mul_nonpos_of_nonneg_of_nonpos hn₂.le hsin
      linarith
    have hpi : z₂.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz₂.ne')
    exact ⟨h0, hpi⟩
  have hprod : 0 < ‖z₁‖ * ‖z₂‖ := mul_pos hn₁ hn₂
  constructor
  · intro h
    have hsin : 0 ≤ Real.sin (z₂.arg - z₁.arg) := by
      by_contra hlt; push Not at hlt
      have : ‖z₁‖ * ‖z₂‖ * Real.sin (z₂.arg - z₁.arg) < 0 :=
        mul_neg_of_pos_of_neg hprod hlt
      linarith
    by_contra hgt; push Not at hgt
    have hneg : z₂.arg - z₁.arg < 0 := by linarith
    have hgtpi : -Real.pi ≤ z₂.arg - z₁.arg := by linarith [ha₁.2, ha₂.1]
    have hsin_neg : Real.sin (z₂.arg - z₁.arg) < 0 := by
      have hpos : 0 < z₁.arg - z₂.arg := by linarith
      have hltpi : z₁.arg - z₂.arg < Real.pi := by linarith [ha₁.2, ha₂.1]
      have := Real.sin_pos_of_pos_of_lt_pi hpos hltpi
      rw [show z₂.arg - z₁.arg = -(z₁.arg - z₂.arg) by ring, Real.sin_neg]
      linarith
    linarith
  · intro h
    have hnn : 0 ≤ z₂.arg - z₁.arg := by linarith
    have hlepi : z₂.arg - z₁.arg ≤ Real.pi := by linarith [ha₁.1, ha₂.2]
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hnn hlepi
    exact mul_nonneg hprod.le hsin

private lemma hull_next_edge {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {p q : Fin n} (hedge : isHullEdge O p q) :
    ∃ r : Fin n, isHullEdge O q r ∧ r ≠ p ∧
      ∀ s : Fin n, s ≠ q →
        ((toC (O r) - toC (O q)) / (toC (O q) - toC (O p))).arg ≤
          ((toC (O s) - toC (O q)) / (toC (O q) - toC (O p))).arg := by
  set u := toC (O q) - toC (O p)
  have hu : u ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hedge.1.symm)
  set S := Finset.univ.erase q
  have hS_ne : S.Nonempty := by
    have hlt : 1 < Fintype.card (Fin n) := by simp; omega
    have hc : ({q} : Finset (Fin n)).card < Fintype.card (Fin n) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨x, Finset.mem_erase.mpr ⟨by simpa using hx.2, Finset.mem_univ _⟩⟩
  let f : Fin n → ℝ := fun s => ((toC (O s) - toC (O q)) / u).arg
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image S f hS_ne
  have hrq : r ≠ q := (Finset.mem_erase.mp hr_mem).1
  have hrp : r ≠ p := by
    intro hrp_eq
    -- If r = p, then f p = π, but any third point s has f s < π, contradiction!
    have hs_ex : ∃ s : Fin n, s ≠ p ∧ s ≠ q := by
      have hc : ({p, q} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        have := Finset.card_le_two (a := p) (b := q)
        simp only [Fintype.card_fin]
        omega
      obtain ⟨s, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hs2 := hs.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs2
      exact ⟨s, hs2.1, hs2.2⟩
    obtain ⟨s, hsp, hsq⟩ := hs_ex
    have hs_mem : s ∈ S := Finset.mem_erase.mpr ⟨hsq, Finset.mem_univ _⟩
    have hmin_s := hr_min s hs_mem
    have hfp : f p = Real.pi := by
      have hdiv : (toC (O p) - toC (O q)) / u = -1 := by
        dsimp [u]
        have : toC (O p) - toC (O q) = -(toC (O q) - toC (O p)) := by ring
        rw [this, neg_div, div_self hu]
      dsimp [f]
      rw [hdiv, Complex.arg_neg_one]
    have hpos_det : 0 < detC u (toC (O s) - toC (O p)) :=
      detC_rot_pos_of_noncollinear hn hO hedge.1 hedge hsp hsq
    have heq_det : detC u (toC (O s) - toC (O q)) = detC u (toC (O s) - toC (O p)) := by
      have : toC (O s) - toC (O q) = (toC (O s) - toC (O p)) - u := by dsimp [u]; ring
      rw [this, detC_sub_right, detC_self, sub_zero]
    have him_pos : 0 < ((toC (O s) - toC (O q)) / u).im :=
      (detC_div_pos_strict_iff hu).mp (by rw [heq_det]; exact hpos_det)
    have hfs_lt : f s < Real.pi :=
      Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
    rw [hrp_eq, hfp] at hmin_s
    linarith
  refine ⟨r, ⟨hrq.symm, ?_⟩, hrp, fun s hsq => hr_min s (Finset.mem_erase.mpr ⟨hsq, Finset.mem_univ _⟩)⟩
  intro s
  by_cases hsq : s = q
  · rw [hsq, sub_self]; simp [detC]
  · by_cases hsp : s = p
    · rw [hsp]
      have hpos_det : 0 < detC u (toC (O r) - toC (O p)) :=
        detC_rot_pos_of_noncollinear hn hO hedge.1 hedge hrp hrq
      have heq_det : detC (toC (O r) - toC (O q)) (toC (O p) - toC (O q)) =
          detC u (toC (O r) - toC (O p)) := by
        simp only [detC, u, Complex.sub_re, Complex.sub_im]; ring
      rw [heq_det]
      exact hpos_det.le
    · have hr_im : 0 < ((toC (O r) - toC (O q)) / u).im := by
        refine (detC_div_pos_strict_iff hu).mp ?_
        have : detC u (toC (O r) - toC (O q)) = detC u (toC (O r) - toC (O p)) := by
          have : toC (O r) - toC (O q) = (toC (O r) - toC (O p)) - u := by dsimp [u]; ring
          rw [this, detC_sub_right, detC_self, sub_zero]
        rw [this]
        exact detC_rot_pos_of_noncollinear hn hO hedge.1 hedge hrp hrq
      have hs_im : 0 < ((toC (O s) - toC (O q)) / u).im := by
        refine (detC_div_pos_strict_iff hu).mp ?_
        have : detC u (toC (O s) - toC (O q)) = detC u (toC (O s) - toC (O p)) := by
          have : toC (O s) - toC (O q) = (toC (O s) - toC (O p)) - u := by dsimp [u]; ring
          rw [this, detC_sub_right, detC_self, sub_zero]
        rw [this]
        exact detC_rot_pos_of_noncollinear hn hO hedge.1 hedge hsp hsq
      have harg_le := hr_min s (Finset.mem_erase.mpr ⟨hsq, Finset.mem_univ _⟩)
      have hdet_div : 0 ≤ detC ((toC (O r) - toC (O q)) / u) ((toC (O s) - toC (O q)) / u) :=
        (detC_of_arg_lt hr_im hs_im).mpr harg_le
      -- Scale by ‖u‖^2: detC (a/u) (b/u) = detC a b / ‖u‖^2
      have hscale : detC ((toC (O r) - toC (O q)) / u) ((toC (O s) - toC (O q)) / u) =
          detC (toC (O r) - toC (O q)) (toC (O s) - toC (O q)) / ‖u‖ ^ 2 := by
        have hu2 : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hsq : Complex.normSq u = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
        simp only [detC, Complex.div_re, Complex.div_im, hsq]
        field_simp [(norm_pos_iff.mpr hu).ne']
        rw [← hu2]; ring
      rw [hscale] at hdet_div
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      by_contra hlt; push Not at hlt
      have : detC (toC (O r) - toC (O q)) (toC (O s) - toC (O q)) / ‖u‖ ^ 2 < 0 :=
        div_neg_of_neg_of_pos hlt hsq_pos
      linarith

private lemma hull_next_edge_unique {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {p q r₁ r₂ : Fin n}
    (_h1 : isHullEdge O p q) (h2 : isHullEdge O q r₁) (h3 : isHullEdge O q r₂) :
    r₁ = r₂ := by
  by_contra hne
  have h12 := h2.2 r₂
  have h21 := h3.2 r₁
  have hdet_eq : detC (toC (O r₂) - toC (O q)) (toC (O r₁) - toC (O q)) =
      -detC (toC (O r₁) - toC (O q)) (toC (O r₂) - toC (O q)) := detC_anticomm _ _
  have h0 : detC (toC (O r₁) - toC (O q)) (toC (O r₂) - toC (O q)) = 0 := by linarith
  exact not_collinear hn hO (Ne.symm hne) h3.1.symm h2.1.symm h0

private lemma hull_first_edge {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane} :
    ∃ p q : Fin n, isHullEdge O p q := by
  let lex : Fin n → ℝ × ℝ := fun i => ((toC (O i)).re, (toC (O i)).im)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  -- Pick p minimizing ((toC (O i)).im, (toC (O i)).re)
  let key : Fin n → ℝ × ℝ := fun i => ((toC (O i)).im, (toC (O i)).re)
  have h_ex_p : ∃ p : Fin n, ∀ s : Fin n,
      (toC (O p)).im ≤ (toC (O s)).im ∧
      ((toC (O p)).im = (toC (O s)).im → (toC (O p)).re ≤ (toC (O s)).re) := by
    let ims := Finset.univ.image (fun i : Fin n => (toC (O i)).im)
    have him_ne : ims.Nonempty := hne.image _
    obtain ⟨m_im, hm_mem, hm_min⟩ := Finset.exists_min_image ims id him_ne
    let S_im := Finset.univ.filter (fun i : Fin n => (toC (O i)).im = m_im)
    have hSim_ne : S_im.Nonempty := by
      rcases Finset.mem_image.mp hm_mem with ⟨i, _, hi⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image S_im (fun i => (toC (O i)).re) hSim_ne
    have hp_im : (toC (O p)).im = m_im := (Finset.mem_filter.mp hp_mem).2
    refine ⟨p, fun s => ⟨?_, fun heq => ?_⟩⟩
    · rw [hp_im]
      exact hm_min _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))
    · exact hp_min s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← heq, hp_im]⟩)
  obtain ⟨p, hp⟩ := h_ex_p
  set S := Finset.univ.erase p
  have hS_ne : S.Nonempty := by
    have hc : ({p} : Finset (Fin n)).card < Fintype.card (Fin n) := by simp; omega
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨x, Finset.mem_erase.mpr ⟨by simpa using hx.2, Finset.mem_univ _⟩⟩
  let f : Fin n → ℝ := fun s => (toC (O s) - toC (O p)).arg
  obtain ⟨q, hq_mem, hq_min⟩ := Finset.exists_min_image S f hS_ne
  have hqp : q ≠ p := (Finset.mem_erase.mp hq_mem).1
  refine ⟨p, q, hqp.symm, fun s => ?_⟩
  by_cases hsp : s = p
  · rw [hsp, sub_self]; simp [detC]
  · have hs_mem : s ∈ S := Finset.mem_erase.mpr ⟨hsp, Finset.mem_univ _⟩
    have hq_im_nn : 0 ≤ (toC (O q) - toC (O p)).im := by
      simp only [Complex.sub_im]; linarith [(hp q).1]
    have hs_im_nn : 0 ≤ (toC (O s) - toC (O p)).im := by
      simp only [Complex.sub_im]; linarith [(hp s).1]
    have hq_arg_nn : 0 ≤ f q := Complex.arg_nonneg_iff.mpr hq_im_nn
    have hs_arg_nn : 0 ≤ f s := Complex.arg_nonneg_iff.mpr hs_im_nn
    have hq_arg_lt : f q < Real.pi := by
      apply Complex.arg_lt_pi_iff.mpr
      by_cases hq_im_eq : (toC (O q) - toC (O p)).im = 0
      · left
        simp only [Complex.sub_im, sub_eq_zero] at hq_im_eq
        simp only [Complex.sub_re]
        linarith [(hp q).2 hq_im_eq.symm]
      · right; exact hq_im_eq
    have hs_arg_lt : f s < Real.pi := by
      apply Complex.arg_lt_pi_iff.mpr
      by_cases hs_im_eq : (toC (O s) - toC (O p)).im = 0
      · left
        simp only [Complex.sub_im, sub_eq_zero] at hs_im_eq
        simp only [Complex.sub_re]
        linarith [(hp s).2 hs_im_eq.symm]
      · right; exact hs_im_eq
    have hle : f q ≤ f s := hq_min s hs_mem
    have hdiff_nn : 0 ≤ f s - f q := by linarith
    have hdiff_le : f s - f q ≤ Real.pi := by linarith
    rw [detC_eq_norm_mul_sin]
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.sin_nonneg_of_nonneg_of_le_pi hdiff_nn hdiff_le)

private lemma claim1_hull_vertex {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) {a b c : Fin n}
    (hab : isHullEdge O a b) (hbc : isHullEdge O b c) :
    ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
      ((n : ℝ) - 1) / ((n : ℝ) - 2) *
        (Real.pi - ((toC (O c) - toC (O b)) / (toC (O b) - toC (O a))).arg) := by
  -- Use θ(i) = ((O_i - O_b) / (O_c - O_b)).arg
  -- Since b -> c is a hull edge, for all i ≠ b, 0 ≤ detC (O_c - O_b) (O_i - O_b),
  -- and for i ≠ b, c, 0 < detC, so 0 < ((O_i - O_b)/(O_c - O_b)).im, hence 0 < θ(i) < π.
  -- Moreover, since a -> b is a hull edge, for all i ≠ a, b, 0 ≤ detC (O_b - O_a) (O_i - O_b).
  set w := toC (O c) - toC (O b)
  set u := toC (O b) - toC (O a)
  have hw : w ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hbc.1.symm)
  have hu : u ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hab.1.symm)
  have hac : a ≠ c := by
    intro h
    subst h
    have hc_ex : ∃ s : Fin n, s ≠ a ∧ s ≠ b := by
      have hc : ({a, b} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        have := Finset.card_le_two (a := a) (b := b)
        simp only [Fintype.card_fin]; omega
      obtain ⟨s, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hs2 := hs.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs2
      exact ⟨s, hs2.1, hs2.2⟩
    obtain ⟨s, hsa, hsb⟩ := hc_ex
    have h1 := detC_rot_pos_of_noncollinear hn hO hab.1 hab hsa hsb
    have h2 := detC_rot_pos_of_noncollinear hn hO hbc.1 hbc hsb hsa
    have hdet : detC (toC (O a) - toC (O b)) (toC (O s) - toC (O b)) =
        -detC u (toC (O s) - toC (O a)) := by
      simp only [detC, u, Complex.sub_re, Complex.sub_im]; ring
    linarith
  set α := Real.pi - (w / u).arg
  let θ : Fin n → ℝ := fun i => ((toC (O i) - toC (O b)) / w).arg
  have hθ_range : ∀ i ∈ Finset.univ.erase b, 0 ≤ θ i ∧ θ i ≤ α := by
    intro i hi
    rw [Finset.mem_erase] at hi
    by_cases hic : i = c
    · rw [hic]
      have hdiv : (toC (O c) - toC (O b)) / w = 1 := div_self hw
      have hθc : θ c = 0 := by dsimp [θ]; rw [hdiv, Complex.arg_one]
      rw [hθc]
      refine ⟨le_refl 0, ?_⟩
      have := Complex.arg_mem_Ioc (w / u)
      linarith [this.2]
    · have him_pos : 0 < ((toC (O i) - toC (O b)) / w).im := by
        refine (detC_div_pos_strict_iff hw).mp ?_
        exact detC_rot_pos_of_noncollinear hn hO hbc.1 hbc hi.1 hic
      have hθ_nn : 0 ≤ θ i := Complex.arg_nonneg_iff.mpr him_pos.le
      have hθ_lt : θ i < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
      -- Upper bound: θ i ≤ α = π - (w / u).arg
      -- Notice (O_a - O_b) / w = -(u / w) = -(w / u)⁻¹.
      have h_a_im : 0 < ((toC (O a) - toC (O b)) / w).im := by
        refine (detC_div_pos_strict_iff hw).mp ?_
        exact detC_rot_pos_of_noncollinear hn hO hbc.1 hbc hab.1 hac
      have h_det_ai : 0 ≤ detC (toC (O i) - toC (O b)) (toC (O a) - toC (O b)) := by
        have h_ab_i := hab.2 i
        have heq : detC (toC (O i) - toC (O b)) (toC (O a) - toC (O b)) =
            detC u (toC (O i) - toC (O a)) := by
          simp only [detC, u, Complex.sub_re, Complex.sub_im]; ring
        rw [heq]; exact h_ab_i
      have h_div_det : 0 ≤ detC ((toC (O i) - toC (O b)) / w) ((toC (O a) - toC (O b)) / w) := by
        have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hsq : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
        have hsc : detC ((toC (O i) - toC (O b)) / w) ((toC (O a) - toC (O b)) / w) =
            detC (toC (O i) - toC (O b)) (toC (O a) - toC (O b)) / ‖w‖ ^ 2 := by
          simp only [detC, Complex.div_re, Complex.div_im, hsq]
          field_simp [(norm_pos_iff.mpr hw).ne']
          rw [← hw2]; ring
        rw [hsc]
        exact div_nonneg h_det_ai (sq_nonneg _)
      have hθ_le_a : θ i ≤ θ a := (detC_of_arg_lt him_pos h_a_im).mp h_div_det
      -- Compute θ a = π - (w / u).arg = α!
      -- Because (O_a - O_b) / w = -u / w = -(w / u)⁻¹.
      have hwu_im : 0 < (w / u).im := by
        refine (detC_div_pos_strict_iff hu).mp ?_
        have heq : detC u w = detC u (toC (O c) - toC (O a)) := by
          simp only [detC, u, w, Complex.sub_re, Complex.sub_im]; ring
        rw [heq]
        exact detC_rot_pos_of_noncollinear hn hO hab.1 hab hac.symm hbc.1.symm
      have hwu_arg : 0 < (w / u).arg ∧ (w / u).arg < Real.pi := by
        have h := Complex.arg_mem_Ioc (w / u)
        have h0 : 0 < (w / u).arg := by
          by_contra hle; push Not at hle
          have : (w / u).im ≤ 0 := by
            have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [h.1])
            have him : (w / u).im = ‖w / u‖ * Real.sin (w / u).arg := by
              conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I (w / u)]
              simp [Complex.sin_ofReal_re]
            rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin
          linarith
        exact ⟨h0, Complex.arg_lt_pi_iff.mpr (Or.inr hwu_im.ne')⟩
      have hθa_eq : θ a = α := by
        -- Use arg_neg_eq_arg_sub_pi_iff and arg_inv
        have h_eq : (toC (O a) - toC (O b)) / w = -((w / u)⁻¹) := by
          dsimp [u, w]
          field_simp [hu, hw]
          ring
        dsimp [θ]
        rw [h_eq]
        have him_inv : ((w / u)⁻¹).im < 0 := by
          rw [Complex.inv_im]
          have hns : 0 < Complex.normSq (w / u) :=
            Complex.normSq_pos.mpr (div_ne_zero hw hu)
          exact div_neg_of_neg_of_pos (neg_neg_of_pos hwu_im) hns
        have hneg_arg : (-((w / u)⁻¹)).arg = ((w / u)⁻¹).arg + Real.pi :=
          Complex.arg_neg_eq_arg_add_pi_iff.mpr (Or.inl him_inv)
        have hinv_arg : ((w / u)⁻¹).arg = -((w / u).arg) := by
          rw [Complex.arg_inv]
          simp [hwu_arg.2.ne]
        rw [hneg_arg, hinv_arg]
        dsimp [α]
        ring
      exact ⟨hθ_nn, hθ_le_a.trans hθa_eq.le⟩
  refine sum_two_div_dist_le_of_angles hn O b θ α ?_ hθ_range ?_
  · intro i hi j hj hij
    rw [Finset.mem_erase] at hi hj
    intro heq
    have hsin : |Real.sin (θ j - θ i)| = 0 := by rw [heq, sub_self, Real.sin_zero, abs_zero]
    have hdiv_arg : θ j - θ i = ((toC (O j) - toC (O b)) / w).arg -
        ((toC (O i) - toC (O b)) / w).arg := rfl
    have hdet : detC ((toC (O i) - toC (O b)) / w) ((toC (O j) - toC (O b)) / w) = 0 := by
      rw [detC_eq_norm_mul_sin, ← hdiv_arg, abs_eq_zero.mp hsin, mul_zero]
    have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hsq : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    have hsc : detC ((toC (O i) - toC (O b)) / w) ((toC (O j) - toC (O b)) / w) =
        detC (toC (O i) - toC (O b)) (toC (O j) - toC (O b)) / ‖w‖ ^ 2 := by
      simp only [detC, Complex.div_re, Complex.div_im, hsq]
      field_simp [(norm_pos_iff.mpr hw).ne']
      rw [← hw2]; ring
    rw [hsc, div_eq_zero_iff] at hdet
    rcases hdet with h0 | h0
    · exact not_collinear hn hO hij.symm hj.1 hi.1 h0
    · exact (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne' h0
  · intro i hi j hj hij
    rw [Finset.mem_erase] at hi hj
    have h1 := two_div_dist_le_abs_sin hn hO hij hi.1 hj.1
    have harg : |Real.sin ((toC (O i) - toC (O b)).arg - (toC (O j) - toC (O b)).arg)| =
        |Real.sin (θ j - θ i)| := by
      have hw_nz : w ≠ 0 := hw
      have hi_nz : toC (O i) - toC (O b) ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hi.1)
      have hj_nz : toC (O j) - toC (O b) ≠ 0 := sub_ne_zero.mpr (centers_inj hn hO hj.1)
      have hdet1 : detC (toC (O j) - toC (O b)) (toC (O i) - toC (O b)) =
          ‖toC (O j) - toC (O b)‖ * ‖toC (O i) - toC (O b)‖ *
            Real.sin ((toC (O i) - toC (O b)).arg - (toC (O j) - toC (O b)).arg) :=
        detC_eq_norm_mul_sin
      have hdet2 : detC ((toC (O j) - toC (O b)) / w) ((toC (O i) - toC (O b)) / w) =
          ‖(toC (O j) - toC (O b)) / w‖ * ‖(toC (O i) - toC (O b)) / w‖ *
            Real.sin (θ i - θ j) := detC_eq_norm_mul_sin
      have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsq : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
      have hsc : detC ((toC (O j) - toC (O b)) / w) ((toC (O i) - toC (O b)) / w) =
          detC (toC (O j) - toC (O b)) (toC (O i) - toC (O b)) / ‖w‖ ^ 2 := by
        simp only [detC, Complex.div_re, Complex.div_im, hsq]
        field_simp [(norm_pos_iff.mpr hw).ne']
        rw [← hw2]; ring
      rw [hsc, hdet1, norm_div, norm_div] at hdet2
      have hprod_pos : 0 < ‖toC (O j) - toC (O b)‖ * ‖toC (O i) - toC (O b)‖ / ‖w‖ ^ 2 := by
        positivity
      have hsin_eq : Real.sin ((toC (O i) - toC (O b)).arg - (toC (O j) - toC (O b)).arg) =
          Real.sin (θ i - θ j) := by
        have hmul : (‖toC (O j) - toC (O b)‖ * ‖toC (O i) - toC (O b)‖ / ‖w‖ ^ 2) *
            Real.sin ((toC (O i) - toC (O b)).arg - (toC (O j) - toC (O b)).arg) =
            (‖toC (O j) - toC (O b)‖ * ‖toC (O i) - toC (O b)‖ / ‖w‖ ^ 2) *
            Real.sin (θ i - θ j) := by
          have hmul_eq : ‖toC (O j) - toC (O b)‖ * ‖toC (O i) - toC (O b)‖ *
                Real.sin ((toC (O i) - toC (O b)).arg - (toC (O j) - toC (O b)).arg) / ‖w‖ ^ 2 =
              ‖toC (O j) - toC (O b)‖ / ‖w‖ * (‖toC (O i) - toC (O b)‖ / ‖w‖) *
                Real.sin (θ i - θ j) := hdet2
          linear_combination hmul_eq
        exact mul_left_cancel₀ hprod_pos.ne' hmul
      rw [hsin_eq, show θ i - θ j = -(θ j - θ i) by ring, Real.sin_neg, abs_neg]
    linarith

private noncomputable def hull_next_edge_ex {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) (p q : Fin n) (hedge : isHullEdge O p q) :
    {r : Fin n // isHullEdge O q r} := by
  classical
  have h := hull_next_edge hn hO hedge
  exact ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma arg_mul_eq_add_or_sub_two_pi {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ k : ℤ, (x * y).arg = x.arg + y.arg + (k : ℝ) * (2 * Real.pi) := by
  have hx_mem := Complex.arg_mem_Ioc x
  have hy_mem := Complex.arg_mem_Ioc y
  by_cases h1 : x.arg + y.arg ∈ Set.Ioc (-Real.pi) Real.pi
  · exact ⟨0, by rw [Complex.arg_mul hx hy h1]; simp⟩
  · by_cases h2 : Real.pi < x.arg + y.arg
    · have hmem : x.arg + y.arg - 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [hx_mem.1, hy_mem.1, hx_mem.2, hy_mem.2]
      have harg : (x * y).arg = x.arg + y.arg - 2 * Real.pi := by
        have hz : x * y = ((‖x * y‖ : ℂ)) *
            (Complex.cos ↑(x.arg + y.arg - 2 * Real.pi) +
             Complex.sin ↑(x.arg + y.arg - 2 * Real.pi) * Complex.I) := by
          have hx_eq := Complex.norm_mul_cos_add_sin_mul_I x
          have hy_eq := Complex.norm_mul_cos_add_sin_mul_I y
          have hcos : Complex.cos ↑(x.arg + y.arg - 2 * Real.pi) =
              Complex.cos ↑x.arg * Complex.cos ↑y.arg -
              Complex.sin ↑x.arg * Complex.sin ↑y.arg := by
            push_cast
            rw [Complex.cos_sub, Complex.cos_two_pi, Complex.sin_two_pi]
            simp [Complex.cos_add]
          have hsin : Complex.sin ↑(x.arg + y.arg - 2 * Real.pi) =
              Complex.sin ↑x.arg * Complex.cos ↑y.arg +
              Complex.cos ↑x.arg * Complex.sin ↑y.arg := by
            push_cast
            rw [Complex.sin_sub, Complex.cos_two_pi, Complex.sin_two_pi]
            simp [Complex.sin_add]
          rw [hcos, hsin]
          conv_lhs => rw [← hx_eq, ← hy_eq]
          rw [norm_mul, Complex.ofReal_mul]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hz]
        exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hx hy)) hmem
      exact ⟨-1, by rw [harg]; push_cast; ring⟩
    · push Not at h2
      have hlt : x.arg + y.arg ≤ -Real.pi := by
        by_contra hgt; push Not at hgt
        exact h1 ⟨hgt, h2⟩
      have hmem : x.arg + y.arg + 2 * Real.pi ∈ Set.Ioc (-Real.pi) Real.pi := by
        constructor <;> linarith [hx_mem.1, hy_mem.1, hx_mem.2, hy_mem.2]
      have harg : (x * y).arg = x.arg + y.arg + 2 * Real.pi := by
        have hz : x * y = ((‖x * y‖ : ℂ)) *
            (Complex.cos ↑(x.arg + y.arg + 2 * Real.pi) +
             Complex.sin ↑(x.arg + y.arg + 2 * Real.pi) * Complex.I) := by
          have hx_eq := Complex.norm_mul_cos_add_sin_mul_I x
          have hy_eq := Complex.norm_mul_cos_add_sin_mul_I y
          have hcos : Complex.cos ↑(x.arg + y.arg + 2 * Real.pi) =
              Complex.cos ↑x.arg * Complex.cos ↑y.arg -
              Complex.sin ↑x.arg * Complex.sin ↑y.arg := by
            push_cast
            rw [Complex.cos_add, Complex.cos_two_pi, Complex.sin_two_pi]
            simp [Complex.cos_add]
          have hsin : Complex.sin ↑(x.arg + y.arg + 2 * Real.pi) =
              Complex.sin ↑x.arg * Complex.cos ↑y.arg +
              Complex.cos ↑x.arg * Complex.sin ↑y.arg := by
            push_cast
            rw [Complex.sin_add, Complex.cos_two_pi, Complex.sin_two_pi]
            simp [Complex.sin_add]
          rw [hcos, hsin]
          conv_lhs => rw [← hx_eq, ← hy_eq]
          rw [norm_mul, Complex.ofReal_mul]
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [hz]
        exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.mpr (mul_ne_zero hx hy)) hmem
      exact ⟨1, by rw [harg]; push_cast; ring⟩

private lemma hull_cycle_sum {n : ℕ} (hn : 3 ≤ n) {O : Fin n → Plane}
    (hO : lineMeetsAtMostTwo n O) :
    ∃ (r : ℕ) (v : ℕ → Fin n), 3 ≤ r ∧ Function.Injective (fun k : Fin r => v k.1) ∧
      (∀ k : ℕ, isHullEdge O (v k) (v (k + 1))) ∧
      (∀ k : ℕ, v (k + r) = v k) ∧
      2 * Real.pi ≤ ∑ k : Fin r, ((toC (O (v (k.1 + 2))) - toC (O (v (k.1 + 1)))) /
        (toC (O (v (k.1 + 1))) - toC (O (v k.1)))).arg := by
  classical
  -- Step 1: Build the infinite sequence of hull edges by recursion
  obtain ⟨p₀, q₀, hpq₀⟩ := hull_first_edge hn (O := O)
  let Edge := Σ p q : Fin n, { _h : isHullEdge O p q // True }
  let step : Edge → Edge := fun s =>
    let r := hull_next_edge_ex hn hO s.1 s.2.1 s.2.2.1
    ⟨s.2.1, r.1, ⟨r.2, trivial⟩⟩
  let seq : ℕ → Edge := fun k => Nat.iterate step k ⟨p₀, q₀, ⟨hpq₀, trivial⟩⟩
  let v : ℕ → Fin n := fun k => (seq k).1
  have hv_succ : ∀ k : ℕ, (seq k).2.1 = v (k + 1) := by
    intro k
    have hstep : seq (k + 1) = step (seq k) := Function.iterate_succ_apply' step k _
    change (seq k).2.1 = (seq (k + 1)).1
    rw [hstep]
  have hv_edge : ∀ k : ℕ, isHullEdge O (v k) (v (k + 1)) := by
    intro k
    rw [← hv_succ k]
    exact (seq k).2.2.1
  -- Step 2: By pigeonhole on Fin n × Fin n, seq repeats
  have hrep : ∃ i j : ℕ, i < j ∧ v i = v j ∧ v (i + 1) = v (j + 1) := by
    let g : ℕ → Fin n × Fin n := fun k => (v k, v (k + 1))
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite g
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, congr_arg Prod.fst heq, congr_arg Prod.snd heq⟩
    · exact ⟨j, i, hgt, (congr_arg Prod.fst heq).symm, (congr_arg Prod.snd heq).symm⟩
  -- Wait: if v i = v j and v (i+1) = v (j+1), then by uniqueness backwards?
  -- Actually, it's even easier: let's prove v is periodic from 0 if we pick the minimal cycle,
  -- OR even simpler: shift v by i₀ so that v' k = v (i₀ + k) IS periodic from 0!
  obtain ⟨i₀, j₀, hij₀, hvi, hvj⟩ := hrep
  let w : ℕ → Fin n := fun k => v (i₀ + k)
  have hw_edge : ∀ k : ℕ, isHullEdge O (w k) (w (k + 1)) := by
    intro k
    simpa [w, Nat.add_assoc] using hv_edge (i₀ + k)
  have hw_per0 : ∀ k : ℕ, w (k + (j₀ - i₀)) = w k := by
    have hpair : ∀ k : ℕ, w (k + (j₀ - i₀)) = w k ∧ w (k + 1 + (j₀ - i₀)) = w (k + 1) := by
      intro k
      induction k with
      | zero =>
        constructor
        · dsimp [w]
          rw [show i₀ + (0 + (j₀ - i₀)) = j₀ by omega]
          exact hvi.symm
        · dsimp [w]
          rw [show i₀ + (0 + 1 + (j₀ - i₀)) = j₀ + 1 by omega, show i₀ + (0 + 1) = i₀ + 1 by omega]
          exact hvj.symm
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have h1 := hw_edge k
        have h2 := hw_edge (k + 1)
        have h3 := hw_edge (k + 1 + (j₀ - i₀))
        rw [ih.2] at h3
        have h4 : w (k + 1 + 1 + (j₀ - i₀)) = w (k + 1 + (j₀ - i₀) + 1) := by
          congr 1; omega
        rw [h4]
        exact hull_next_edge_unique hn hO h1 h3 h2
    exact fun k => (hpair k).1
  -- Step 3: Pick minimal period r ≥ 1 such that ∀ k, w (k + r) = w k?
  -- Wait: even better, pick minimal r ≥ 1 such that ∃ k₀, w k₀ = w (k₀ + r)!
  have hper_ex : ∃ r : ℕ, 1 ≤ r ∧ ∃ k₀ : ℕ, w k₀ = w (k₀ + r) :=
    ⟨j₀ - i₀, by omega, 0, (hw_per0 0).symm⟩
  let r := Nat.find hper_ex
  have hr_spec := Nat.find_spec hper_ex
  have hr1 : 1 ≤ r := hr_spec.1
  obtain ⟨k₀, hk₀⟩ := hr_spec.2
  let u : ℕ → Fin n := fun k => w (k₀ + k)
  have hu_edge : ∀ k : ℕ, isHullEdge O (u k) (u (k + 1)) := by
    intro k
    simpa [u, Nat.add_assoc] using hw_edge (k₀ + k)
  have hu_inj : Function.Injective (fun k : Fin r => u k.1) := by
    intro a b hab
    by_contra hne
    have hab_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hab_ne with hlt | hlt
    · have hd : 1 ≤ b.1 - a.1 := by omega
      have hd_lt : b.1 - a.1 < r := by omega
      have hmin := Nat.find_min hper_ex hd_lt ⟨hd, k₀ + a.1, ?_⟩
      · exact hmin
      · dsimp [u] at hab
        rw [show k₀ + a.1 + (b.1 - a.1) = k₀ + b.1 by omega]
        exact hab
    · have hd : 1 ≤ a.1 - b.1 := by omega
      have hd_lt : a.1 - b.1 < r := by omega
      have hmin := Nat.find_min hper_ex hd_lt ⟨hd, k₀ + b.1, ?_⟩
      · exact hmin
      · dsimp [u] at hab
        rw [show k₀ + b.1 + (a.1 - b.1) = k₀ + a.1 by omega]
        exact hab.symm
  have hu0r : u r = u 0 := by
    dsimp [u]
    exact hk₀.symm
  -- Also u (r + 1) = u 1 because u 0 = u r, wait: hull_next_edge_unique needs previous edge!
  -- Wait: if u (r) = u 0, does u (r+1) = u 1 automatically?
  -- Let's check! Any point u r = u 0 has edge u (r-1) -> u r and edge u r -> u (r+1).
  -- Could u (r+1) ≠ u 1? Let's check: u 0 -> u 1 is a hull edge, so all points are on the left of u 0 -> u 1.
  -- And u r -> u (r+1) is a hull edge, so all points are on the left of u 0 -> u (r+1).
  -- Wait: if u 0 -> u 1 and u 0 -> u (r+1) are BOTH hull edges from u 0, then
  -- detC (O_{u 1} - O_{u 0}) (O_{u (r+1)} - O_{u 0}) ≥ 0 AND
  -- detC (O_{u (r+1)} - O_{u 0}) (O_{u 1} - O_{u 0}) ≥ 0, so detC = 0!
  -- By non-collinearity, u (r+1) = u 1! That's SO clean!
  have hu1r : u (r + 1) = u 1 := by
    by_contra hne
    have h1 := hu_edge 0
    have h2 := hu_edge r
    rw [hu0r] at h2
    have hdet1 := h1.2 (u (r + 1))
    have hdet2 := h2.2 (u 1)
    rw [Nat.zero_add] at h1 hdet1
    have hanti := detC_anticomm (toC (O (u 1)) - toC (O (u 0)))
      (toC (O (u (r + 1))) - toC (O (u 0)))
    have h0 : detC (toC (O (u (r + 1))) - toC (O (u 0))) (toC (O (u 1)) - toC (O (u 0))) = 0 := by
      linarith
    exact not_collinear hn hO (Ne.symm hne) h1.1.symm h2.1.symm h0
  have hu_per : ∀ k : ℕ, u (k + r) = u k := by
    have hpair : ∀ k : ℕ, u (k + r) = u k ∧ u (k + 1 + r) = u (k + 1) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.zero_add, Nat.zero_add, Nat.add_comm 1 r]
        exact ⟨hu0r, hu1r⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have h1 := hu_edge k
        have h2 := hu_edge (k + 1)
        have h3 := hu_edge (k + 1 + r)
        rw [ih.2] at h3
        have h4 : u (k + 1 + 1 + r) = u (k + 1 + r + 1) := by congr 1; omega
        rw [h4]
        exact hull_next_edge_unique hn hO h1 h3 h2
    exact fun k => (hpair k).1
  have hr3 : 3 ≤ r := by
    by_contra hlt; push Not at hlt
    have hr_cases : r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr1_eq | hr2_eq
    · have h01 := (hu_edge 0).1
      rw [Nat.zero_add, ← hr1_eq, hu0r] at h01
      exact h01 rfl
    · -- r = 2: u 0 -> u 1 and u 1 -> u 2 = u 0 are both hull edges, impossible for n ≥ 3!
      have hc : ({u 0, u 1} : Finset (Fin n)).card < Fintype.card (Fin n) := by
        have := Finset.card_le_two (a := u 0) (b := u 1)
        simp only [Fintype.card_fin]; omega
      obtain ⟨s, hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have hs2 := hs.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs2
      have h1 := detC_rot_pos_of_noncollinear hn hO (hu_edge 0).1 (hu_edge 0) hs2.1 hs2.2
      have hu2 : u 2 = u 0 := by rw [← hr2_eq]; exact hu0r
      have h2 := detC_rot_pos_of_noncollinear hn hO (hu_edge 1).1 (hu_edge 1) hs2.2 (by rw [hu2]; exact hs2.1)
      have hdet : detC (toC (O (u 2)) - toC (O (u 1))) (toC (O s) - toC (O (u 1))) =
          -detC (toC (O (u 1)) - toC (O (u 0))) (toC (O s) - toC (O (u 0))) := by
        rw [hu2]; simp only [detC, Complex.sub_re, Complex.sub_im]; ring
      linarith
  -- Step 4: Compute the sum of exterior angles = 2π!
  refine ⟨r, u, hr3, hu_inj, hu_edge, hu_per, ?_⟩
  let z : ℕ → ℂ := fun k => toC (O (u (k + 1))) - toC (O (u k))
  have hz_ne : ∀ k : ℕ, z k ≠ 0 := fun k =>
    sub_ne_zero.mpr (centers_inj hn hO (hu_edge k).1.symm)
  have hz_per : z r = z 0 := by
    dsimp [z]
    rw [hu0r, show r + 1 = 1 + r by ring, hu_per 1]
  let ratio : ℕ → ℂ := fun k => z (k + 1) / z k
  have hratio_im : ∀ k : ℕ, 0 < (ratio k).im := by
    intro k
    dsimp [ratio, z]
    refine (detC_div_pos_strict_iff (hz_ne k)).mp ?_
    have heq : detC (toC (O (u (k + 1))) - toC (O (u k)))
        (toC (O (u (k + 1 + 1))) - toC (O (u (k + 1)))) =
        detC (toC (O (u (k + 1))) - toC (O (u k)))
          (toC (O (u (k + 2))) - toC (O (u k))) := by
      simp only [detC, Complex.sub_re, Complex.sub_im]; ring
    rw [heq]
    have hne02 : u (k + 2) ≠ u k := by
      have hk_mod : k % r ≠ (k + 2) % r := by
        intro h
        have h1 : (k + 2) % r = (k % r + 2) % r := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < r)]
        rw [← h] at h1
        have hklt : k % r < r := Nat.mod_lt _ (by omega)
        have h2 : k % r + 2 < 2 * r := by omega
        rcases lt_or_ge (k % r + 2) r with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at h1; omega
        · rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega : k % r + 2 - r < r)] at h1; omega
      intro heq02
      have hmod_eq : ∀ m : ℕ, u m = u (m % r) := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          by_cases hm : m < r
          · rw [Nat.mod_eq_of_lt hm]
          · have hm_ge : r ≤ m := by omega
            have hm' : m - r < m := by omega
            have h1 := ih (m - r) hm'
            rw [← hu_per (m - r), show m - r + r = m by omega] at h1
            rw [h1, Nat.mod_eq_sub_mod hm_ge]
      rw [hmod_eq k, hmod_eq (k + 2)] at heq02
      have heq_fin : (⟨k % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(k + 2) % r, Nat.mod_lt _ (by omega)⟩ := hu_inj heq02.symm
      exact hk_mod (congr_arg Fin.val heq_fin)
    exact detC_rot_pos_of_noncollinear hn hO (hu_edge k).1 (hu_edge k) hne02 (hu_edge (k + 1)).1.symm
  -- Also each (ratio k).arg ∈ (0, π), so 0 < ∑ (ratio k).arg < r * π.
  -- Prove by induction on m ≤ r that ∃ k_m : ℤ, (z m / z 0).arg = ∑ j < m, (ratio j).arg + k_m * 2π.
  have h_prefix : ∀ m : ℕ, ∃ k_int : ℤ,
      (z m / z 0).arg = (∑ j ∈ Finset.range m, (ratio j).arg) + (k_int : ℝ) * (2 * Real.pi) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, ?_⟩
      simp [div_self (hz_ne 0)]
    | succ m ih =>
      obtain ⟨k_int, hk_int⟩ := ih
      have hmul_eq : z (m + 1) / z 0 = (z m / z 0) * ratio m := by
        dsimp [ratio]
        field_simp [hz_ne 0, hz_ne m]
      have h1 : z m / z 0 ≠ 0 := div_ne_zero (hz_ne m) (hz_ne 0)
      have h2 : ratio m ≠ 0 := div_ne_zero (hz_ne (m + 1)) (hz_ne m)
      obtain ⟨k', hk'⟩ := arg_mul_eq_add_or_sub_two_pi h1 h2
      refine ⟨k_int + k', ?_⟩
      rw [hmul_eq, hk', hk_int, Finset.sum_range_succ]
      push_cast
      ring
  obtain ⟨k_int, hk_int⟩ := h_prefix r
  rw [hz_per, div_self (hz_ne 0), Complex.arg_one] at hk_int
  have hsum_pos : 0 < ∑ j ∈ Finset.range r, (ratio j).arg := by
    refine Finset.sum_pos (fun j _ => ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hj_im := hratio_im j
    have hmem := Complex.arg_mem_Ioc (ratio j)
    by_contra hle; push Not at hle
    have : (ratio j).im ≤ 0 := by
      have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [hmem.1])
      have him : (ratio j).im = ‖ratio j‖ * Real.sin (ratio j).arg := by
        conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I (ratio j)]
        simp
      rw [him]; exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hsin
    linarith
  have hsum_lt : ∑ j ∈ Finset.range r, (ratio j).arg < (r : ℝ) * Real.pi := by
    have hlt_each : ∀ j ∈ Finset.range r, (ratio j).arg < Real.pi := fun j _ =>
      Complex.arg_lt_pi_iff.mpr (Or.inr (hratio_im j).ne')
    calc ∑ j ∈ Finset.range r, (ratio j).arg
        < ∑ _j ∈ Finset.range r, Real.pi :=
          Finset.sum_lt_sum (fun j hj => (hlt_each j hj).le)
            ⟨0, Finset.mem_range.mpr (by omega), hlt_each 0 (Finset.mem_range.mpr (by omega))⟩
      _ = (r : ℝ) * Real.pi := by simp
  have h_kneg : (-k_int : ℝ) * (2 * Real.pi) = ∑ j ∈ Finset.range r, (ratio j).arg := by
    linarith
  have hk_lt0 : k_int < 0 := by
    by_contra hge; push Not at hge
    have : (k_int : ℝ) ≥ 0 := by exact_mod_cast hge
    have : (-k_int : ℝ) * (2 * Real.pi) ≤ 0 := by nlinarith [Real.pi_pos]
    linarith
  have hk_le_neg1 : k_int ≤ -1 := by omega
  have h_ge_2pi : 2 * Real.pi ≤ ∑ j ∈ Finset.range r, (ratio j).arg := by
    have h1 : (1 : ℝ) ≤ (-k_int : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ -k_int by omega)
    nlinarith [Real.pi_pos]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (ratio j).arg)] at h_ge_2pi
  exact h_ge_2pi

/-! ### Part 6: Double counting and `main` -/

public theorem imo_2002_p6 : statement := by
  intro n hn O hO
  obtain ⟨r, v, hr3, hv_inj, hv_edge, _hv_per, hv_sum⟩ := hull_cycle_sum hn hO
  let hullSet : Finset (Fin n) := Finset.univ.image (fun k : Fin r => v (k.1 + 1))
  have hhull_card : hullSet.card = r := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro k₁ k₂ h
      have hk : (⟨(k₁.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
          ⟨(k₂.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ := by
        apply hv_inj
        have hmod : ∀ m : ℕ, v m = v (m % r) := by
          intro m
          induction m using Nat.strong_induction_on with
          | _ m ih =>
            by_cases hm : m < r
            · rw [Nat.mod_eq_of_lt hm]
            · have hm_ge : r ≤ m := by omega
              have hm' : m - r < m := by omega
              have h1 := ih (m - r) hm'
              rw [← _hv_per (m - r), show m - r + r = m by omega] at h1
              rw [h1, Nat.mod_eq_sub_mod hm_ge]
        change v ((k₁.1 + 1) % r) = v ((k₂.1 + 1) % r)
        rwa [← hmod (k₁.1 + 1), ← hmod (k₂.1 + 1)]
      have hval := congr_arg Fin.val hk
      dsimp at hval
      -- (k₁ + 1) % r = (k₂ + 1) % r with k₁, k₂ < r implies k₁ = k₂
      have hk1 : k₁.1 + 1 = r ∨ k₁.1 + 1 < r := by omega
      have hk2 : k₂.1 + 1 = r ∨ k₂.1 + 1 < r := by omega
      ext
      rcases hk1 with h1 | h1 <;> rcases hk2 with h2 | h2
      · omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
      · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt h1] at hval; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
  have hhull_bound :
      ∑ b ∈ hullSet, ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
        ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((r : ℝ) - 2) * Real.pi) := by
    have hinj_on : Set.InjOn (fun k : Fin r => v (k.1 + 1)) (Finset.univ : Finset (Fin r)) := by
      intro k₁ _ k₂ _ h
      have hcard_eq : (Finset.univ.image (fun k : Fin r => v (k.1 + 1))).card =
          (Finset.univ : Finset (Fin r)).card := by
        rw [Finset.card_fin]; exact hhull_card
      exact (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ k₁) (Finset.mem_univ k₂) h
    rw [show hullSet = Finset.univ.image (fun k : Fin r => v (k.1 + 1)) from rfl,
      Finset.sum_image hinj_on]
    have h_each : ∀ k : Fin r,
        ∑ i ∈ Finset.univ.erase (v (k.1 + 1)), 2 / dist (O i) (O (v (k.1 + 1))) ≤
          ((n : ℝ) - 1) / ((n : ℝ) - 2) *
            (Real.pi - ((toC (O (v (k.1 + 2))) - toC (O (v (k.1 + 1)))) /
              (toC (O (v (k.1 + 1))) - toC (O (v k.1)))).arg) :=
      fun k => claim1_hull_vertex hn hO (hv_edge k.1) (hv_edge (k.1 + 1))
    calc ∑ k : Fin r, ∑ i ∈ Finset.univ.erase (v (k.1 + 1)),
            2 / dist (O i) (O (v (k.1 + 1)))
        ≤ ∑ k : Fin r, (((n : ℝ) - 1) / ((n : ℝ) - 2) *
            (Real.pi - ((toC (O (v (k.1 + 2))) - toC (O (v (k.1 + 1)))) /
              (toC (O (v (k.1 + 1))) - toC (O (v k.1)))).arg)) :=
          Finset.sum_le_sum (fun k _ => h_each k)
      _ = ((n : ℝ) - 1) / ((n : ℝ) - 2) *
            ((r : ℝ) * Real.pi - ∑ k : Fin r,
              ((toC (O (v (k.1 + 2))) - toC (O (v (k.1 + 1)))) /
                (toC (O (v (k.1 + 1))) - toC (O (v k.1)))).arg) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]
      _ ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((r : ℝ) - 2) * Real.pi) := by
          have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
          have hcoeff : 0 ≤ ((n : ℝ) - 1) / ((n : ℝ) - 2) :=
            div_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left (by linarith [hv_sum]) hcoeff
  have hnonhull_bound :
      ∑ b ∈ Finset.univ \ hullSet, ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
        ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) * Real.pi) := by
    have hcard_sdiff : (Finset.univ \ hullSet).card = n - r := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hhull_card]
    have h_each : ∀ b ∈ Finset.univ \ hullSet,
        ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
          ((n : ℝ) - 1) / ((n : ℝ) - 2) * Real.pi :=
      fun b _ => claim2_any_center hn hO b
    calc ∑ b ∈ Finset.univ \ hullSet, ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b)
        ≤ ∑ _b ∈ Finset.univ \ hullSet, (((n : ℝ) - 1) / ((n : ℝ) - 2) * Real.pi) :=
          Finset.sum_le_sum h_each
      _ = ((n - r : ℕ) : ℝ) * (((n : ℝ) - 1) / ((n : ℝ) - 2) * Real.pi) := by
          rw [Finset.sum_const, hcard_sdiff, nsmul_eq_mul]
      _ = ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) * Real.pi) := by
          have hrn : r ≤ n := by
            have := Finset.card_le_univ hullSet
            rw [hhull_card, Fintype.card_fin] at this
            exact this
          rw [Nat.cast_sub hrn]
          ring
  have htotal :
      ∑ b : Fin n, ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) ≤
        ((n : ℝ) - 1) * Real.pi := by
    have hsplit := Finset.sum_sdiff (s₁ := hullSet) (s₂ := (Finset.univ : Finset (Fin n)))
      (f := fun b => ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b))
      (Finset.subset_univ hullSet)
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hcomb :
        ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((r : ℝ) - 2) * Real.pi) +
        ((n : ℝ) - 1) / ((n : ℝ) - 2) * (((n : ℝ) - (r : ℝ)) * Real.pi) =
        ((n : ℝ) - 1) * Real.pi := by
      field_simp [hn2]
      ring
    linarith [hsplit, hhull_bound, hnonhull_bound, hcomb]
  -- Double counting: ∑_b ∑_{i ≠ b} 2 / d(i, b) = 4 * ∑_{i < j} 1 / d(i, j)
  have hdc :
      ∑ b : Fin n, ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) =
        4 * ∑ i : Fin n, ∑ j : Fin n,
          if i < j then (1 : ℝ) / dist (O i) (O j) else 0 := by
    have h1 : ∀ b : Fin n,
        ∑ i ∈ Finset.univ.erase b, 2 / dist (O i) (O b) =
          ∑ i : Fin n, if i ≠ b then 2 / dist (O i) (O b) else 0 := by
      intro b
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp [Finset.mem_erase]
    simp_rw [h1]
    have h2 :
        ∑ b : Fin n, ∑ i : Fin n, (if i ≠ b then 2 / dist (O i) (O b) else 0) =
          (∑ b : Fin n, ∑ i : Fin n, if b < i then 2 / dist (O i) (O b) else 0) +
          (∑ b : Fin n, ∑ i : Fin n, if i < b then 2 / dist (O i) (O b) else 0) := by
      rw [← Finset.sum_add_distrib]
      congr 1; ext b
      rw [← Finset.sum_add_distrib]
      congr 1; ext i
      rcases lt_trichotomy b i with hlt | heq | hgt
      · simp [hlt, hlt.ne.symm, not_lt_of_gt hlt]
      · simp [heq]
      · simp [hgt, hgt.ne, not_lt_of_gt hgt]
    rw [h2]
    have hA :
        ∑ b : Fin n, ∑ i : Fin n, (if b < i then 2 / dist (O i) (O b) else 0) =
          2 * ∑ i : Fin n, ∑ j : Fin n,
            if i < j then (1 : ℝ) / dist (O i) (O j) else 0 := by
      rw [Finset.mul_sum]
      congr 1; ext b
      rw [Finset.mul_sum]
      congr 1; ext i
      split_ifs with h
      · rw [dist_comm (O i) (O b)]; ring
      · ring
    have hB :
        ∑ b : Fin n, ∑ i : Fin n, (if i < b then 2 / dist (O i) (O b) else 0) =
          2 * ∑ i : Fin n, ∑ j : Fin n,
            if i < j then (1 : ℝ) / dist (O i) (O j) else 0 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      congr 1; ext i
      rw [Finset.mul_sum]
      congr 1; ext b
      split_ifs with h <;> ring
    linarith [hA, hB]
  linarith [htotal, hdc]

end Imo2002P6
