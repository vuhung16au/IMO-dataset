/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1963/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1963P3` -> `Imo1963P3`; `public theorem main`
-> `public theorem imo_1963_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace Imo1963P3

/-- The `n`-th root of unity `ω = exp(2πi/n)`, the rotation through the
exterior angle of a convex equiangular `n`-gon. -/
@[expose] public noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Complete statement of IMO 1963 Problem 3.

Let `n ≥ 3`. A convex equiangular `n`-gon has exterior angle `2π/n`; if its
consecutive side lengths are `a₀, …, a_{n-1}` and the first side direction is
`1`, its side vectors are `aᵢ ωⁱ`, and the polygon closes exactly when
`∑ᵢ aᵢ ωⁱ = 0`. The statement says: if all `aᵢ > 0`, the lengths are
non-increasing (`a₀ ≥ a₁ ≥ ⋯ ≥ a_{n-1}`, the official
`a₁ ≥ a₂ ≥ ⋯ ≥ aₙ`), and the closure relation holds, then all side lengths
are equal. -/
@[expose] public def statement : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : Fin n → ℝ,
    (∀ i : Fin n, 0 < a i) →
    (∀ (i : Fin n) (h : i.val + 1 < n), a i ≥ a ⟨i.val + 1, h⟩) →
    (∑ i : Fin n, (a i : ℂ) * omega n ^ (i : ℕ) = 0) →
    ∀ i j : Fin n, a i = a j

private lemma omega_pow_eq (n k : ℕ) :
    omega n ^ k =
      Complex.exp ((((k : ℝ) * (2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma omega_pow_n {n : ℕ} (hn : 0 < n) : omega n ^ n = 1 := by
  rw [omega_pow_eq]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_div_cancel₀ _ hn_ne]
  push_cast
  exact Complex.exp_two_pi_mul_I

private lemma omega_pow_re (n k : ℕ) :
    (omega n ^ k).re = Real.cos ((k : ℝ) * (2 * Real.pi / (n : ℝ))) := by
  rw [omega_pow_eq]
  exact Complex.exp_ofReal_mul_I_re _

private lemma one_sub_omega_pow_re_pos {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    0 < 1 - (omega n ^ k).re := by
  rw [omega_pow_re]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hk0 hkn)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have hkn_real : (k : ℝ) < n := Nat.cast_lt.mpr hkn
  set x : ℝ := (k : ℝ) * (2 * Real.pi / (n : ℝ))
  have hx_pos : 0 < x := mul_pos hk_pos (div_pos (mul_pos two_pos Real.pi_pos) hn_pos)
  have hx_lt : x < 2 * Real.pi := by
    have h1 : x < (n : ℝ) * (2 * Real.pi / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hkn_real (div_pos (mul_pos two_pos Real.pi_pos) hn_pos)
    rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
  have h_le : Real.cos x ≤ 1 := Real.cos_le_one x
  have h_ne : Real.cos x ≠ 1 := by
    intro h_eq
    rw [Real.cos_eq_one_iff] at h_eq
    obtain ⟨z, hz⟩ := h_eq
    rcases le_or_gt z 0 with hz0 | hz1
    · have hz_real : (z : ℝ) ≤ 0 := Int.cast_nonpos.mpr hz0
      nlinarith [Real.pi_pos]
    · have hz_real : (1 : ℝ) ≤ z := by exact_mod_cast hz1
      nlinarith [Real.pi_pos]
  linarith [lt_of_le_of_ne h_le h_ne]

private lemma sum_diff_mul_one_sub_omega_pow {m : ℕ} (a : Fin (m + 1) → ℝ) :
    ∑ k : Fin m, ((a k.castSucc - a k.succ : ℝ) : ℂ) * (1 - omega (m + 1) ^ (k.val + 1)) =
      (1 - omega (m + 1)) * ∑ i : Fin (m + 1), (a i : ℂ) * omega (m + 1) ^ (i : ℕ) := by
  set ω := omega (m + 1)
  have hω_pow : ω ^ (m + 1) = 1 := omega_pow_n (Nat.succ_pos m)
  have h_lhs :
      ∑ k : Fin m, ((a k.castSucc - a k.succ : ℝ) : ℂ) * (1 - ω ^ (k.val + 1)) =
        (∑ k : Fin m, (a k.castSucc : ℂ) - ∑ k : Fin m, (a k.succ : ℂ)) -
          (∑ k : Fin m, (a k.castSucc : ℂ) * ω ^ (k.val + 1) -
            ∑ k : Fin m, (a k.succ : ℂ) * ω ^ (k.val + 1)) := by
    simp only [Complex.ofReal_sub, sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib]
  have h_tel1 :
      ∑ k : Fin m, (a k.castSucc : ℂ) - ∑ k : Fin m, (a k.succ : ℂ) =
        (a 0 : ℂ) - (a (Fin.last m) : ℂ) := by
    have h1 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (a i : ℂ))
    have h2 := Fin.sum_univ_succ (fun i : Fin (m + 1) => (a i : ℂ))
    linear_combination h1.symm - h2.symm
  have h_rhs :
      (1 - ω) * ∑ i : Fin (m + 1), (a i : ℂ) * ω ^ (i : ℕ) =
        ∑ i : Fin (m + 1), (a i : ℂ) * ω ^ (i : ℕ) -
          ∑ i : Fin (m + 1), (a i : ℂ) * ω ^ (i.val + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring
  have h_s1 :
      ∑ i : Fin (m + 1), (a i : ℂ) * ω ^ (i : ℕ) =
        (a 0 : ℂ) + ∑ k : Fin m, (a k.succ : ℂ) * ω ^ (k.val + 1) := by
    have h := Fin.sum_univ_succ (fun i : Fin (m + 1) => (a i : ℂ) * ω ^ (i : ℕ))
    simpa [pow_zero, mul_one] using h
  have h_s2 :
      ∑ i : Fin (m + 1), (a i : ℂ) * ω ^ (i.val + 1) =
        ∑ k : Fin m, (a k.castSucc : ℂ) * ω ^ (k.val + 1) + (a (Fin.last m) : ℂ) := by
    have h := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => (a i : ℂ) * ω ^ (i.val + 1))
    simpa [Fin.val_last, hω_pow, mul_one] using h
  rw [h_lhs, h_tel1, h_rhs, h_s1, h_s2]
  ring

public theorem imo_1963_p3 : statement := by
  intro n hn a _ h_mono h_sum i j
  cases n with
  | zero => omega
  | succ m =>
    have h_alg := sum_diff_mul_one_sub_omega_pow a
    rw [h_sum, mul_zero] at h_alg
    have h_re := congrArg Complex.re h_alg
    simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, Complex.one_re] at h_re
    have h_nonneg :
        ∀ k ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ (a k.castSucc - a k.succ) * (1 - (omega (m + 1) ^ (k.val + 1)).re) := by
      intro k _
      have hk_lt : k.castSucc.val + 1 < m + 1 := by
        simp [Fin.val_castSucc]
      have h_diff_nonneg : 0 ≤ a k.castSucc - a k.succ := by
        have h_ge := h_mono k.castSucc hk_lt
        have h_eq : (⟨k.castSucc.val + 1, hk_lt⟩ : Fin (m + 1)) = k.succ :=
          Fin.ext rfl
        rw [h_eq] at h_ge
        linarith
      have h_cos_pos := one_sub_omega_pow_re_pos (Nat.succ_pos k.val) hk_lt
      exact mul_nonneg h_diff_nonneg h_cos_pos.le
    rw [Finset.sum_eq_zero_iff_of_nonneg h_nonneg] at h_re
    have h_adj : ∀ k : Fin m, a k.castSucc = a k.succ := by
      intro k
      have hk_zero := h_re k (Finset.mem_univ k)
      have hk_lt : k.castSucc.val + 1 < m + 1 := by
        simp [Fin.val_castSucc]
      have h_cos_pos := one_sub_omega_pow_re_pos (Nat.succ_pos k.val) hk_lt
      rcases mul_eq_zero.mp hk_zero with h_diff | h_cos
      · linarith
      · linarith
    have h_const : ∀ x : Fin (m + 1), a x = a 0 := by
      intro x
      induction x using Fin.induction with
      | zero => rfl
      | succ k hk => rw [← h_adj k, hk]
    rw [h_const i, h_const j]

end Imo1963P3
