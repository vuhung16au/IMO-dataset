/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1977/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1977P1` -> `Imo1977P1`; `public theorem main`
-> `public theorem imo_1977_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

namespace Imo1977P1

/-- The Euclidean plane, represented by the complex numbers. -/
public abbrev Plane := ℂ

/-- The signed area (two-dimensional cross product) of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- `A, B, C, D` are the vertices of a square in cyclic order, in either
orientation. The condition `C - B = ± i (B - A)` makes the adjacent sides
perpendicular and of equal length; `D = A + (C - B)` closes the
parallelogram. -/
@[expose] public def square (A B C D : Plane) : Prop :=
  B ≠ A ∧
    (C - B = Complex.I * (B - A) ∨ C - B = -Complex.I * (B - A)) ∧
    D = A + (C - B)

/-- The triangle `ABK` is equilateral: all three sides have the same length. -/
@[expose] public noncomputable def equilateral (A B K : Plane) : Prop :=
  ‖K - A‖ = ‖B - A‖ ∧ ‖K - B‖ = ‖B - A‖

/-- `ABK` is the equilateral triangle on the side `AB` constructed inside the
square: `K` is an equilateral apex on `AB`, and `K` lies on the same strict
side of the line `AB` as the adjacent vertex `C`. -/
@[expose] public def inwardEquilateral (A B C K : Plane) : Prop :=
  equilateral A B K ∧ 0 < cross (B - A) (K - A) * cross (B - A) (C - A)

/-- The midpoint of the segment `PQ`. -/
@[expose] public noncomputable def midpoint (P Q : Plane) : Plane := (P + Q) / 2

/-- The set of the twelve midpoints named in the problem: first the midpoints
of `KL`, `LM`, `MN`, `NK`, then those of `AK`, `BK`, `BL`, `CL`, `CM`, `DM`,
`DN`, `AN`. -/
@[expose] public def twelveMidpoints (A B C D K L M N : Plane) : Set Plane :=
  { z |
      z = midpoint K L ∨ z = midpoint L M ∨
      z = midpoint M N ∨ z = midpoint N K ∨
      z = midpoint A K ∨ z = midpoint B K ∨
      z = midpoint B L ∨ z = midpoint C L ∨
      z = midpoint C M ∨ z = midpoint D M ∨
      z = midpoint D N ∨ z = midpoint A N }

/-- A regular dodecagon as a set of points of the complex plane: the vertices
of a regular `12`-gon with centre `O` and nonzero radius vector `v`. -/
@[expose] public noncomputable def isRegularDodecagonSet (S : Set Plane) : Prop :=
  ∃ (O v : Plane), v ≠ 0 ∧
    S = { z : Plane | ∃ k : Fin 12,
      z = O + v * Complex.exp
        (((2 * Real.pi * (k : ℕ) / 12 : ℝ) : ℂ) * Complex.I) }

/-- Complete statement of IMO 1977 Problem 1, in the complex-coordinate model
of the Euclidean plane.

`square A B C D` says that `A,B,C,D` are the vertices of a square in cyclic
order (either orientation). `inwardEquilateral A B C K` says that `ABK` is
the equilateral triangle on `AB` built on the interior side of `AB`; the
other three hypotheses say the same for `BCL`, `CDM`, and `DAN`, with `C`, `D`,
`A` used respectively as an adjacent interior vertex. The conclusion says
that the twelve midpoints form the vertex set of a regular dodecagon. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D K L M N : Plane,
    square A B C D →
    inwardEquilateral A B C K →
    inwardEquilateral B C D L →
    inwardEquilateral C D A M →
    inwardEquilateral D A B N →
    isRegularDodecagonSet (twelveMidpoints A B C D K L M N)

/-! ### Proof-stage auxiliary definitions and lemmas -/

/-- The sixth-root-of-unity rotation coefficient used for the equilateral
apices: `ρ = (1 + ε√3 i)/2`, where `ε = ±1` records the orientation. -/
private noncomputable def rho (s ε : ℝ) : Plane :=
  (1 + ((ε * s : ℝ) : ℂ) * Complex.I) / 2

/-- The square centre in coordinates based at `A` with side vector `d = B - A`. -/
private noncomputable def O0 (A d : Plane) (ε : ℝ) : Plane :=
  A + ((1 + (ε : ℂ) * Complex.I) / 2) * d

/-- The dodecagon radius vector from the centre to the midpoint of `KL`. -/
private noncomputable def v0 (s ε : ℝ) (d : Plane) : Plane :=
  (((s - 1) / 4 : ℝ) : ℂ) * (-1 + (ε : ℂ) * Complex.I) * d

/-- The dodecagon step `λ = (√3 + ε i)/2 = exp(επi/6)`. -/
private noncomputable def lam0 (s ε : ℝ) : Plane :=
  (((s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2

/-- The apex `K` of the inward equilateral triangle on `AB`, in coordinates. -/
private noncomputable def K0 (A d : Plane) (s ε : ℝ) : Plane :=
  A + rho s ε * d

/-- The apex `L` of the inward equilateral triangle on `BC`, in coordinates. -/
private noncomputable def L0 (A d : Plane) (s ε : ℝ) : Plane :=
  A + (((((2 - s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2)) * d

/-- The apex `M` of the inward equilateral triangle on `CD`, in coordinates. -/
private noncomputable def M0 (A d : Plane) (s ε : ℝ) : Plane :=
  A + (((((1 : ℝ) : ℂ) + ((ε * (2 - s) : ℝ) : ℂ) * Complex.I) / 2)) * d

/-- The apex `N` of the inward equilateral triangle on `DA`, in coordinates. -/
private noncomputable def N0 (A d : Plane) (s ε : ℝ) : Plane :=
  A + (((((s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2)) * d

/-- The vertices `B`, `C`, `D` of the square in coordinates. -/
private noncomputable def B0 (A d : Plane) : Plane := A + d
private noncomputable def C0 (A d : Plane) (ε : ℝ) : Plane :=
  A + (1 + (ε : ℂ) * Complex.I) * d
private noncomputable def D0 (A d : Plane) (ε : ℝ) : Plane :=
  A + (ε : ℂ) * Complex.I * d

/-- The twelve midpoints of IMO 1977 P1, ordered by increasing argument of
their radius vector from the square centre when `ε = 1`:
`KL, DM, AK, LM, AN, BL, MN, BK, CM, NK, CL, DN`. -/
private noncomputable def dodecPts (A B C D K L M N : Plane) : Fin 12 → Plane :=
  ![midpoint K L, midpoint D M, midpoint A K, midpoint L M,
    midpoint A N, midpoint B L, midpoint M N, midpoint B K,
    midpoint C M, midpoint N K, midpoint C L, midpoint D N]

private lemma cross_self (d : Plane) : cross d d = 0 := by
  dsimp [cross]; ring

private lemma cross_add_right (u v w : Plane) :
    cross u (v + w) = cross u v + cross u w := by
  dsimp [cross]
  ring

private lemma cross_smul_right (u v : Plane) (r : ℝ) :
    cross u ((r : ℂ) * v) = r * cross u v := by
  dsimp [cross]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma cross_mul_right (d U : Plane) :
    cross d (U * d) = U.im * Complex.normSq d := by
  dsimp [cross, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

private lemma cross_I_mul (d : Plane) :
    cross d (Complex.I * d) = Complex.normSq d := by
  have h := cross_mul_right d Complex.I
  simpa using h

private lemma normSq_pos_of_ne_zero {d : Plane} (hd : d ≠ 0) :
    0 < Complex.normSq d := by
  rw [← Complex.sq_norm]
  exact sq_pos_of_pos (norm_pos_iff.mpr hd)

/-- The inward equilateral apex on a side `AB` is the rotation of `B - A`
by `επ/3`: `K = A + ρ(B-A)` with `ρ = (1 + ε√3 i)/2`. The orientation `ε`
is determined by the side of `AB` on which the interior vertex `C` lies. -/
private lemma apex_formula {A B C K : Plane} {ε : ℝ}
    (hd : B - A ≠ 0)
    (hEq : equilateral A B K)
    (hε : ε = 1 ∨ ε = -1)
    (hC : C - A = (1 + (ε : ℂ) * Complex.I) * (B - A))
    (hIn : 0 < cross (B - A) (K - A) * cross (B - A) (C - A)) :
    K = A + rho (Real.sqrt 3) ε * (B - A) := by
  let d : Plane := B - A
  let U : Plane := (K - A) / d
  have hd0 : d ≠ 0 := hd
  have hK : K = A + U * d := by
    dsimp [U]
    field_simp [hd0]
    ring
  have hnorm_d : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hU : ‖U‖ = 1 := by
    dsimp [U]
    rw [norm_div]
    have h : ‖K - A‖ = ‖d‖ := hEq.1
    rw [h, div_self (ne_of_gt hnorm_d)]
  have hU1 : ‖U - 1‖ = 1 := by
    have hKB : K - B = (U - 1) * d := by
      dsimp [U, d]
      field_simp [hd0]
      ring
    have hEq2 : ‖K - B‖ = ‖d‖ := hEq.2
    rw [hKB, norm_mul] at hEq2
    have hdne : ‖d‖ ≠ 0 := ne_of_gt hnorm_d
    have hEq2' : ‖U - 1‖ * ‖d‖ = 1 * ‖d‖ := by
      rw [one_mul]
      exact hEq2
    exact mul_right_cancel₀ hdne hEq2'
  have hnorm_sq1 : U.re ^ 2 + U.im ^ 2 = 1 := by
    have hsq : ‖U‖ ^ 2 = U.re ^ 2 + U.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have h : ‖U‖ ^ 2 = 1 := by rw [hU]; norm_num
    rwa [hsq] at h
  have hnorm_sq2 : (U.re - 1) ^ 2 + U.im ^ 2 = 1 := by
    have hsq : ‖U - 1‖ ^ 2 = (U.re - 1) ^ 2 + U.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      ring
    have h : ‖U - 1‖ ^ 2 = 1 := by rw [hU1]; norm_num
    rwa [hsq] at h
  have hre : U.re = 1 / 2 := by nlinarith
  have him_sq : U.im ^ 2 = 3 / 4 := by nlinarith
  have hs_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcases : U.im = Real.sqrt 3 / 2 ∨ U.im = -(Real.sqrt 3 / 2) := by
    have hprod : (U.im - Real.sqrt 3 / 2) * (U.im + Real.sqrt 3 / 2) = 0 := by
      nlinarith [him_sq, hs_sq]
    rcases mul_eq_zero.mp hprod with h | h
    · left; linarith
    · right; linarith
  have hNpos : 0 < Complex.normSq d := normSq_pos_of_ne_zero hd0
  have hsign : 0 < U.im * ε := by
    have hCA : C - A = d + (ε : ℂ) * (Complex.I * d) := by
      rw [hC]
      ring
    have hcrossC : cross d (C - A) = ε * Complex.normSq d := by
      rw [hCA, cross_add_right, cross_smul_right, cross_self, cross_I_mul]
      ring
    have hcrossK : cross d (K - A) = U.im * Complex.normSq d := by
      have hKA : K - A = U * d := by
        dsimp [U]
        field_simp [hd0]
      rw [hKA, cross_mul_right]
    have hIn' : 0 < (U.im * Complex.normSq d) * (ε * Complex.normSq d) := by
      rwa [← hcrossK, ← hcrossC]
    have hfactor : (U.im * Complex.normSq d) * (ε * Complex.normSq d) =
        (U.im * ε) * (Complex.normSq d * Complex.normSq d) := by ring
    rw [hfactor] at hIn'
    have hN2pos : 0 < Complex.normSq d * Complex.normSq d := mul_pos hNpos hNpos
    by_contra hle
    have hle' : U.im * ε ≤ 0 := le_of_not_gt hle
    nlinarith [hIn', hN2pos]
  have hUim : U.im = ε * Real.sqrt 3 / 2 := by
    rcases hε with rfl | rfl
    · rcases hcases with h | h
      · rw [h]; ring
      · have hprod : U.im * (1 : ℝ) = -(Real.sqrt 3 / 2) := by rw [h]; ring
        rw [hprod] at hsign
        nlinarith [hsign, hs_pos]
    · rcases hcases with h | h
      · have hprod : U.im * (-1 : ℝ) = -(Real.sqrt 3 / 2) := by rw [h]; ring
        rw [hprod] at hsign
        nlinarith [hsign, hs_pos]
      · rw [h]; ring
  have hUeq : U = (1 / 2 : ℂ) + (((ε * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp [hre]
    · simp [hUim]
  have hcoef : (1 / 2 : ℂ) + (((ε * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      rho (Real.sqrt 3) ε := by
    apply Complex.ext <;> simp [rho]
  rw [hK, hUeq, hcoef]

private lemma one_add_rho_mul_epsI (s ε : ℝ) (hε2 : ε ^ 2 = 1) :
    1 + rho s ε * ((ε : ℂ) * Complex.I) =
      ((((2 - s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2) := by
  apply Complex.ext <;> simp [rho] <;> grind [Complex.I_sq]

private lemma one_add_epsI_sub_rho (s ε : ℝ) :
    1 + (ε : ℂ) * Complex.I - rho s ε =
      (((((1 : ℝ) : ℂ) + ((ε * (2 - s) : ℝ) : ℂ) * Complex.I) / 2)) := by
  apply Complex.ext <;> simp [rho] <;> grind [Complex.I_sq]

private lemma epsI_mul_one_sub_rho (s ε : ℝ) (hε2 : ε ^ 2 = 1) :
    (ε : ℂ) * Complex.I * (1 - rho s ε) =
      (((((s : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2)) := by
  apply Complex.ext <;> simp [rho] <;> grind [Complex.I_sq]

private lemma one_add_epsI_mul_epsI (ε : ℝ) (hε2 : ε ^ 2 = 1) :
    (1 + (ε : ℂ) * Complex.I) * ((ε : ℂ) * Complex.I) =
      (ε : ℂ) * Complex.I - 1 := by
  apply Complex.ext
  · simp
    grind [Complex.I_sq]
  · simp

private lemma one_add_epsI_mul_neg_epsI (ε : ℝ) (hε2 : ε ^ 2 = 1) :
    (1 + (ε : ℂ) * Complex.I) * (-((ε : ℂ) * Complex.I)) =
      1 - (ε : ℂ) * Complex.I := by
  have hcoef := one_add_epsI_mul_epsI ε hε2
  rw [show (1 + (ε : ℂ) * Complex.I) * (-((ε : ℂ) * Complex.I)) =
      -((1 + (ε : ℂ) * Complex.I) * ((ε : ℂ) * Complex.I)) by ring, hcoef]
  ring

/-- The twelve midpoints, written in terms of the centre `O0`, radius vector
`v0`, and dodecagon step `lam0`, ordered `r = 0, ..., 11`.  This is pure
coordinate algebra: `s² = 3` and `ε² = 1`. -/
private lemma midpoint_identities (A d : Plane) (s ε : ℝ)
    (hs : s ^ 2 = 3) (hε2 : ε ^ 2 = 1) :
    ∀ r : Fin 12,
      dodecPts A (B0 A d) (C0 A d ε) (D0 A d ε)
          (K0 A d s ε) (L0 A d s ε) (M0 A d s ε) (N0 A d s ε) r =
        O0 A d ε + v0 s ε d * (lam0 s ε) ^ (r : ℕ) := by
  intro r
  fin_cases r <;>
    dsimp [dodecPts, midpoint, K0, L0, M0, N0, O0, v0, lam0, rho, B0, C0, D0] <;>
    apply Complex.ext <;> simp [pow_succ] <;> grind [Complex.I_sq]

/-- A square with its four inward equilateral apices has the coordinate form
encoded by `K0, L0, M0, N0`, for one of the two orientations `ε = ±1`. -/
private lemma config_forms {A B C D K L M N : Plane}
    (hsq : square A B C D)
    (hK : inwardEquilateral A B C K)
    (hL : inwardEquilateral B C D L)
    (hM : inwardEquilateral C D A M)
    (hN : inwardEquilateral D A B N) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      B = B0 A (B - A) ∧
      C = C0 A (B - A) ε ∧
      D = D0 A (B - A) ε ∧
      K = K0 A (B - A) (Real.sqrt 3) ε ∧
      L = L0 A (B - A) (Real.sqrt 3) ε ∧
      M = M0 A (B - A) (Real.sqrt 3) ε ∧
      N = N0 A (B - A) (Real.sqrt 3) ε := by
  rcases hsq with ⟨hBA, hCdisj, hD⟩
  let d : Plane := B - A
  have hd : d ≠ 0 := by
    dsimp [d]
    exact sub_ne_zero.mpr hBA
  have hε_data : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      C - A = (1 + (ε : ℂ) * Complex.I) * d ∧
      D - A = (ε : ℂ) * Complex.I * d := by
    rcases hCdisj with hC | hC
    · refine ⟨1, Or.inl rfl, ?_, ?_⟩
      · rw [show C - A = (C - B) + (B - A) by ring, hC]
        dsimp [d]
        ring
      · rw [hD, hC]
        dsimp [d]
        ring
    · refine ⟨-1, Or.inr rfl, ?_, ?_⟩
      · rw [show C - A = (C - B) + (B - A) by ring, hC]
        dsimp [d]
        push_cast
        ring
      · rw [hD, hC]
        dsimp [d]
        push_cast
        ring
  obtain ⟨ε, hε, hCA, hDA⟩ := hε_data
  have hε2 : ε ^ 2 = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hB : B = A + d := by dsimp [d]; ring
  have hCB : C - B = (ε : ℂ) * Complex.I * d := by
    rw [show C - B = (C - A) - (B - A) by ring, hCA]
    dsimp [d]
    ring
  have hDB : D - B = ((ε : ℂ) * Complex.I - 1) * d := by
    rw [show D - B = (D - A) - (B - A) by ring, hDA]
    dsimp [d]
    ring
  have hDC : D - C = -d := by
    rw [show D - C = (D - A) - (C - A) by ring, hDA, hCA]
    dsimp [d]
    ring
  have hAD : A - D = -((ε : ℂ) * Complex.I) * d := by
    rw [show A - D = -(D - A) by ring, hDA]
    dsimp [d]
    ring
  have hBD : B - D = (1 - (ε : ℂ) * Complex.I) * d := by
    rw [show B - D = (B - A) - (D - A) by ring, hDA]
    dsimp [d]
    ring
  have hI0 : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hε0 : (ε : ℂ) ≠ 0 := by
    rcases hε with rfl | rfl <;> norm_num
  have hεI0 : (ε : ℂ) * Complex.I ≠ 0 := mul_ne_zero hε0 hI0
  have hCB_ne : C - B ≠ 0 := by
    rw [hCB]
    exact mul_ne_zero hεI0 hd
  have hDC_ne : D - C ≠ 0 := by
    rw [hDC]
    exact neg_ne_zero.mpr hd
  have hAD_ne : A - D ≠ 0 := by
    rw [hAD]
    exact mul_ne_zero (neg_ne_zero.mpr hεI0) hd
  have hLcond : D - B = (1 + (ε : ℂ) * Complex.I) * (C - B) := by
    rw [hDB, hCB, ← one_add_epsI_mul_epsI ε hε2]
    ring
  have hMcond : A - C = (1 + (ε : ℂ) * Complex.I) * (D - C) := by
    rw [show A - C = -(C - A) by ring, hCA, hDC]
    ring
  have hNcond : B - D = (1 + (ε : ℂ) * Complex.I) * (A - D) := by
    rw [hBD, hAD]
    have hneg := one_add_epsI_mul_neg_epsI ε hε2
    calc
      (1 - (ε : ℂ) * Complex.I) * d =
          ((1 + (ε : ℂ) * Complex.I) * (-((ε : ℂ) * Complex.I))) * d := by rw [hneg]
      _ = (1 + (ε : ℂ) * Complex.I) * (-((ε : ℂ) * Complex.I) * d) := by ring
  have hKform : K = K0 A d (Real.sqrt 3) ε := by
    have h := apex_formula hd hK.1 hε hCA hK.2
    simpa [K0, d] using h
  have hLform : L = L0 A d (Real.sqrt 3) ε := by
    have h := apex_formula hCB_ne hL.1 hε hLcond hL.2
    have hcoef := one_add_rho_mul_epsI (Real.sqrt 3) ε hε2
    calc
      L = B + rho (Real.sqrt 3) ε * (C - B) := h
      _ = A + d + rho (Real.sqrt 3) ε * (((ε : ℂ) * Complex.I) * d) := by
        rw [hCB, hB]
      _ = A + (1 + rho (Real.sqrt 3) ε * ((ε : ℂ) * Complex.I)) * d := by ring
      _ = A + (((((2 - Real.sqrt 3 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2)) * d := by
        rw [hcoef]
      _ = L0 A d (Real.sqrt 3) ε := by dsimp [L0]
  have hMform : M = M0 A d (Real.sqrt 3) ε := by
    have h := apex_formula hDC_ne hM.1 hε hMcond hM.2
    have hC : C = A + (1 + (ε : ℂ) * Complex.I) * d := by
      rw [show C = A + (C - A) by ring, hCA]
    have hcoef := one_add_epsI_sub_rho (Real.sqrt 3) ε
    calc
      M = C + rho (Real.sqrt 3) ε * (D - C) := h
      _ = A + (1 + (ε : ℂ) * Complex.I) * d + rho (Real.sqrt 3) ε * (-d) := by
        rw [hDC, hC]
      _ = A + (1 + (ε : ℂ) * Complex.I - rho (Real.sqrt 3) ε) * d := by ring
      _ = A + (((((1 : ℝ) : ℂ) + ((ε * (2 - Real.sqrt 3) : ℝ) : ℂ) * Complex.I) / 2)) * d := by
        rw [hcoef]
      _ = M0 A d (Real.sqrt 3) ε := by dsimp [M0]
  have hNform : N = N0 A d (Real.sqrt 3) ε := by
    have h := apex_formula hAD_ne hN.1 hε hNcond hN.2
    have hD : D = A + (ε : ℂ) * Complex.I * d := by
      rw [show D = A + (D - A) by ring, hDA]
    have hcoef := epsI_mul_one_sub_rho (Real.sqrt 3) ε hε2
    calc
      N = D + rho (Real.sqrt 3) ε * (A - D) := h
      _ = A + (ε : ℂ) * Complex.I * d + rho (Real.sqrt 3) ε * (-((ε : ℂ) * Complex.I) * d) := by
        rw [hAD, hD]
      _ = A + ((ε : ℂ) * Complex.I * (1 - rho (Real.sqrt 3) ε)) * d := by ring
      _ = A + (((((Real.sqrt 3 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) / 2)) * d := by
        rw [hcoef]
      _ = N0 A d (Real.sqrt 3) ε := by dsimp [N0]
  have hBform : B = B0 A d := by
    dsimp [B0]
    exact hB
  have hCform : C = C0 A d ε := by
    rw [show C = A + (C - A) by ring, hCA]
    dsimp [C0]
  have hDform : D = D0 A d ε := by
    rw [show D = A + (D - A) by ring, hDA]
    dsimp [D0]
  exact ⟨ε, hε, hBform, hCform, hDform, hKform, hLform, hMform, hNform⟩

/-! ### Exponential coordinates and the final dodecagon set -/

/-- Reversal of the dodecagon index: `r ↦ 12 - r (mod 12)`. -/
private def revIdx (k : Fin 12) : Fin 12 :=
  ⟨(12 - (k : ℕ)) % 12, Nat.mod_lt _ (by norm_num)⟩

private lemma revIdx_involutive : Function.Involutive revIdx := by
  intro k
  fin_cases k <;> decide

/-- `λ` for the negative orientation is `exp(-πi/6)`. -/
private lemma lam_neg_eq_exp_neg :
    lam0 (Real.sqrt 3) (-1) = Complex.exp ((-(Real.pi / 6) : ℝ) * Complex.I) := by
  rw [Complex.exp_ofReal_mul_I]
  dsimp [lam0]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

/-- The regular-dodecagon vertex `exp(2πik/12)` is the `k`-th power of `λ`. -/
private lemma exp_eq_lam_pos (k : Fin 12) :
    Complex.exp (((2 * Real.pi * (k : ℕ) / 12 : ℝ) : ℂ) * Complex.I) =
      (lam0 (Real.sqrt 3) 1) ^ (k : ℕ) := by
  have hangle : (2 * Real.pi * (k : ℕ) / 12 : ℝ) = (k : ℕ) * (Real.pi / 6) := by ring
  rw [hangle]
  rw [show (((((k : ℕ) : ℝ) * (Real.pi / 6)) : ℝ) : ℂ) * Complex.I =
      (k : ℂ) * (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_nat_mul]
  congr 1
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  dsimp [lam0]
  push_cast
  ring

/-- For the negative orientation, `exp(2πik/12)` is the `rev k`-th power of
`λ = exp(-πi/6)`. -/
private lemma lam_neg_pow_eq_exp (k : Fin 12) :
    (lam0 (Real.sqrt 3) (-1)) ^ (k : ℕ) =
      Complex.exp (((2 * Real.pi * (revIdx k : ℕ) / 12 : ℝ) : ℂ) * Complex.I) := by
  rw [lam_neg_eq_exp_neg, ← Complex.exp_nat_mul]
  rw [Complex.exp_eq_exp_iff_exists_int]
  fin_cases k
  · exact ⟨0, by simp [revIdx]⟩
  all_goals
    refine ⟨-1, ?_⟩
    simp [revIdx]
    field_simp
    ring

/-- The twelve midpoints are exactly the range of `dodecPts`. -/
private lemma twelveMidpoints_eq_range (A B C D K L M N : Plane) :
    twelveMidpoints A B C D K L M N = Set.range (dodecPts A B C D K L M N) := by
  ext z
  constructor
  · intro hz
    simp only [twelveMidpoints, Set.mem_ofPred_eq] at hz
    rcases hz with h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, by rw [h]; rfl⟩
    · exact ⟨3, by rw [h]; rfl⟩
    · exact ⟨6, by rw [h]; rfl⟩
    · exact ⟨9, by rw [h]; rfl⟩
    · exact ⟨2, by rw [h]; rfl⟩
    · exact ⟨7, by rw [h]; rfl⟩
    · exact ⟨5, by rw [h]; rfl⟩
    · exact ⟨10, by rw [h]; rfl⟩
    · exact ⟨8, by rw [h]; rfl⟩
    · exact ⟨1, by rw [h]; rfl⟩
    · exact ⟨11, by rw [h]; rfl⟩
    · exact ⟨4, by rw [h]; rfl⟩
  · rintro ⟨r, rfl⟩
    fin_cases r <;> simp [twelveMidpoints, dodecPts]

public theorem imo_1977_p1 : statement := by
  intro A B C D K L M N hsq hK hL hM hN
  let d : Plane := B - A
  obtain ⟨ε, hε, hBform, hCform, hDform, hKform, hLform, hMform, hNform⟩ :=
    config_forms hsq hK hL hM hN
  have hε2 : ε ^ 2 = 1 := by
    rcases hε with h | h <;> rw [h] <;> norm_num
  have hd : d ≠ 0 := by
    dsimp [d]
    exact sub_ne_zero.mpr hsq.1
  let s : ℝ := Real.sqrt 3
  let O : Plane := O0 A d ε
  let v : Plane := v0 s ε d
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hB' : B = B0 A d := by simpa [d] using hBform
  have hC' : C = C0 A d ε := by simpa [d] using hCform
  have hD' : D = D0 A d ε := by simpa [d] using hDform
  have hK' : K = K0 A d s ε := by simpa [d, s] using hKform
  have hL' : L = L0 A d s ε := by simpa [d, s] using hLform
  have hM' : M = M0 A d s ε := by simpa [d, s] using hMform
  have hN' : N = N0 A d s ε := by simpa [d, s] using hNform
  have hmid : ∀ r : Fin 12,
      dodecPts A B C D K L M N r = O + v * (lam0 s ε) ^ (r : ℕ) := by
    intro r
    have h := midpoint_identities A d s ε hs hε2 r
    rw [← hB', ← hC', ← hD', ← hK', ← hL', ← hM', ← hN'] at h
    exact h
  have hv : v ≠ 0 := by
    have hs_ne : s ≠ 1 := by
      intro h
      have h3 : s ^ 2 = 3 := hs
      rw [h] at h3
      norm_num at h3
    have hcoef : ((s - 1) / 4 : ℝ) ≠ 0 := by
      apply div_ne_zero
      · exact sub_ne_zero.mpr hs_ne
      · norm_num
    have hfac : (-1 + (ε : ℂ) * Complex.I) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    dsimp [v, v0]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hcoef) hfac) hd
  have hSrange : twelveMidpoints A B C D K L M N =
      Set.range (fun r : Fin 12 => O + v * (lam0 s ε) ^ (r : ℕ)) := by
    rw [twelveMidpoints_eq_range]
    ext z
    constructor
    · rintro ⟨r, hz⟩
      exact ⟨r, (hmid r).symm.trans hz⟩
    · rintro ⟨r, hz⟩
      exact ⟨r, (hmid r).trans hz⟩
  have hExpRange :
      Set.range (fun r : Fin 12 => O + v * (lam0 s ε) ^ (r : ℕ)) =
        Set.range (fun k : Fin 12 =>
          O + v * Complex.exp (((2 * Real.pi * (k : ℕ) / 12 : ℝ) : ℂ) * Complex.I)) := by
    rcases hε with rfl | rfl
    · congr 1
      funext r
      rw [exp_eq_lam_pos r]
    · have hfun : (fun r : Fin 12 => O + v * (lam0 s (-1)) ^ (r : ℕ)) =
          (fun r : Fin 12 => O + v * Complex.exp
            (((2 * Real.pi * (revIdx r : ℕ) / 12 : ℝ) : ℂ) * Complex.I)) := by
        funext r
        rw [lam_neg_pow_eq_exp r]
      rw [hfun]
      ext z
      constructor
      · rintro ⟨r, rfl⟩
        exact ⟨revIdx r, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨revIdx k, ?_⟩
        dsimp only
        rw [revIdx_involutive k]
  refine ⟨O, v, hv, ?_⟩
  rw [hSrange, hExpRange]
  ext z
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm⟩

end Imo1977P1
