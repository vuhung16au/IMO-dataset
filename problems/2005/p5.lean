/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2005/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2005P5` -> `Imo2005P5`; `public theorem main`
-> `public theorem imo_2005_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

namespace Imo2005P5

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The point `X` lies strictly inside the segment `PQ`. This excludes the
endpoint cases in which `EF` would coincide with `BD` or `AC` and the
circumcircle of `PQR` would not be defined. -/
@[expose] public def onOpenSegment (P Q X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • P + t • Q

/-- `X` lies on the line through the distinct points `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  P ≠ Q ∧ cross (Q - P) (X - P) = 0

/-- The signed turn at `Q` along the polygonal path `P, Q, R`. -/
@[expose] public def turn (P Q R : Plane) : ℝ :=
  cross (Q - P) (R - Q)

/-- The four points `A, B, C, D` are the vertices of a strictly convex
quadrilateral in this cyclic order: all four consecutive turns have the same
nonzero sign. -/
@[expose] public def strictlyConvexQuadrilateral (A B C D : Plane) : Prop :=
  (0 < turn A B C ∧ 0 < turn B C D ∧ 0 < turn C D A ∧ 0 < turn D A B) ∨
    (turn A B C < 0 ∧ turn B C D < 0 ∧ turn C D A < 0 ∧ turn D A B < 0)

/-- The four points `P, Q, R, M` lie on a common circle. The circular form of
the predicate is used to express membership of `M` in the circumcircle of
`PQR` without choosing an explicit circumcentre formula. -/
@[expose] public def concyclic (P Q R M : Plane) : Prop :=
  ∃ O : Plane, ∃ r : ℝ, 0 < r ∧
    dist O P = r ∧ dist O Q = r ∧ dist O R = r ∧ dist O M = r

/-- Complete statement of IMO 2005 Problem 5.

`A, B, C, D` are a strictly convex quadrilateral, `BC = DA`, and the lines
`BC` and `DA` are not parallel. `P` is the intersection of the diagonals
`AC` and `BD`. For every choice of points `E` and `F` strictly inside `BC`
and `DA` with `BE = DF`, points `Q` and `R` are the intersections
`Q = BD ∩ EF` and `R = EF ∩ AC`. The statement says that there is a single
point `M`, different from `P`, which lies on the circumcircle of `PQR` for
every such choice of `E` and `F`. -/
@[expose] public def statement : Prop :=
  ∀ A B C D P : Plane,
    strictlyConvexQuadrilateral A B C D →
    dist B C = dist D A →
    cross (C - B) (D - A) ≠ 0 →
    onLine A C P →
    onLine B D P →
    ∃ M : Plane,
      M ≠ P ∧
        ∀ E F Q R : Plane,
          onOpenSegment B C E →
          onOpenSegment D A F →
          dist B E = dist D F →
          onLine B D Q →
          onLine E F Q →
          onLine E F R →
          onLine A C R →
          concyclic P Q R M

private def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

private def normSq (u : Plane) : ℝ :=
  u 0 ^ 2 + u 1 ^ 2

private lemma dist_sq_eq (P Q : Plane) : dist P Q ^ 2 = normSq (P - Q) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs, normSq]

private lemma normSq_nonneg (u : Plane) : 0 ≤ normSq u := by
  dsimp only [normSq]
  positivity

private lemma normSq_eq_zero_iff (u : Plane) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    dsimp only [normSq] at h
    have h0 : u 0 = 0 := by
      have : u 0 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), h]
      exact sq_eq_zero_iff.mp this
    have h1 : u 1 = 0 := by
      have : u 1 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), h]
      exact sq_eq_zero_iff.mp this
    ext i
    fin_cases i <;> assumption
  · intro h
    subst h
    simp [normSq]

private lemma dist_eq_of_normSq {O P : Plane} {r : ℝ} (hr : 0 < r)
    (h : normSq (O - P) = r ^ 2) : dist O P = r := by
  have hd : dist O P ^ 2 = r ^ 2 := by rw [dist_sq_eq, h]
  nlinarith [dist_nonneg (x := O) (y := P)]

private def rot (c s : ℝ) (v : Plane) : Plane :=
  !₂[c * v 0 - s * v 1, s * v 0 + c * v 1]

private lemma rot_0 (c s : ℝ) (v : Plane) : rot c s v 0 = c * v 0 - s * v 1 := rfl
private lemma rot_1 (c s : ℝ) (v : Plane) : rot c s v 1 = s * v 0 + c * v 1 := rfl

private lemma rot_sub (c s : ℝ) (u v : Plane) :
    rot c s (u - v) = rot c s u - rot c s v := by
  ext i
  fin_cases i
  · change c * (u 0 - v 0) - s * (u 1 - v 1) = (c * u 0 - s * u 1) - (c * v 0 - s * v 1)
    ring
  · change s * (u 0 - v 0) + c * (u 1 - v 1) = (s * u 0 + c * u 1) - (s * v 0 + c * v 1)
    ring

private lemma rot_linear_comb (c s t : ℝ) (u v : Plane) :
    rot c s ((1 - t) • u + t • v) = (1 - t) • rot c s u + t • rot c s v := by
  ext i
  fin_cases i
  · change c * ((1 - t) * u 0 + t * v 0) - s * ((1 - t) * u 1 + t * v 1) =
      (1 - t) * (c * u 0 - s * u 1) + t * (c * v 0 - s * v 1)
    ring
  · change s * ((1 - t) * u 0 + t * v 0) + c * ((1 - t) * u 1 + t * v 1) =
      (1 - t) * (s * u 0 + c * u 1) + t * (s * v 0 + c * v 1)
    ring

private lemma rot_smul (c s k : ℝ) (u : Plane) :
    rot c s (k • u) = k • rot c s u := by
  ext i
  fin_cases i
  · change c * (k * u 0) - s * (k * u 1) = k * (c * u 0 - s * u 1)
    ring
  · change s * (k * u 0) + c * (k * u 1) = k * (s * u 0 + c * u 1)
    ring

private lemma rot_zero (c s : ℝ) : rot c s 0 = 0 := by
  ext i
  fin_cases i <;> simp [rot]

private def lForm (c s : ℝ) (x z : Plane) : ℝ :=
  ((1 + c) * x 0 - s * x 1) * z 0 + (s * x 0 + (1 + c) * x 1) * z 1 - (1 + c) * normSq x

private lemma lForm_eq_zero_of_cross (c s : ℝ) (hs : s ≠ 0) (hc : c ^ 2 + s ^ 2 = 1)
    (x z : Plane) (hcross : cross (rot c s x - x) (z - x) = 0) :
    lForm c s x z = 0 := by
  have hid : s * lForm c s x z + (1 + c) * cross (rot c s x - x) (z - x) =
      (c ^ 2 + s ^ 2 - 1) * (x 0 * z 1 - x 1 * z 0) := by
    dsimp only [lForm, cross, normSq]
    change s * (((1 + c) * x 0 - s * x 1) * z 0 + (s * x 0 + (1 + c) * x 1) * z 1 -
        (1 + c) * (x 0 ^ 2 + x 1 ^ 2)) +
      (1 + c) * (((c * x 0 - s * x 1) - x 0) * (z 1 - x 1) -
        ((s * x 0 + c * x 1) - x 1) * (z 0 - x 0)) =
      (c ^ 2 + s ^ 2 - 1) * (x 0 * z 1 - x 1 * z 0)
    ring
  rw [hc, hcross] at hid
  have hmul : s * lForm c s x z = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hs

private lemma conic_circle_identity (c s t : ℝ) (hc : c ^ 2 + s ^ 2 = 1)
    (a d f z : Plane) (hf : f = (1 - t) • d + t • a) :
    let α := normSq f * cross a d
    let β := normSq a * cross d f
    let γ := normSq d * cross f a
    let K := -2 * (1 + c) * t * (1 - t) * (cross a d) ^ 3
    let ax (x : Plane) := (1 + c) * x 0 - s * x 1
    let ay (x : Plane) := s * x 0 + (1 + c) * x 1
    let ac (x : Plane) := -(1 + c) * normSq x
    let L0 := α * (ax a * ac d + ax d * ac a) + β * (ax d * ac f + ax f * ac d) +
      γ * (ax f * ac a + ax a * ac f)
    let L1 := α * (ay a * ac d + ay d * ac a) + β * (ay d * ac f + ay f * ac d) +
      γ * (ay f * ac a + ay a * ac f)
    α * lForm c s a z * lForm c s d z + β * lForm c s d z * lForm c s f z +
        γ * lForm c s f z * lForm c s a z =
      K * normSq z + L0 * z 0 + L1 * z 1 := by
  have hf0 : f 0 = (1 - t) * d 0 + t * a 0 := by rw [hf]; rfl
  have hf1 : f 1 = (1 - t) * d 1 + t * a 1 := by rw [hf]; rfl
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
  have hconst :
      (normSq f * cross a d) * (-(1 + c) * normSq a) * (-(1 + c) * normSq d) +
      (normSq a * cross d f) * (-(1 + c) * normSq d) * (-(1 + c) * normSq f) +
      (normSq d * cross f a) * (-(1 + c) * normSq f) * (-(1 + c) * normSq a) = 0 := by
    dsimp only [normSq, cross]; rw [hf0, hf1]; ring
  have hquad0 :
      (normSq f * cross a d) * ((1 + c) * a 0 - s * a 1) * ((1 + c) * d 0 - s * d 1) +
      (normSq a * cross d f) * ((1 + c) * d 0 - s * d 1) * ((1 + c) * f 0 - s * f 1) +
      (normSq d * cross f a) * ((1 + c) * f 0 - s * f 1) * ((1 + c) * a 0 - s * a 1) =
      -2 * (1 + c) * t * (1 - t) * (cross a d) ^ 3 := by
    dsimp only [normSq, cross]; rw [hf0, hf1]
    ring_nf
    simp only [hs2]
    ring
  have hquad1 :
      (normSq f * cross a d) * (s * a 0 + (1 + c) * a 1) * (s * d 0 + (1 + c) * d 1) +
      (normSq a * cross d f) * (s * d 0 + (1 + c) * d 1) * (s * f 0 + (1 + c) * f 1) +
      (normSq d * cross f a) * (s * f 0 + (1 + c) * f 1) * (s * a 0 + (1 + c) * a 1) =
      -2 * (1 + c) * t * (1 - t) * (cross a d) ^ 3 := by
    dsimp only [normSq, cross]; rw [hf0, hf1]
    ring_nf
    simp only [hs2]
    ring
  have hquad01 :
      (normSq f * cross a d) * (((1 + c) * a 0 - s * a 1) * (s * d 0 + (1 + c) * d 1) +
        ((1 + c) * d 0 - s * d 1) * (s * a 0 + (1 + c) * a 1)) +
      (normSq a * cross d f) * (((1 + c) * d 0 - s * d 1) * (s * f 0 + (1 + c) * f 1) +
        ((1 + c) * f 0 - s * f 1) * (s * d 0 + (1 + c) * d 1)) +
      (normSq d * cross f a) * (((1 + c) * f 0 - s * f 1) * (s * a 0 + (1 + c) * a 1) +
        ((1 + c) * a 0 - s * a 1) * (s * f 0 + (1 + c) * f 1)) = 0 := by
    dsimp only [normSq, cross]; rw [hf0, hf1]
    ring_nf
  dsimp only [lForm, normSq] at *
  linear_combination (z 0 ^ 2) * hquad0 + (z 1 ^ 2) * hquad1 + (z 0 * z 1) * hquad01 + hconst

public theorem imo_2005_p5 : statement := by
  intro A B C D P hconv hdist hnonpar hPAC hPBD
  -- Basic nondegeneracy from hypotheses
  have hAC_ne : A ≠ C := hPAC.1
  have hBD_ne : B ≠ D := hPBD.1
  let dVec : Plane := A - D
  let bVec : Plane := C - B
  have hcross_db : cross dVec bVec ≠ 0 := by
    have : cross dVec bVec = cross (C - B) (D - A) := by
      dsimp only [cross, dVec, bVec]
      change (A 0 - D 0) * (C 1 - B 1) - (A 1 - D 1) * (C 0 - B 0) =
        (C 0 - B 0) * (D 1 - A 1) - (C 1 - B 1) * (D 0 - A 0)
      ring
    rw [this]
    exact hnonpar
  have hdVec_ne : dVec ≠ 0 := by
    intro h
    apply hcross_db
    rw [h]
    simp [cross]
  have hL2_pos : 0 < normSq dVec := by
    have h0 := normSq_nonneg dVec
    rcases eq_or_lt_of_le h0 with h | h
    · exfalso; exact hdVec_ne ((normSq_eq_zero_iff dVec).mp h.symm)
    · exact h
  have hL2_eq : normSq bVec = normSq dVec := by
    have hsq : dist B C ^ 2 = dist D A ^ 2 := by rw [hdist]
    rw [dist_sq_eq, dist_sq_eq] at hsq
    have h1 : normSq bVec = normSq (B - C) := by
      dsimp only [normSq, bVec]
      change (C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2 = (B 0 - C 0) ^ 2 + (B 1 - C 1) ^ 2
      ring
    have h2 : normSq dVec = normSq (D - A) := by
      dsimp only [normSq, dVec]
      change (A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2 = (D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2
      ring
    linarith
  -- Define rotation parameters (c, s) mapping dVec to bVec
  let L2 : ℝ := normSq dVec
  let c : ℝ := dot dVec bVec / L2
  let s : ℝ := cross dVec bVec / L2
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2_pos
  have hc2s2 : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    have hlag : dot dVec bVec ^ 2 + cross dVec bVec ^ 2 = normSq dVec * normSq bVec := by
      dsimp only [dot, cross, normSq]; ring
    rw [hL2_eq] at hlag
    change (dot dVec bVec / L2) ^ 2 + (cross dVec bVec / L2) ^ 2 = 1
    field_simp [hL2_ne]
    rw [hlag]
    dsimp only [L2]
    ring
  have hs_ne : s ≠ 0 := by
    dsimp only [s]
    exact div_ne_zero hcross_db hL2_ne
  have h1c_pos : 0 < 1 - c := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
    nlinarith [hc2s2]
  have h1pc_pos : 0 < 1 + c := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs_ne
    nlinarith [hc2s2]
  have hrot_dVec : rot c s dVec = bVec := by
    ext i
    fin_cases i
    · dsimp only [rot, c, s, dot, cross, L2]
      change (dVec 0 * bVec 0 + dVec 1 * bVec 1) / normSq dVec * dVec 0 -
          (dVec 0 * bVec 1 - dVec 1 * bVec 0) / normSq dVec * dVec 1 = bVec 0
      have hne : normSq dVec ≠ 0 := hL2_ne
      dsimp only [normSq] at hne ⊢
      field_simp [hne]
      ring
    · dsimp only [rot, c, s, dot, cross, L2]
      change (dVec 0 * bVec 1 - dVec 1 * bVec 0) / normSq dVec * dVec 0 +
          (dVec 0 * bVec 0 + dVec 1 * bVec 1) / normSq dVec * dVec 1 = bVec 1
      have hne : normSq dVec ≠ 0 := hL2_ne
      dsimp only [normSq] at hne ⊢
      field_simp [hne]
      ring
  -- Construct M as (I - rot)⁻¹ (C - rot A)
  let u : Plane := C - rot c s A
  let denom : ℝ := 2 * (1 - c)
  have hdenom_ne : denom ≠ 0 := by linarith
  let M : Plane := !₂[((1 - c) * u 0 - s * u 1) / denom, (s * u 0 + (1 - c) * u 1) / denom]
  have hCM : C - M = rot c s (A - M) := by
    have hcs : s ^ 2 = 1 - c ^ 2 := by linarith [hc2s2]
    rw [rot_sub]
    ext i
    fin_cases i
    · change C 0 - M 0 = rot c s A 0 - (c * M 0 - s * M 1)
      have hM0 : M 0 = ((1 - c) * u 0 - s * u 1) / denom := rfl
      have hM1 : M 1 = (s * u 0 + (1 - c) * u 1) / denom := rfl
      have hu0 : u 0 = C 0 - rot c s A 0 := rfl
      have hu1 : u 1 = C 1 - rot c s A 1 := rfl
      rw [hM0, hM1, hu0, hu1]
      field_simp [hdenom_ne]
      dsimp only [denom]
      ring_nf
      rw [hcs]
      ring
    · change C 1 - M 1 = rot c s A 1 - (s * M 0 + c * M 1)
      have hM0 : M 0 = ((1 - c) * u 0 - s * u 1) / denom := rfl
      have hM1 : M 1 = (s * u 0 + (1 - c) * u 1) / denom := rfl
      have hu0 : u 0 = C 0 - rot c s A 0 := rfl
      have hu1 : u 1 = C 1 - rot c s A 1 := rfl
      rw [hM0, hM1, hu0, hu1]
      field_simp [hdenom_ne]
      dsimp only [denom]
      ring_nf
      rw [hcs]
      ring
  have hBM : B - M = rot c s (D - M) := by
    have h1 : (D - M) = (A - M) - dVec := by
      dsimp only [dVec]; ext i; fin_cases i <;> simp
    have h2 : (B - M) = (C - M) - bVec := by
      dsimp only [bVec]; ext i; fin_cases i <;> simp
    rw [h1, h2, rot_sub, hCM, hrot_dVec]
  -- Prove M ≠ P
  have hMP_ne : M ≠ P := by
    intro hMP
    have hcrossP : cross (C - A) (P - A) = 0 := hPAC.2
    rw [← hMP] at hcrossP
    have hcrossM : cross (C - A) (M - A) = s * normSq (A - M) := by
      have hCA : C - A = (C - M) - (A - M) := by ext i; fin_cases i <;> simp
      rw [hCA, hCM]
      dsimp only [cross, normSq]
      change ((c * (A 0 - M 0) - s * (A 1 - M 1)) - (A 0 - M 0)) * (M 1 - A 1) -
          ((s * (A 0 - M 0) + c * (A 1 - M 1)) - (A 1 - M 1)) * (M 0 - A 0) =
        s * ((A 0 - M 0) ^ 2 + (A 1 - M 1) ^ 2)
      ring
    rw [hcrossM] at hcrossP
    have hnorm0 : normSq (A - M) = 0 := (mul_eq_zero.mp hcrossP).resolve_left hs_ne
    have hAM0 : A - M = 0 := (normSq_eq_zero_iff (A - M)).mp hnorm0
    have hCM0 : C - M = 0 := by rw [hCM, hAM0, rot_zero]
    apply hAC_ne
    have : A - C = (A - M) - (C - M) := by ext i; fin_cases i <;> simp
    rw [hAM0, hCM0, sub_zero] at this
    exact sub_eq_zero.mp this
  refine ⟨M, hMP_ne, ?_⟩
  -- Now consider arbitrary E, F, Q, R
  intro E F Q R hE hF hBE hQBD hQEF hREF hRAC
  rcases hE with ⟨tE, htE0, htE1, rfl⟩
  rcases hF with ⟨tF, htF0, htF1, rfl⟩
  -- Show tE = tF from dist B E = dist D F
  have ht_eq : tE = tF := by
    have hsq : dist B ((1 - tE) • B + tE • C) ^ 2 = dist D ((1 - tF) • D + tF • A) ^ 2 := by
      rw [hBE]
    rw [dist_sq_eq, dist_sq_eq] at hsq
    have h1 : normSq (B - ((1 - tE) • B + tE • C)) = tE ^ 2 * L2 := by
      dsimp only [L2]
      rw [← hL2_eq]
      dsimp only [normSq, bVec]
      change (B 0 - ((1 - tE) * B 0 + tE * C 0)) ^ 2 + (B 1 - ((1 - tE) * B 1 + tE * C 1)) ^ 2 =
        tE ^ 2 * ((C 0 - B 0) ^ 2 + (C 1 - B 1) ^ 2)
      ring
    have h2 : normSq (D - ((1 - tF) • D + tF • A)) = tF ^ 2 * L2 := by
      dsimp only [normSq, dVec, L2]
      change (D 0 - ((1 - tF) * D 0 + tF * A 0)) ^ 2 + (D 1 - ((1 - tF) * D 1 + tF * A 1)) ^ 2 =
        tF ^ 2 * ((A 0 - D 0) ^ 2 + (A 1 - D 1) ^ 2)
      ring
    rw [h1, h2] at hsq
    have htsq : tE ^ 2 = tF ^ 2 := mul_right_cancel₀ hL2_ne hsq
    nlinarith
  subst ht_eq
  -- Shift coordinates to M
  let a : Plane := A - M
  let d : Plane := D - M
  let f : Plane := (1 - tE) • d + tE • a
  let p : Plane := P - M
  let q : Plane := Q - M
  let r : Plane := R - M
  have hf_eq : (1 - tE) • D + tE • A - M = f := by
    ext i; fin_cases i
    · change (1 - tE) * D 0 + tE * A 0 - M 0 = (1 - tE) * (D 0 - M 0) + tE * (A 0 - M 0); ring
    · change (1 - tE) * D 1 + tE * A 1 - M 1 = (1 - tE) * (D 1 - M 1) + tE * (A 1 - M 1); ring
  have he_eq : (1 - tE) • B + tE • C - M = rot c s f := by
    have h1 : (1 - tE) • B + tE • C - M = (1 - tE) • (B - M) + tE • (C - M) := by
      ext i; fin_cases i
      · change (1 - tE) * B 0 + tE * C 0 - M 0 = (1 - tE) * (B 0 - M 0) + tE * (C 0 - M 0); ring
      · change (1 - tE) * B 1 + tE * C 1 - M 1 = (1 - tE) * (B 1 - M 1) + tE * (C 1 - M 1); ring
    rw [h1, hBM, hCM, ← rot_linear_comb]
  -- Prove cross a d ≠ 0 using strict convexity
  have hcross_ad : cross a d ≠ 0 := by
    intro hcad
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hb0 : B - M = 0 := by rw [hBM, show D - M = d from rfl, hd0, rot_zero]
      apply hBD_ne
      have : B - D = (B - M) - d := by ext i; fin_cases i <;> simp [d]
      rw [hb0, hd0, sub_zero] at this
      exact sub_eq_zero.mp this
    have hlam : ∃ lam : ℝ, a = lam • d := by
      by_cases hd0 : d 0 ≠ 0
      · refine ⟨a 0 / d 0, ?_⟩
        ext i; fin_cases i
        · change a 0 = (a 0 / d 0) * d 0; field_simp [hd0]
        · change a 1 = (a 0 / d 0) * d 1
          have hc0 : a 0 * d 1 - a 1 * d 0 = 0 := hcad
          field_simp [hd0]; linarith
      · have hd1 : d 1 ≠ 0 := by
          intro h1
          apply hd_ne
          ext i; fin_cases i <;> simp_all
        refine ⟨a 1 / d 1, ?_⟩
        ext i; fin_cases i
        · change a 0 = (a 1 / d 1) * d 0
          have hc0 : a 0 * d 1 - a 1 * d 0 = 0 := hcad
          field_simp [hd1]; linarith
        · change a 1 = (a 1 / d 1) * d 1; field_simp [hd1]
    rcases hlam with ⟨lam, hlam⟩
    have hsum : turn A B C + turn C D A = 0 := by
      have ha0 : A - M = lam • d := hlam
      have hc_rot : C - M = lam • rot c s d := by rw [hCM, show A - M = a from rfl, hlam, rot_smul]
      have hA : A 0 = M 0 + lam * d 0 ∧ A 1 = M 1 + lam * d 1 := by
        constructor
        · have : A 0 - M 0 = lam * d 0 := congr_fun (congr_arg WithLp.ofLp ha0) 0
          linarith
        · have : A 1 - M 1 = lam * d 1 := congr_fun (congr_arg WithLp.ofLp ha0) 1
          linarith
      have hD : D 0 = M 0 + d 0 ∧ D 1 = M 1 + d 1 := by
        constructor <;> dsimp only [d] <;> simp
      have hB : B 0 = M 0 + rot c s d 0 ∧ B 1 = M 1 + rot c s d 1 := by
        have hB0 : B 0 - M 0 = rot c s d 0 := congr_fun (congr_arg WithLp.ofLp hBM) 0
        have hB1 : B 1 - M 1 = rot c s d 1 := congr_fun (congr_arg WithLp.ofLp hBM) 1
        constructor <;> linarith
      have hC : C 0 = M 0 + lam * rot c s d 0 ∧ C 1 = M 1 + lam * rot c s d 1 := by
        have hC0 : C 0 - M 0 = lam * rot c s d 0 := congr_fun (congr_arg WithLp.ofLp hc_rot) 0
        have hC1 : C 1 - M 1 = lam * rot c s d 1 := congr_fun (congr_arg WithLp.ofLp hc_rot) 1
        constructor <;> linarith
      change ((B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0)) +
        ((D 0 - C 0) * (A 1 - D 1) - (D 1 - C 1) * (A 0 - D 0)) = 0
      rw [hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2]
      ring
    rcases hconv with ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩ <;> linarith
  -- Show lForm vanishes for the appropriate line incidences
  have hla_p : lForm c s a p = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 a p
    have : cross (rot c s a - a) (p - a) = cross (C - A) (P - A) := by
      have h1 : rot c s a - a = C - A := by
        rw [← hCM]; ext i; fin_cases i <;> simp [a]
      have h2 : p - a = P - A := by
        ext i; fin_cases i <;> simp [p, a]
      rw [h1, h2]
    rw [this]; exact hPAC.2
  have hld_p : lForm c s d p = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 d p
    have : cross (rot c s d - d) (p - d) = cross (B - D) (P - D) := by
      have h1 : rot c s d - d = B - D := by
        rw [← hBM]; ext i; fin_cases i <;> simp [d]
      have h2 : p - d = P - D := by
        ext i; fin_cases i <;> simp [p, d]
      rw [h1, h2]
    rw [this]
    have hPB : cross (D - B) (P - B) = 0 := hPBD.2
    change (B 0 - D 0) * (P 1 - D 1) - (B 1 - D 1) * (P 0 - D 0) = 0
    change (D 0 - B 0) * (P 1 - B 1) - (D 1 - B 1) * (P 0 - B 0) = 0 at hPB
    linear_combination -hPB
  have hld_q : lForm c s d q = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 d q
    have : cross (rot c s d - d) (q - d) = cross (B - D) (Q - D) := by
      have h1 : rot c s d - d = B - D := by
        rw [← hBM]; ext i; fin_cases i <;> simp [d]
      have h2 : q - d = Q - D := by
        ext i; fin_cases i <;> simp [q, d]
      rw [h1, h2]
    rw [this]
    have hQB : cross (D - B) (Q - B) = 0 := hQBD.2
    change (B 0 - D 0) * (Q 1 - D 1) - (B 1 - D 1) * (Q 0 - D 0) = 0
    change (D 0 - B 0) * (Q 1 - B 1) - (D 1 - B 1) * (Q 0 - B 0) = 0 at hQB
    linear_combination -hQB
  have hlf_q : lForm c s f q = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 f q
    have : cross (rot c s f - f) (q - f) = cross ((1 - tE) • B + tE • C - ((1 - tE) • D + tE • A))
        (Q - ((1 - tE) • D + tE • A)) := by
      have h1 : rot c s f - f = (1 - tE) • B + tE • C - ((1 - tE) • D + tE • A) := by
        rw [← he_eq, ← hf_eq]; ext i; fin_cases i <;> simp
      have h2 : q - f = Q - ((1 - tE) • D + tE • A) := by
        rw [← hf_eq]; ext i; fin_cases i <;> simp [q]
      rw [h1, h2]
    rw [this]
    have hQE : cross ((1 - tE) • D + tE • A - ((1 - tE) • B + tE • C))
        (Q - ((1 - tE) • B + tE • C)) = 0 := hQEF.2
    change ((1 - tE) * B 0 + tE * C 0 - ((1 - tE) * D 0 + tE * A 0)) *
        (Q 1 - ((1 - tE) * D 1 + tE * A 1)) -
      ((1 - tE) * B 1 + tE * C 1 - ((1 - tE) * D 1 + tE * A 1)) *
        (Q 0 - ((1 - tE) * D 0 + tE * A 0)) = 0
    change ((1 - tE) * D 0 + tE * A 0 - ((1 - tE) * B 0 + tE * C 0)) *
        (Q 1 - ((1 - tE) * B 1 + tE * C 1)) -
      ((1 - tE) * D 1 + tE * A 1 - ((1 - tE) * B 1 + tE * C 1)) *
        (Q 0 - ((1 - tE) * B 0 + tE * C 0)) = 0 at hQE
    linear_combination -hQE
  have hlf_r : lForm c s f r = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 f r
    have : cross (rot c s f - f) (r - f) = cross ((1 - tE) • B + tE • C - ((1 - tE) • D + tE • A))
        (R - ((1 - tE) • D + tE • A)) := by
      have h1 : rot c s f - f = (1 - tE) • B + tE • C - ((1 - tE) • D + tE • A) := by
        rw [← he_eq, ← hf_eq]; ext i; fin_cases i <;> simp
      have h2 : r - f = R - ((1 - tE) • D + tE • A) := by
        rw [← hf_eq]; ext i; fin_cases i <;> simp [r]
      rw [h1, h2]
    rw [this]
    have hRE : cross ((1 - tE) • D + tE • A - ((1 - tE) • B + tE • C))
        (R - ((1 - tE) • B + tE • C)) = 0 := hREF.2
    change ((1 - tE) * B 0 + tE * C 0 - ((1 - tE) * D 0 + tE * A 0)) *
        (R 1 - ((1 - tE) * D 1 + tE * A 1)) -
      ((1 - tE) * B 1 + tE * C 1 - ((1 - tE) * D 1 + tE * A 1)) *
        (R 0 - ((1 - tE) * D 0 + tE * A 0)) = 0
    change ((1 - tE) * D 0 + tE * A 0 - ((1 - tE) * B 0 + tE * C 0)) *
        (R 1 - ((1 - tE) * B 1 + tE * C 1)) -
      ((1 - tE) * D 1 + tE * A 1 - ((1 - tE) * B 1 + tE * C 1)) *
        (R 0 - ((1 - tE) * B 0 + tE * C 0)) = 0 at hRE
    linear_combination -hRE
  have hla_r : lForm c s a r = 0 := by
    apply lForm_eq_zero_of_cross c s hs_ne hc2s2 a r
    have : cross (rot c s a - a) (r - a) = cross (C - A) (R - A) := by
      have h1 : rot c s a - a = C - A := by
        rw [← hCM]; ext i; fin_cases i <;> simp [a]
      have h2 : r - a = R - A := by
        ext i; fin_cases i <;> simp [r, a]
      rw [h1, h2]
    rw [this]; exact hRAC.2
  -- Apply the conic-circle identity
  let α : ℝ := normSq f * cross a d
  let β : ℝ := normSq a * cross d f
  let γ : ℝ := normSq d * cross f a
  let K : ℝ := -2 * (1 + c) * tE * (1 - tE) * (cross a d) ^ 3
  let ax (x : Plane) : ℝ := (1 + c) * x 0 - s * x 1
  let ay (x : Plane) : ℝ := s * x 0 + (1 + c) * x 1
  let ac (x : Plane) : ℝ := -(1 + c) * normSq x
  let L0 : ℝ := α * (ax a * ac d + ax d * ac a) + β * (ax d * ac f + ax f * ac d) +
    γ * (ax f * ac a + ax a * ac f)
  let L1 : ℝ := α * (ay a * ac d + ay d * ac a) + β * (ay d * ac f + ay f * ac d) +
    γ * (ay f * ac a + ay a * ac f)
  have hK_ne : K ≠ 0 := by
    dsimp only [K]
    have h1 : 1 - tE ≠ 0 := by linarith
    have h2 : (cross a d) ^ 3 ≠ 0 := pow_ne_zero 3 hcross_ad
    have h3 : 1 + c ≠ 0 := ne_of_gt h1pc_pos
    have h4 : tE ≠ 0 := ne_of_gt htE0
    positivity
  -- Actually positivity proves ≠ 0? No, K has -2; use mul_ne_zero
  -- Let's replace positivity with mul_ne_zero
  have hid (z : Plane) :
      K * normSq z + L0 * z 0 + L1 * z 1 =
        α * lForm c s a z * lForm c s d z + β * lForm c s d z * lForm c s f z +
          γ * lForm c s f z * lForm c s a z :=
    (conic_circle_identity c s tE hc2s2 a d f z rfl).symm
  let o : Plane := !₂[-L0 / (2 * K), -L1 / (2 * K)]
  have ho_eq (z : Plane) (hz : α * lForm c s a z * lForm c s d z +
      β * lForm c s d z * lForm c s f z + γ * lForm c s f z * lForm c s a z = 0) :
      normSq (z - o) = normSq o := by
    have hquad := hid z
    rw [hz] at hquad
    have hcomp : K * (normSq (z - o) - normSq o) = K * normSq z + L0 * z 0 + L1 * z 1 := by
      dsimp only [normSq]
      have ho0 : o 0 = -L0 / (2 * K) := rfl
      have ho1 : o 1 = -L1 / (2 * K) := rfl
      change K * (((z 0 - o 0) ^ 2 + (z 1 - o 1) ^ 2) - (o 0 ^ 2 + o 1 ^ 2)) =
        K * (z 0 ^ 2 + z 1 ^ 2) + L0 * z 0 + L1 * z 1
      rw [ho0, ho1]
      field_simp [hK_ne]
      ring
    rw [hquad] at hcomp
    have hdiff : normSq (z - o) - normSq o = 0 := (mul_eq_zero.mp hcomp).resolve_left hK_ne
    linarith
  have ho_p : normSq (p - o) = normSq o := by
    apply ho_eq p
    rw [hla_p, hld_p]
    ring
  have ho_q : normSq (q - o) = normSq o := by
    apply ho_eq q
    rw [hld_q, hlf_q]
    ring
  have ho_r : normSq (r - o) = normSq o := by
    apply ho_eq r
    rw [hlf_r, hla_r]
    ring
  have ho_0 : normSq o > 0 := by
    have h0 := normSq_nonneg o
    rcases eq_or_lt_of_le h0 with h | h
    · exfalso
      have hoz : o = 0 := (normSq_eq_zero_iff o).mp h.symm
      rw [hoz, sub_zero] at ho_p
      have h00 : normSq 0 = 0 := by simp [normSq]
      rw [h00] at ho_p
      have hp0 : p = 0 := (normSq_eq_zero_iff p).mp ho_p
      apply hMP_ne
      have : P - M = 0 := hp0
      exact (sub_eq_zero.mp this).symm
    · exact h
  let O : Plane := M + o
  let rad : ℝ := Real.sqrt (normSq o)
  have hrad_pos : 0 < rad := Real.sqrt_pos.mpr ho_0
  have hrad_sq : rad ^ 2 = normSq o := Real.sq_sqrt (le_of_lt ho_0)
  refine ⟨O, rad, hrad_pos, ?_, ?_, ?_, ?_⟩
  · apply dist_eq_of_normSq hrad_pos
    rw [hrad_sq]
    have : O - P = -(p - o) := by ext i; fin_cases i <;> simp [O, p] <;> ring
    rw [this]
    have hneg : normSq (-(p - o)) = normSq (p - o) := by
      dsimp only [normSq]; change (-(p - o) 0) ^ 2 + (-(p - o) 1) ^ 2 = (p - o) 0 ^ 2 + (p - o) 1 ^ 2; ring
    rw [hneg, ho_p]
  · apply dist_eq_of_normSq hrad_pos
    rw [hrad_sq]
    have : O - Q = -(q - o) := by ext i; fin_cases i <;> simp [O, q] <;> ring
    rw [this]
    have hneg : normSq (-(q - o)) = normSq (q - o) := by
      dsimp only [normSq]; change (-(q - o) 0) ^ 2 + (-(q - o) 1) ^ 2 = (q - o) 0 ^ 2 + (q - o) 1 ^ 2; ring
    rw [hneg, ho_q]
  · apply dist_eq_of_normSq hrad_pos
    rw [hrad_sq]
    have : O - R = -(r - o) := by ext i; fin_cases i <;> simp [O, r] <;> ring
    rw [this]
    have hneg : normSq (-(r - o)) = normSq (r - o) := by
      dsimp only [normSq]; change (-(r - o) 0) ^ 2 + (-(r - o) 1) ^ 2 = (r - o) 0 ^ 2 + (r - o) 1 ^ 2; ring
    rw [hneg, ho_r]
  · apply dist_eq_of_normSq hrad_pos
    rw [hrad_sq]
    have : O - M = o := by ext i; fin_cases i <;> simp [O]
    rw [this]

end Imo2005P5
