/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2010/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2010P4` -> `Imo2010P4`; `public theorem main`
-> `public theorem imo_2010_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

open scoped InnerProductSpace

namespace Imo2010P4

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The dot product of two vectors in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- Strict membership in the triangle with vertices `A`, `B`, `C`, expressed by
positive barycentric coordinates. -/
@[expose] public def strictlyInside (P A B C : Plane) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P = α • A + β • B + γ • C

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧ dist O A = dist O B ∧ dist O B = dist O C

/-- `R` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q R : Plane) : Prop :=
  ∃ t : ℝ, R = P + t • (Q - P)

/-- The line through `S` and `C` is the tangent to the circumcircle at `C`:
the direction `S - C` is perpendicular to the radius `C - O`. -/
@[expose] public noncomputable def isTangentAt (O C S : Plane) : Prop :=
  dot (S - C) (C - O) = 0

/-- Complete statement of IMO 2010 Problem 4, in the coordinate model of the
Euclidean plane.

`ABC` is a non-collinear triangle with circumcentre `O` and internal point `P`.
The lines `AP`, `BP`, `CP` meet the circumcircle again at `K`, `L`, `M`,
encoded by `K` on line `AP`, `K ≠ A`, and `dist O K = dist O A` (and similarly
for `L` and `M`). The point `S` lies on line `AB` and line `CS` is the tangent
at `C`; the hypothesis is `SC = SP`. The conclusion is `MK = ML`.

The existence of the finite intersection point `S` on `AB` implicitly excludes
the isosceles case `CA = CB`, in which the tangent at `C` is parallel to `AB`;
this matches the official configuration. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C O P K L M S : Plane,
    noncollinear A B C →
    strictlyInside P A B C →
    isCircumcenter O A B C →
    onLine A P K →
    K ≠ A →
    dist O K = dist O A →
    onLine B P L →
    L ≠ B →
    dist O L = dist O B →
    onLine C P M →
    M ≠ C →
    dist O M = dist O C →
    onLine A B S →
    isTangentAt O C S →
    dist S C = dist S P →
    dist M K = dist M L


/-! ### Proof-stage auxiliary lemmas -/

/-- The coordinate `dot` product is the real inner product on the plane. -/
private lemma dot_eq_inner (u v : Plane) : dot u v = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [dot, Fin.sum_univ_two]
  ring

/-- The squared distance is the `dot` product of the difference vector. -/
private lemma dot_self_eq_dist_sq (X Y : Plane) :
    dot (X - Y) (X - Y) = dist X Y ^ 2 := by
  rw [dot_eq_inner, dist_eq_norm, ← real_inner_self_eq_norm_sq]

private lemma dot_comm' (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp [dot]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp [dot]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp [dot]; ring

private lemma dot_smul_left (t : ℝ) (u v : Plane) : dot (t • u) v = t * dot u v := by
  simp [dot]; ring

private lemma dot_smul_right (t : ℝ) (u v : Plane) : dot u (t • v) = t * dot u v := by
  simp [dot]; ring

private lemma dot_sub_self_sq (x y : Plane) :
    dot (x - y) (x - y) = dot x x - 2 * dot x y + dot y y := by
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm' y x]
  ring

private lemma dist_eq_of_dot_sq_eq {X Y X' Y' : Plane}
    (h : dot (X - Y) (X - Y) = dot (X' - Y') (X' - Y')) :
    dist X Y = dist X' Y' := by
  have hsq : dist X Y ^ 2 = dist X' Y' ^ 2 := by
    rw [← dot_self_eq_dist_sq X Y, ← dot_self_eq_dist_sq X' Y', h]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

/-- The squared `dot` product of a difference with itself, written via `O`. -/
private lemma dist_sq_via_O (X Y O : Plane) :
    dist X Y ^ 2 = dot (X - O) (X - O) - 2 * dot (X - O) (Y - O) + dot (Y - O) (Y - O) := by
  rw [← dot_self_eq_dist_sq X Y]
  have h : X - Y = (X - O) - (Y - O) := by abel
  rw [h, dot_sub_self_sq]

/-- The power-of-a-point factor: if `K ≠ A` is the second intersection of line
`AP` with the circumcircle of centre `O`, then `P - K` is a multiple of `P - A`,
and the multiple is `(OP² - OA²) / |PA|²`. -/
private lemma circle_second_factor {O A P K : Plane}
    (hOn : onLine A P K) (hne : K ≠ A) (hcirc : dist O K = dist O A) :
    P - K = ((dist O P ^ 2 - dist O A ^ 2) / dot (P - A) (P - A)) • (P - A) := by
  obtain ⟨t, ht⟩ := hOn
  have ht0 : t ≠ 0 := by
    intro h0
    apply hne
    rw [ht, h0]
    simp
  have hPAne : P - A ≠ 0 := by
    intro h
    have hPA : P = A := sub_eq_zero.mp h
    apply hne
    rw [ht, hPA]
    simp
  have hDpos : 0 < dot (P - A) (P - A) := by
    rw [dot_self_eq_dist_sq P A]
    exact pow_pos (dist_pos.mpr (sub_ne_zero.mp hPAne)) 2
  have hPK : P - K = (1 - t) • (P - A) := by
    rw [ht]
    module
  have hKO : K - O = (A - O) + t • (P - A) := by
    rw [ht]
    abel
  have hKsq : dot (K - O) (K - O) = dist O K ^ 2 := by
    rw [dot_self_eq_dist_sq K O, dist_comm]
  have hAsq : dot (A - O) (A - O) = dist O A ^ 2 := by
    rw [dot_self_eq_dist_sq A O, dist_comm]
  have hcirc2 : dot (K - O) (K - O) = dot (A - O) (A - O) := by
    rw [hKsq, hAsq, hcirc]
  have hexp : dot (K - O) (K - O) =
      dot (A - O) (A - O) + 2 * t * dot (A - O) (P - A) +
        t ^ 2 * dot (P - A) (P - A) := by
    rw [hKO]
    simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
    rw [dot_comm' (P - A) (A - O)]
    ring
  have hrel : 2 * dot (A - O) (P - A) + t * dot (P - A) (P - A) = 0 := by
    have hfac : t * (2 * dot (A - O) (P - A) + t * dot (P - A) (P - A)) = 0 := by
      linear_combination -hexp + hcirc2
    exact (mul_eq_zero.mp hfac).resolve_left ht0
  have hPeq : dist O P ^ 2 = dot (P - O) (P - O) := by
    rw [dot_self_eq_dist_sq P O, dist_comm]
  have hPvec : P - O = (A - O) + (P - A) := by abel
  have hdot : dot (P - A) (P - K) = dist O P ^ 2 - dist O A ^ 2 := by
    rw [hPK, dot_smul_right, hPeq, hPvec, ← hAsq]
    simp only [dot_add_left, dot_add_right]
    rw [dot_comm' (P - A) (A - O)]
    linear_combination -hrel
  have hone : 1 - t = (dist O P ^ 2 - dist O A ^ 2) / dot (P - A) (P - A) := by
    rw [eq_div_iff (ne_of_gt hDpos)]
    rw [hPK, dot_smul_right] at hdot
    exact hdot
  rw [hPK, hone]


/-- The real algebraic heart of the tangent/`SC = SP` condition. -/
private lemma tangent_key_real (u v α β p2 R2 lam : ℝ)
    (h1 : (1 - lam) * u + lam * v = R2)
    (h2 : 2 * ((1 - lam) * α + lam * β) = p2 + R2) :
    (p2 - 2 * α + R2) * (R2 - v) = (p2 - 2 * β + R2) * (R2 - u) := by
  linear_combination -(u - v) * h2 - 2 * (β - α) * h1

/-- From `S ∈ AB`, `CS` tangent at `C`, and `SC = SP`, deduce
`PA² · CB² = PB² · CA²`. -/
private lemma p4_tangent_key {O A B C P S : Plane}
    (hO : isCircumcenter O A B C) (hOn : onLine A B S)
    (htan : isTangentAt O C S) (hsp : dist S C = dist S P) :
    dist P A ^ 2 * dist C B ^ 2 = dist P B ^ 2 * dist C A ^ 2 := by
  obtain ⟨_, hAB, hBC⟩ := hO
  have hAC : dist O A = dist O C := hAB.trans hBC
  let a : Plane := A - O
  let b : Plane := B - O
  let c : Plane := C - O
  let p : Plane := P - O
  let s : Plane := S - O
  let R2 : ℝ := dot a a
  have ha : dot a a = R2 := rfl
  have hb : dot b b = R2 := by
    have h1 : dot b b = dist O B ^ 2 := by
      rw [dot_self_eq_dist_sq B O, dist_comm]
    have h2 : dot a a = dist O A ^ 2 := by
      rw [dot_self_eq_dist_sq A O, dist_comm]
    rw [h1, ← hAB, ← h2]
  have hc : dot c c = R2 := by
    have h1 : dot c c = dist O C ^ 2 := by
      rw [dot_self_eq_dist_sq C O, dist_comm]
    have h2 : dot a a = dist O A ^ 2 := by
      rw [dot_self_eq_dist_sq A O, dist_comm]
    rw [h1, ← hAC, ← h2]
  obtain ⟨lam, hS⟩ := hOn
  have hs : s = (1 - lam) • a + lam • b := by
    dsimp [s, a, b]
    rw [hS]
    module
  have hSC : S - C = s - c := by dsimp [s, c]; abel
  have hSP : S - P = s - p := by dsimp [s, p]; abel
  -- Tangent: `s · c = R²`.
  have hsc : dot s c = R2 := by
    have h := htan
    unfold isTangentAt at h
    rw [hSC] at h
    rw [dot_sub_left] at h
    rw [hc] at h
    linarith
  -- `SC = SP`: `2 s · p = |p|² + R²`.
  have hsp2 : dot (s - c) (s - c) = dot (s - p) (s - p) := by
    rw [← hSC, ← hSP, dot_self_eq_dist_sq S C, dot_self_eq_dist_sq S P, hsp]
  have hsp_dot : 2 * dot s p = dot p p + R2 := by
    have h1 := hsp2
    rw [dot_sub_self_sq s c] at h1
    rw [dot_sub_self_sq s p] at h1
    rw [hsc, hc] at h1
    linarith
  -- Rewrite in terms of `a` and `b`.
  have hsc_ab : (1 - lam) * dot a c + lam * dot b c = R2 := by
    have h := hsc
    rw [hs, dot_add_left, dot_smul_left, dot_smul_left] at h
    exact h
  have hsp_ab : 2 * ((1 - lam) * dot a p + lam * dot b p) = dot p p + R2 := by
    have h := hsp_dot
    rw [hs, dot_add_left, dot_smul_left, dot_smul_left] at h
    exact h
  have hkey := tangent_key_real (dot a c) (dot b c) (dot a p) (dot b p)
    (dot p p) R2 lam hsc_ab hsp_ab
  -- Convert back to distances.
  have hPA2 : dist P A ^ 2 = dot p p - 2 * dot a p + R2 := by
    rw [dist_sq_via_O P A O, dot_comm' (P - O) (A - O)]
  have hPB2 : dist P B ^ 2 = dot p p - 2 * dot b p + R2 := by
    rw [dist_sq_via_O P B O, dot_comm' (P - O) (B - O)]
    change dot p p - 2 * dot b p + dot b b = dot p p - 2 * dot b p + R2
    rw [hb]
  have hCB2 : dist C B ^ 2 = 2 * (R2 - dot b c) := by
    rw [dist_sq_via_O C B O, dot_comm' (C - O) (B - O)]
    change dot c c - 2 * dot b c + dot b b = 2 * (R2 - dot b c)
    rw [hc, hb]
    ring
  have hCA2 : dist C A ^ 2 = 2 * (R2 - dot a c) := by
    rw [dist_sq_via_O C A O, dot_comm' (C - O) (A - O)]
    change dot c c - 2 * dot a c + dot a a = 2 * (R2 - dot a c)
    rw [hc, ha]
    ring
  rw [hPA2, hPB2, hCB2, hCA2]
  linear_combination 2 * hkey

/-- Abstract second-intersection algebra: if `P - K = cK • (P-A)` and
`P - M = cM • (P-C)` with `cK·PA² = cM·PC² = π`, then
`MK² · PA² · PC² = π² · AC²`. -/
private lemma second_algebra (cK cM PA2 PC2 D π AC2 : ℝ)
    (hK : cK * PA2 = π) (hM : cM * PC2 = π)
    (hD : 2 * D = PA2 + PC2 - AC2) :
    (cK ^ 2 * PA2 + cM ^ 2 * PC2 - 2 * cK * cM * D) * PA2 * PC2 = π ^ 2 * AC2 := by
  have hKM : (cK * PA2 - π) * (cM * PC2 - π) = 0 := by rw [hK, hM]; ring
  linear_combination
    ((cK - cM) * PA2 * PC2 + cM * PC2 * AC2) * hK
    + ((cM - cK) * PA2 * PC2 + cK * PA2 * AC2) * hM
    - (cK * cM * PA2 * PC2) * hD
    - AC2 * hKM

/-- The `MK²` formula from the power-of-a-point relations. -/
private lemma dist_sq_mul_second {O A C P K M : Plane}
    (hR : dist O A = dist O C)
    (hK : onLine A P K) (hKne : K ≠ A) (hKc : dist O K = dist O A)
    (hM : onLine C P M) (hMne : M ≠ C) (hMc : dist O M = dist O C) :
    dist M K ^ 2 * dot (P - A) (P - A) * dot (P - C) (P - C)
      = (dist O P ^ 2 - dist O A ^ 2) ^ 2 * dist A C ^ 2 := by
  let dA : Plane := P - A
  let dC : Plane := P - C
  let PA2 : ℝ := dot dA dA
  let PC2 : ℝ := dot dC dC
  let π : ℝ := dist O P ^ 2 - dist O A ^ 2
  let cK : ℝ := π / PA2
  let cM : ℝ := π / PC2
  have hPAne : P - A ≠ 0 := by
    intro h
    have hPA : P = A := sub_eq_zero.mp h
    obtain ⟨t, ht⟩ := hK
    apply hKne
    rw [ht, hPA]
    simp
  have hPA2pos : 0 < PA2 := by
    dsimp only [PA2, dA]
    rw [dot_self_eq_dist_sq P A]
    exact pow_pos (dist_pos.mpr (sub_ne_zero.mp hPAne)) 2
  have hPCne : P - C ≠ 0 := by
    intro h
    have hPC : P = C := sub_eq_zero.mp h
    obtain ⟨t, ht⟩ := hM
    apply hMne
    rw [ht, hPC]
    simp
  have hPC2pos : 0 < PC2 := by
    dsimp only [PC2, dC]
    rw [dot_self_eq_dist_sq P C]
    exact pow_pos (dist_pos.mpr (sub_ne_zero.mp hPCne)) 2
  have hPA2ne : PA2 ≠ 0 := ne_of_gt hPA2pos
  have hPC2ne : PC2 ≠ 0 := ne_of_gt hPC2pos
  have hKf : P - K = cK • dA := by
    dsimp only [cK, PA2, dA, π]
    exact circle_second_factor hK hKne hKc
  have hMf : P - M = cM • dC := by
    dsimp only [cM, PC2, dC, π]
    rw [hR]
    exact circle_second_factor hM hMne hMc
  have hKrel : cK * PA2 = π := by
    dsimp only [cK]
    field_simp [hPA2ne]
  have hMrel : cM * PC2 = π := by
    dsimp only [cM]
    field_simp [hPC2ne]
  have hMK : M - K = cK • dA - cM • dC := by
    have h : M - K = (P - K) - (P - M) := by abel
    rw [h, hKf, hMf]
  have hMKsq : dist M K ^ 2 =
      cK ^ 2 * PA2 + cM ^ 2 * PC2 - 2 * cK * cM * dot dA dC := by
    rw [← dot_self_eq_dist_sq M K, hMK]
    rw [dot_sub_self_sq (cK • dA) (cM • dC)]
    simp only [dot_smul_left, dot_smul_right]
    ring
  have hDrel : 2 * dot dA dC = PA2 + PC2 - dist A C ^ 2 := by
    have h : dA - dC = C - A := by dsimp [dA, dC]; abel
    have h1 := dot_self_eq_dist_sq C A
    rw [← h] at h1
    rw [dot_sub_self_sq] at h1
    rw [dist_comm C A] at h1
    dsimp only [PA2, PC2]
    linarith
  have hmain := second_algebra cK cM PA2 PC2 (dot dA dC) π (dist A C ^ 2)
    hKrel hMrel hDrel
  rw [hMKsq]
  dsimp only [PA2, PC2, dA, dC, π] at hmain ⊢
  exact hmain

public theorem imo_2010_p4 : statement := by
  intro A B C O P K L M S hnc hP hO hK hKne hKc hL hLne hLc hM hMne hMc hS htan hsp
  have hAB : dist O A = dist O B := hO.2.1
  have hBC : dist O B = dist O C := hO.2.2
  have hAC : dist O A = dist O C := hAB.trans hBC
  -- `P` differs from each vertex, since otherwise the second intersection would
  -- coincide with the vertex.
  have hPneA : P ≠ A := by
    intro hPA
    obtain ⟨t, ht⟩ := hK
    apply hKne
    rw [ht, hPA]
    simp
  have hPneB : P ≠ B := by
    intro hPB
    obtain ⟨t, ht⟩ := hL
    apply hLne
    rw [ht, hPB]
    simp
  have hPneC : P ≠ C := by
    intro hPC
    obtain ⟨t, ht⟩ := hM
    apply hMne
    rw [ht, hPC]
    simp
  let PA2 : ℝ := dot (P - A) (P - A)
  let PB2 : ℝ := dot (P - B) (P - B)
  let PC2 : ℝ := dot (P - C) (P - C)
  have hPA2pos : 0 < PA2 := by
    dsimp only [PA2]
    rw [dot_self_eq_dist_sq P A]
    exact pow_pos (dist_pos.mpr hPneA) 2
  have hPB2pos : 0 < PB2 := by
    dsimp only [PB2]
    rw [dot_self_eq_dist_sq P B]
    exact pow_pos (dist_pos.mpr hPneB) 2
  have hPC2pos : 0 < PC2 := by
    dsimp only [PC2]
    rw [dot_self_eq_dist_sq P C]
    exact pow_pos (dist_pos.mpr hPneC) 2
  have hPAeq : PA2 = dist P A ^ 2 := by
    dsimp only [PA2]; exact dot_self_eq_dist_sq P A
  have hPBeq : PB2 = dist P B ^ 2 := by
    dsimp only [PB2]; exact dot_self_eq_dist_sq P B
  -- The tangent/`SC = SP` condition gives `PA² · CB² = PB² · CA²`.
  have hkey := p4_tangent_key hO hS htan hsp
  rw [dist_comm C A] at hkey
  have hkey' : PA2 * dist C B ^ 2 = PB2 * dist A C ^ 2 := by
    rw [hPAeq, hPBeq]
    exact hkey
  -- Squared-distance formulas from the power of `P`.
  have hMK := dist_sq_mul_second (O := O) (A := A) (C := C) (P := P) (K := K) (M := M)
    hAC hK hKne hKc hM hMne hMc
  change dist M K ^ 2 * PA2 * PC2 =
    (dist O P ^ 2 - dist O A ^ 2) ^ 2 * dist A C ^ 2 at hMK
  have hML := dist_sq_mul_second (O := O) (A := B) (C := C) (P := P) (K := L) (M := M)
    hBC hL hLne hLc hM hMne hMc
  rw [← hAB, dist_comm B C] at hML
  change dist M L ^ 2 * PB2 * PC2 =
    (dist O P ^ 2 - dist O A ^ 2) ^ 2 * dist C B ^ 2 at hML
  have hsqeq : dist M K ^ 2 = dist M L ^ 2 := by
    have hFpos : 0 < PA2 * PB2 * PC2 := mul_pos (mul_pos hPA2pos hPB2pos) hPC2pos
    apply mul_right_cancel₀ (ne_of_gt hFpos)
    linear_combination PB2 * hMK - PA2 * hML
      - (dist O P ^ 2 - dist O A ^ 2) ^ 2 * hkey'
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsqeq

end Imo2010P4
