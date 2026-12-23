/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1959/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1959P5` -> `Imo1959P5`; `public theorem main`
-> `public theorem imo_1959_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace Imo1959P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Rotation of a planar vector by `90°` counterclockwise. -/
@[expose] public noncomputable def rot90 (v : Plane) : Plane :=
  !₂[-v 1, v 0]

/-- The midpoint of `X` and `Y`. -/
@[expose] public noncomputable def midpoint (X Y : Plane) : Plane :=
  (1 / 2 : ℝ) • (X + Y)

/-- `X` lies in the interior of the segment `AB` (strictly between `A` and
`B`). -/
@[expose] public def onOpenSegment (A B X : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = A + t • (B - A)

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `ε` selects one of the two sides of `AB`. -/
@[expose] public def isSide (ε : ℝ) : Prop :=
  ε = 1 ∨ ε = -1

/-- The open segment with endpoints `X` and `Y`. -/
@[expose] public def openSegment (X Y : Plane) : Set Plane :=
  {R | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ R = X + t • (Y - X)}

/-- The limiting midpoint of `PQ` corresponding to `M = A`, namely
`R₁ = (1/4) • (3 • A + B + ε • rot90 (B - A))`. Equivalently, for
`M = A + t • (B - A)` the midpoint of `PQ` is
`(1/4) • (A + B + 2 • M + ε • rot90 (B - A))`, whose value at `t = 0` is
`R₁`; the formula is general and not a specialization. In coordinates
`A = (0,0)`, `B = (b,0)` and squares on the `ε` side,
`R₁ = (b/4, ε b/4)` (so `(b/4, b/4)` only when `ε = 1`). Both `R1` and `R2`
are translation-equivariant: replacing `A, B` by `A + T, B + T` translates
the endpoints by `T`. -/
@[expose] public noncomputable def R1 (A B : Plane) (ε : ℝ) : Plane :=
  (1 / 4 : ℝ) • (3 • A + B + ε • rot90 (B - A))

/-- The limiting midpoint of `PQ` corresponding to `M = B`, namely
`R₂ = (1/4) • (A + 3 • B + ε • rot90 (B - A))`. In coordinates
`A = (0,0)`, `B = (b,0)` and squares on the `ε` side,
`R₂ = (3b/4, ε b/4)` (so `(3b/4, b/4)` only when `ε = 1`). -/
@[expose] public noncomputable def R2 (A B : Plane) (ε : ℝ) : Plane :=
  (1 / 4 : ℝ) • (A + 3 • B + ε • rot90 (B - A))

/-- A configuration of IMO 1959 Problem 5: `M` is in the interior of `AB`, and
`AMCD` and `MBEF` are the squares built on the side of `AB` selected by
`ε ∈ {1, -1}`, with circumcentres `P` and `Q`.

The vertices are given in cyclic order by
`C = M + ε rot90(M - A)`, `D = A + ε rot90(M - A)` for the square `AMCD`, and
`E = B + ε rot90(B - M)`, `F = M + ε rot90(B - M)` for the square `MBEF`.
The centres are `P = midpoint A C` and `Q = midpoint M E`. -/
@[expose] public def squareConfig
    (A B M : Plane) (ε : ℝ) (C D E F P Q : Plane) : Prop :=
  isSide ε ∧
    onOpenSegment A B M ∧
      C = M + ε • rot90 (M - A) ∧
        D = A + ε • rot90 (M - A) ∧
          E = B + ε • rot90 (B - M) ∧
            F = M + ε • rot90 (B - M) ∧
              P = midpoint A C ∧
                Q = midpoint M E

/-- `N` is the second intersection (different from `M`) of the circumcircles
of the two squares with centres `P` and `Q`; the circles are those of radii
`PM` and `QM`. -/
@[expose] public noncomputable def isOtherCircleIntersection
    (P Q M N : Plane) : Prop :=
  N ≠ M ∧ dist P N = dist P M ∧ dist Q N = dist Q M

/-- `N'` is the unique intersection of the lines `AF` and `BC`. -/
@[expose] public def isLineIntersection (A F B C N' : Plane) : Prop :=
  onLine A F N' ∧ onLine B C N' ∧
    ∀ X : Plane, onLine A F X → onLine B C X → X = N'

/-- The locus of the midpoints of `PQ` as `M` varies over the interior of
`AB`, for a fixed side choice `ε`. -/
@[expose] public noncomputable def locus (A B : Plane) (ε : ℝ) : Set Plane :=
  {R | ∃ M C D E F P Q : Plane,
      squareConfig A B M ε C D E F P Q ∧ R = midpoint P Q}

/-- Complete statement of IMO 1959 Problem 5, all three parts (a)–(c).

For every distinct `A, B` and every side choice `ε ∈ {1, -1}`:

* (a) For every configuration, every second circle intersection `N`, and the
  line intersection `N'` of `AF` and `BC`, we have `N = N'`.
* (b) There exists a fixed point `S` (independent of `M`, and in fact
  independent of the configuration) such that `S` lies on the line `MN` for
  every admissible `M`.
* (c) The set of midpoints of `PQ`, as `M` runs over the open segment `AB`, is
  exactly the open segment from `R1` to `R2`, where `R1` and `R2` are the
  `M = A` and `M = B` limits of the midpoint of `PQ`:
  `R1 = (1/4) • (3 • A + B + ε • rot90 (B - A))` and
  `R2 = (1/4) • (A + 3 • B + ε • rot90 (B - A))`. In the specialization
  `A = (0,0)`, `B = (b,0)` these become `R1 = (b/4, ε b/4)` and
  `R2 = (3b/4, ε b/4)`; for `ε = 1` this is the familiar `(b/4, b/4)` to
  `(3b/4, b/4)`. The endpoints correspond to the limiting positions `M = A`
  and `M = B`; they are not attained because `M` is an interior point of
  `AB`.

The statement is invariant under reflecting the whole plane, which exchanges
the two choices of `ε`, so both sides of `AB` are covered. The square
configurations use `rot90`; the vertex order and centre formulas are given in
`squareConfig`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B : Plane, A ≠ B →
    ∀ ε : ℝ, isSide ε →
      (∀ M C D E F P Q N N' : Plane,
          squareConfig A B M ε C D E F P Q →
            isOtherCircleIntersection P Q M N →
              isLineIntersection A F B C N' →
                N = N') ∧
        (∃ S : Plane,
          ∀ M C D E F P Q N : Plane,
            squareConfig A B M ε C D E F P Q →
              isOtherCircleIntersection P Q M N →
                onLine M N S) ∧
          locus A B ε = openSegment (R1 A B ε) (R2 A B ε)

private lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  rcases i with ⟨_ | _ | k, hk⟩
  · exact h0
  · exact h1
  · omega

private lemma dot_self_pos {v : Plane} (hv : v ≠ 0) : 0 < dot v v := by
  have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (plane_ext h.1 h.2)
  rcases hne with h0 | h1
  · have : 0 < v 0 * v 0 := mul_self_pos.mpr h0
    have : 0 ≤ v 1 * v 1 := mul_self_nonneg (v 1)
    unfold dot; linarith
  · have : 0 ≤ v 0 * v 0 := mul_self_nonneg (v 0)
    have : 0 < v 1 * v 1 := mul_self_pos.mpr h1
    unfold dot; linarith

private lemma dist_sq_eq_dot (X Y : Plane) : dist X Y ^ 2 = dot (X - Y) (X - Y) := by
  rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, dot]
  ring

private lemma basis_decomp (u v : Plane) {ε : ℝ} (hε : isSide ε) (hv : v ≠ 0) :
    u = (dot u v / dot v v) • v + (dot u (ε • rot90 v) / dot v v) • (ε • rot90 v) := by
  have hd : dot v v ≠ 0 := ne_of_gt (dot_self_pos hv)
  have hd' : v 1 ^ 2 + v 0 ^ 2 ≠ 0 := by
    simpa [dot, sq, add_comm] using hd
  have hd'' : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    simpa [dot, sq] using hd
  rcases hε with rfl | rfl
  · apply plane_ext <;> simp [dot, rot90] <;> field_simp <;> ring
  · apply plane_ext <;> simp [dot, rot90] <;> field_simp <;> ring

private lemma dist_sq_basis (A v : Plane) {ε : ℝ} (hε : isSide ε) (a₁ b₁ a₂ b₂ : ℝ) :
    dist (A + a₁ • v + b₁ • (ε • rot90 v)) (A + a₂ • v + b₂ • (ε • rot90 v)) ^ 2 =
      ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) * dot v v := by
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  rw [dist_sq_eq_dot]
  simp [dot, rot90]
  linear_combination ((b₁ - b₂) ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) * hε2

private lemma other_intersection_coords
    {A B M : Plane} {ε : ℝ} {C D E F P Q N : Plane}
    (hAB : A ≠ B)
    (hcfg : squareConfig A B M ε C D E F P Q)
    (hN : isOtherCircleIntersection P Q M N) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ M = A + t • (B - A) ∧
      N = A + (t ^ 2 / (t ^ 2 + (1 - t) ^ 2)) • (B - A) +
            (t * (1 - t) / (t ^ 2 + (1 - t) ^ 2)) • (ε • rot90 (B - A)) := by
  rcases hcfg with ⟨hε, ⟨t, ht0, ht1, hM⟩, hC, hD, hE, hF, hP, hQ⟩
  rcases hN with ⟨hNM, hPN, hQN⟩
  set v : Plane := B - A
  set w : Plane := ε • rot90 v
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
  have hdv : 0 < dot v v := dot_self_pos hv
  have hdv_ne : dot v v ≠ 0 := ne_of_gt hdv
  set α : ℝ := dot (N - A) v / dot v v
  set β : ℝ := dot (N - A) w / dot v v
  have hN_eq : N = A + α • v + β • w := by
    have h := basis_decomp (N - A) v hε hv
    calc N = A + (N - A) := (add_sub_cancel A N).symm
      _ = A + (α • v + β • w) := congrArg (A + ·) h
      _ = A + α • v + β • w := (add_assoc _ _ _).symm
  have hP_eq : P = A + (t / 2) • v + (t / 2) • w := by
    rw [hP, hC, hM]
    apply plane_ext <;> simp [midpoint, v, w, rot90] <;> ring
  have hQ_eq : Q = A + ((1 + t) / 2) • v + ((1 - t) / 2) • w := by
    rw [hQ, hE, hM]
    apply plane_ext <;> simp [midpoint, v, w, rot90] <;> ring
  have hM_eq : M = A + t • v + (0 : ℝ) • w := by
    rw [hM]; simp [v]
  have eqP : α ^ 2 - t * α + β ^ 2 - t * β = 0 := by
    have hsq : dist P N ^ 2 = dist P M ^ 2 := by rw [hPN]
    rw [hP_eq, hN_eq, hM_eq, dist_sq_basis A v hε, dist_sq_basis A v hε] at hsq
    have hsq' : (t / 2 - α) ^ 2 + (t / 2 - β) ^ 2 = (t / 2 - t) ^ 2 + (t / 2 - 0) ^ 2 :=
      mul_right_cancel₀ hdv_ne hsq
    linarith
  have eqQ : α ^ 2 - (1 + t) * α + β ^ 2 - (1 - t) * β + t = 0 := by
    have hsq : dist Q N ^ 2 = dist Q M ^ 2 := by rw [hQN]
    rw [hQ_eq, hN_eq, hM_eq, dist_sq_basis A v hε, dist_sq_basis A v hε] at hsq
    have hsq' : ((1 + t) / 2 - α) ^ 2 + ((1 - t) / 2 - β) ^ 2 =
        ((1 + t) / 2 - t) ^ 2 + ((1 - t) / 2 - 0) ^ 2 :=
      mul_right_cancel₀ hdv_ne hsq
    linarith
  have hlin : α - t = (2 * t - 1) * β := by linarith
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hαt : α = t := by rw [hβ0, mul_zero] at hlin; linarith
    apply hNM
    rw [hN_eq, hM, hαt, hβ0, zero_smul, add_zero]
  have hquad : 2 * (t ^ 2 + (1 - t) ^ 2) * β ^ 2 - 2 * t * (1 - t) * β = 0 := by
    have h1 : (α - t) ^ 2 + t * (α - t) + β ^ 2 - t * β = 0 := by linarith
    rw [hlin] at h1
    linarith
  have hd_pos : 0 < t ^ 2 + (1 - t) ^ 2 := by nlinarith
  have hd_ne : t ^ 2 + (1 - t) ^ 2 ≠ 0 := ne_of_gt hd_pos
  have hβ_val : β = t * (1 - t) / (t ^ 2 + (1 - t) ^ 2) := by
    have h2 : β * (2 * (t ^ 2 + (1 - t) ^ 2) * β - 2 * t * (1 - t)) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hβ_ne
    · field_simp; linarith
  have hα_val : α = t ^ 2 / (t ^ 2 + (1 - t) ^ 2) := by
    rw [hβ_val] at hlin
    field_simp at hlin ⊢
    linarith
  refine ⟨t, ht0, ht1, hM, ?_⟩
  rw [hN_eq, hα_val, hβ_val]

public theorem imo_1959_p5 : statement := by
  intro A B hAB ε hε
  refine ⟨?_, ?_, ?_⟩
  · -- (a) N = N'
    intro M C D E F P Q N N' hcfg hN hN'
    rcases other_intersection_coords hAB hcfg hN with ⟨t, ht0, ht1, hM, hN_eq⟩
    rcases hcfg with ⟨_, _, hC, _, _, hF, _, _⟩
    set d : ℝ := t ^ 2 + (1 - t) ^ 2
    have hd_ne : d ≠ 0 := by
      have : 0 < d := by nlinarith
      exact ne_of_gt this
    have honAF : onLine A F N := by
      refine ⟨t / d, ?_⟩
      rw [hN_eq, hF, hM]
      apply plane_ext <;> simp [rot90] <;> field_simp <;> ring
    have honBC : onLine B C N := by
      refine ⟨(1 - t) / d, ?_⟩
      rw [hN_eq, hC, hM]
      apply plane_ext <;> simp [rot90] <;> field_simp <;> ring
    exact hN'.2.2 N honAF honBC
  · -- (b) Fixed point S
    refine ⟨A + (1 / 2 : ℝ) • (B - A) - (1 / 2 : ℝ) • (ε • rot90 (B - A)), ?_⟩
    intro M C D E F P Q N hcfg hN
    rcases other_intersection_coords hAB hcfg hN with ⟨t, ht0, ht1, hM, hN_eq⟩
    set d : ℝ := t ^ 2 + (1 - t) ^ 2
    have hd_ne : d ≠ 0 := by
      have : 0 < d := by nlinarith
      exact ne_of_gt this
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht1)
    refine ⟨-d / (2 * t * (1 - t)), ?_⟩
    rw [hN_eq, hM]
    apply plane_ext <;> simp [rot90] <;> field_simp <;> ring
  · -- (c) Locus of midpoint P Q
    ext R
    constructor
    · rintro ⟨M, C, D, E, F, P, Q, ⟨_, ⟨t, ht0, ht1, hM⟩, hC, _, hE, _, hP, hQ⟩, rfl⟩
      refine ⟨t, ht0, ht1, ?_⟩
      rw [hP, hQ, hC, hE, hM]
      apply plane_ext <;> simp [midpoint, R1, R2, rot90] <;> ring
    · rintro ⟨t, ht0, ht1, rfl⟩
      refine ⟨A + t • (B - A),
        (A + t • (B - A)) + ε • rot90 ((A + t • (B - A)) - A),
        A + ε • rot90 ((A + t • (B - A)) - A),
        B + ε • rot90 (B - (A + t • (B - A))),
        (A + t • (B - A)) + ε • rot90 (B - (A + t • (B - A))),
        midpoint A ((A + t • (B - A)) + ε • rot90 ((A + t • (B - A)) - A)),
        midpoint (A + t • (B - A)) (B + ε • rot90 (B - (A + t • (B - A)))),
        ⟨hε, ⟨t, ht0, ht1, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      apply plane_ext <;> simp [midpoint, R1, R2, rot90] <;> ring

end Imo1959P5
