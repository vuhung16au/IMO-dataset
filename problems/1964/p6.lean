/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1964/P6.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1964P6` -> `Imo1964P6`; `public theorem main`
-> `public theorem imo_1964_p6`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

namespace Imo1964P6

/-- Points of three-dimensional Euclidean space, in Cartesian coordinates. -/
public abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- The scalar triple product `det3 u v w` of three vectors. -/
@[expose] public def det3 (u v w : Space3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) -
    u 1 * (v 0 * w 2 - v 2 * w 0) +
      u 2 * (v 0 * w 1 - v 1 * w 0)

/-- Four points are non-coplanar, i.e. form a nondegenerate tetrahedron, when
`det3 (B - A) (C - A) (D - A) ≠ 0`. -/
@[expose] public def noncoplanar (A B C D : Space3) : Prop :=
  det3 (B - A) (C - A) (D - A) ≠ 0

/-- The volume of the tetrahedron with vertices `A, B, C, D`:
`|det3 (B-A) (C-A) (D-A)| / 6`. -/
@[expose] public noncomputable def volume (A B C D : Space3) : ℝ :=
  |det3 (B - A) (C - A) (D - A)| / 6

/-- The centroid of the triangle `ABC`. -/
@[expose] public noncomputable def centroid (A B C : Space3) : Space3 :=
  (1 / 3 : ℝ) • (A + B + C)

/-- `X` lies in the affine plane through the three points `P, Q, R`. -/
@[expose] public def onPlane (P Q R X : Space3) : Prop :=
  ∃ α β γ : ℝ, α + β + γ = 1 ∧ X = α • P + β • Q + γ • R

/-- `X` lies on the line through `V` in direction `dir`. -/
@[expose] public def onParallelLine (V dir X : Space3) : Prop :=
  ∃ t : ℝ, X = V + t • dir

/-- `X` is the intersection of the line through `V` parallel to `dir` with
the plane `PQR`: it lies on that line and in that plane. -/
@[expose] public def cutPoint
    (V dir P Q R X : Space3) : Prop :=
  onParallelLine V dir X ∧ onPlane P Q R X

/-- `X` lies strictly inside the triangle `ABC` (in its affine plane): it has
strictly positive barycentric coordinates summing to `1`. -/
@[expose] public def insideTriangle (A B C X : Space3) : Prop :=
  ∃ α β γ : ℝ,
    0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      X = α • A + β • B + γ • C

/-- Complete statement of IMO 1964 Problem 6.

Part 1: For every nondegenerate tetrahedron `ABCD`, with `D0` the centroid
of `ABC`, the lines through `A, B, C` parallel to `DD0` meet the planes
`BCD, CAD, ABD` in points `A1, B1, C1`, and
`3 * volume ABCD = volume A1B1C1D0`, i.e. the volume of `ABCD` is one third
that of `A1B1C1D0`.

Part 2: The same relation holds for every `D0` strictly inside `ABC`
(barycentric reading of "anywhere within `△ABC`"). At boundary points some
of the lines are parallel to the target plane and the intersections do not
exist, so the interior reading is the nondegenerate one. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Space3,
    noncoplanar A B C D →
      (∃ A1 B1 C1 : Space3,
        cutPoint A (D - centroid A B C) B C D A1 ∧
          cutPoint B (D - centroid A B C) C A D B1 ∧
            cutPoint C (D - centroid A B C) A B D C1 ∧
              3 * volume A B C D = volume A1 B1 C1 (centroid A B C)) ∧
        (∀ D0 : Space3, insideTriangle A B C D0 →
          ∃ A1 B1 C1 : Space3,
            cutPoint A (D - D0) B C D A1 ∧
              cutPoint B (D - D0) C A D B1 ∧
                cutPoint C (D - D0) A B D C1 ∧
                  3 * volume A B C D = volume A1 B1 C1 D0)

private lemma det3_cutPoints (A B C D : Space3) (α β γ : ℝ)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hsum : α + β + γ = 1) :
    let D0 := α • A + β • B + γ • C
    let A1 := A + (1 / α) • (D - D0)
    let B1 := B + (1 / β) • (D - D0)
    let C1 := C + (1 / γ) • (D - D0)
    det3 (B1 - A1) (C1 - A1) (D0 - A1) = -3 * det3 (B - A) (C - A) (D - A) := by
  intro D0 A1 B1 C1
  have hγ_eq : γ = 1 - α - β := by linarith
  subst hγ_eq
  dsimp only [D0, A1, B1, C1, det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma solve_interior (A B C D D0 : Space3)
    (_hnc : noncoplanar A B C D) (hD0 : insideTriangle A B C D0) :
    ∃ A1 B1 C1 : Space3,
      cutPoint A (D - D0) B C D A1 ∧
        cutPoint B (D - D0) C A D B1 ∧
          cutPoint C (D - D0) A B D C1 ∧
            3 * volume A B C D = volume A1 B1 C1 D0 := by
  rcases hD0 with ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  have hα0 : α ≠ 0 := hα.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  set D0 := α • A + β • B + γ • C
  set A1 := A + (1 / α) • (D - D0)
  set B1 := B + (1 / β) • (D - D0)
  set C1 := C + (1 / γ) • (D - D0)
  refine ⟨A1, B1, C1, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨1 / α, rfl⟩, ⟨-β / α, -γ / α, 1 / α, ?_, ?_⟩⟩
    · field_simp; linarith
    · ext i
      simp only [A1, D0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
  · refine ⟨⟨1 / β, rfl⟩, ⟨-γ / β, -α / β, 1 / β, ?_, ?_⟩⟩
    · field_simp; linarith
    · ext i
      simp only [B1, D0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
  · refine ⟨⟨1 / γ, rfl⟩, ⟨-α / γ, -β / γ, 1 / γ, ?_, ?_⟩⟩
    · field_simp; linarith
    · ext i
      simp only [C1, D0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
  · have hdet : det3 (B1 - A1) (C1 - A1) (D0 - A1) =
        -3 * det3 (B - A) (C - A) (D - A) :=
      det3_cutPoints A B C D α β γ hα0 hβ0 hγ0 hsum
    unfold volume
    rw [hdet, abs_mul, show |(-3 : ℝ)| = 3 by norm_num]
    ring

public theorem imo_1964_p6 : statement := by
  intro A B C D hnc
  constructor
  · have hcent : insideTriangle A B C (centroid A B C) := by
      refine ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      simp only [centroid, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    exact solve_interior A B C D (centroid A B C) hnc hcent
  · intro D0 hD0
    exact solve_interior A B C D D0 hnc hD0

end Imo1964P6
