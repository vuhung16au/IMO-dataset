/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1965/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1965P5` -> `Imo1965P5`; `public theorem main`
-> `public theorem imo_1965_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic

namespace Imo1965P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The closed segment with endpoints `X` and `Y`. -/
@[expose] public noncomputable def segment (X Y : Plane) : Set Plane :=
  {Z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z = (1 - t) • X + t • Y}

/-- The (open) interior of the triangle with vertices `O`, `X`, `Y`. -/
@[expose] public noncomputable def openTriangle (O X Y : Plane) : Set Plane :=
  {Z | ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α + β < 1 ∧
    Z = (1 - α - β) • O + α • X + β • Y}

/-- The orthogonal projection of `X` onto the line through `O` and `Y`: the
foot of the perpendicular from `X` to that line. -/
@[expose] public noncomputable def foot (X O Y : Plane) : Plane :=
  O + (dot (X - O) (Y - O) / dot (Y - O) (Y - O)) • (Y - O)

/-- `H` is the orthocentre of the non-degenerate triangle `OPQ`: `H` lies on
the three altitudes, i.e. `H - P` is perpendicular to `OQ`, `H - Q` is
perpendicular to `OP`, and `H - O` is perpendicular to `PQ`. -/
@[expose] public def isOrthocenter (H O P Q : Plane) : Prop :=
  noncollinear O P Q ∧
    dot (H - P) (Q - O) = 0 ∧
      dot (H - Q) (P - O) = 0 ∧
        dot (H - O) (Q - P) = 0

/-- The locus of the orthocentre `H` of `△OPQ` as `M` ranges over the closed
side `AB`, where `P` and `Q` are the feet of the perpendiculars from `M` to
the lines `OA` and `OB`. -/
@[expose] public noncomputable def locusSide (O A B : Plane) : Set Plane :=
  {H | ∃ M : Plane, M ∈ segment A B ∧
    isOrthocenter H O (foot M O A) (foot M O B)}

/-- The locus of `H` as `M` ranges over the interior of `△OAB`. -/
@[expose] public noncomputable def locusInterior (O A B : Plane) : Set Plane :=
  {H | ∃ M : Plane, M ∈ openTriangle O A B ∧
    isOrthocenter H O (foot M O A) (foot M O B)}

/-- Complete statement of IMO 1965 Problem 5 in the Euclidean plane.

For every non-degenerate triangle `OAB` with acute angle at `O`
(`0 < dot (A - O) (B - O)`), let `A' = foot A O B` be the foot of the
perpendicular from `A` to the line `OB`, and `B' = foot B O A` the foot of
the perpendicular from `B` to the line `OA`. Then:
(a) as `M` ranges over the closed side `AB`, the locus of the orthocentre
`H` is the closed segment `A'B'`;
(b) as `M` ranges over the interior of `△OAB`, the locus of `H` is the
interior of `△OA'B'`.

The feet `P`, `Q` are orthogonal projections onto the lines (not necessarily
the segments) `OA`, `OB`, as is standard in this problem; for `M` on the
side or in the interior of `△OAB` they in fact lie on the rays `OA`, `OB`,
and `OPQ` is non-degenerate. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ O A B : Plane,
    noncollinear O A B →
      0 < dot (A - O) (B - O) →
        locusSide O A B = segment (foot A O B) (foot B O A) ∧
          locusInterior O A B = openTriangle O (foot A O B) (foot B O A)

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  unfold dot
  ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  simp only [PiLp.add_apply]
  ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  simp only [PiLp.sub_apply]
  ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  unfold dot
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  rw [dot_comm, dot_sub_left, dot_comm v u, dot_comm w u]

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm v u]

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  unfold cross
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  unfold cross
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dot_self_pos_left {a b : Plane} (hcross : cross a b ≠ 0) : 0 < dot a a := by
  have hnonneg : 0 ≤ dot a a := by
    unfold dot
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rcases lt_or_eq_of_le hnonneg with hpos | hzero
  · exact hpos
  · exfalso
    apply hcross
    unfold dot at hzero
    unfold cross
    have ha0 : a 0 = 0 := by nlinarith
    have ha1 : a 1 = 0 := by nlinarith
    rw [ha0, ha1]
    ring

private lemma dot_self_pos_right {a b : Plane} (hcross : cross a b ≠ 0) : 0 < dot b b := by
  apply dot_self_pos_left (b := a)
  intro h
  apply hcross
  unfold cross at h ⊢
  linarith

private lemma eq_zero_of_dot_eq_zero {a b v : Plane}
    (hcross : cross a b ≠ 0) (ha : dot v a = 0) (hb : dot v b = 0) : v = 0 := by
  have h0 : cross a b * v 0 = 0 := by
    calc cross a b * v 0
      _ = b 1 * dot v a - a 1 * dot v b := by unfold cross dot; ring
      _ = 0 := by rw [ha, hb]; ring
  have h1 : cross a b * v 1 = 0 := by
    calc cross a b * v 1
      _ = a 0 * dot v b - b 0 * dot v a := by unfold cross dot; ring
      _ = 0 := by rw [ha, hb]; ring
  have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left hcross
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left hcross
  ext i
  match i with
  | ⟨0, _⟩ => exact hv0
  | ⟨1, _⟩ => exact hv1

private lemma foot_sub (X O Y : Plane) :
    foot X O Y - O = (dot (X - O) (Y - O) / dot (Y - O) (Y - O)) • (Y - O) := by
  unfold foot
  abel

private lemma isOrthocenter_iff_linear_comb {O A B M H : Plane} {u v : ℝ}
    (hnc : noncollinear O A B)
    (hacute : 0 < dot (A - O) (B - O))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (hM : M - O = u • (A - O) + v • (B - O)) :
    isOrthocenter H O (foot M O A) (foot M O B) ↔
      H = O + u • (foot A O B - O) + v • (foot B O A - O) := by
  set a := A - O
  set b := B - O
  set A' := foot A O B
  set B' := foot B O A
  set P := foot M O A
  set Q := foot M O B
  have hcross : cross a b ≠ 0 := hnc
  have haa : 0 < dot a a := dot_self_pos_left hcross
  have hbb : 0 < dot b b := dot_self_pos_right hcross
  have haa_ne : dot a a ≠ 0 := ne_of_gt haa
  have hbb_ne : dot b b ≠ 0 := ne_of_gt hbb
  have hba : 0 < dot b a := by rw [dot_comm]; exact hacute
  set αP := dot (M - O) a / dot a a
  set αQ := dot (M - O) b / dot b b
  have hP : P - O = αP • a := foot_sub M O A
  have hQ : Q - O = αQ • b := foot_sub M O B
  have hA' : A' - O = (dot a b / dot b b) • b := foot_sub A O B
  have hB' : B' - O = (dot b a / dot a a) • a := foot_sub B O A
  have hMa_pos : 0 < dot (M - O) a := by
    rw [hM, dot_add_left, dot_smul_left, dot_smul_left]
    rcases lt_or_eq_of_le hu with hu_pos | rfl
    · have h1 : 0 < u * dot a a := mul_pos hu_pos haa
      have h2 : 0 ≤ v * dot b a := mul_nonneg hv (le_of_lt hba)
      linarith
    · have hv_pos : 0 < v := by linarith
      have h2 : 0 < v * dot b a := mul_pos hv_pos hba
      simp [h2]
  have hMb_pos : 0 < dot (M - O) b := by
    rw [hM, dot_add_left, dot_smul_left, dot_smul_left]
    rcases lt_or_eq_of_le hv with hv_pos | rfl
    · have h1 : 0 ≤ u * dot a b := mul_nonneg hu (le_of_lt hacute)
      have h2 : 0 < v * dot b b := mul_pos hv_pos hbb
      linarith
    · have hu_pos : 0 < u := by linarith
      have h1 : 0 < u * dot a b := mul_pos hu_pos hacute
      simp [h1]
  have hαP_pos : 0 < αP := div_pos hMa_pos haa
  have hαQ_pos : 0 < αQ := div_pos hMb_pos hbb
  have hαP_ne : αP ≠ 0 := ne_of_gt hαP_pos
  have hαQ_ne : αQ ≠ 0 := ne_of_gt hαQ_pos
  have hncPQ : noncollinear O P Q := by
    unfold noncollinear
    rw [hP, hQ, cross_smul_left, cross_smul_right]
    exact mul_ne_zero hαP_ne (mul_ne_zero hαQ_ne hcross)
  set H0 := O + u • (A' - O) + v • (B' - O)
  have hH0_sub : H0 - O = u • (A' - O) + v • (B' - O) := by
    dsimp [H0]
    abel
  have hH0_b : dot (H0 - O) b = αP * dot a b := by
    rw [hH0_sub, dot_add_left, dot_smul_left, dot_smul_left, hA', hB',
        dot_smul_left, dot_smul_left]
    dsimp [αP]
    rw [hM, dot_add_left, dot_smul_left, dot_smul_left, dot_comm b a]
    field_simp
  have hH0_a : dot (H0 - O) a = αQ * dot b a := by
    rw [hH0_sub, dot_add_left, dot_smul_left, dot_smul_left, hA', hB',
        dot_smul_left, dot_smul_left]
    dsimp [αQ]
    rw [hM, dot_add_left, dot_smul_left, dot_smul_left, dot_comm b a]
    field_simp
  constructor
  · intro hOrtho
    rcases hOrtho with ⟨_, h1, h2, _⟩
    have hHb : dot (H - O) b = αP * dot a b := by
      have h1' : dot ((H - O) - (P - O)) (Q - O) = 0 := by
        have hsub : H - P = (H - O) - (P - O) := by abel
        rw [← hsub]
        exact h1
      rw [hP, hQ, dot_sub_left, dot_smul_left, dot_smul_right, dot_smul_right] at h1'
      have hdiff : αQ * (dot (H - O) b - αP * dot a b) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hαQ_ne)
    have hHa : dot (H - O) a = αQ * dot b a := by
      have h2' : dot ((H - O) - (Q - O)) (P - O) = 0 := by
        have hsub : H - Q = (H - O) - (Q - O) := by abel
        rw [← hsub]
        exact h2
      rw [hP, hQ, dot_sub_left, dot_smul_left, dot_smul_right, dot_smul_right] at h2'
      have hdiff : αP * (dot (H - O) a - αQ * dot b a) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hαP_ne)
    have h_eq_sub : H - H0 = 0 := by
      apply eq_zero_of_dot_eq_zero hcross
      · have hsub : H - H0 = (H - O) - (H0 - O) := by abel
        rw [hsub, dot_sub_left, hHa, hH0_a, sub_self]
      · have hsub : H - H0 = (H - O) - (H0 - O) := by abel
        rw [hsub, dot_sub_left, hHb, hH0_b, sub_self]
    exact sub_eq_zero.mp h_eq_sub
  · rintro rfl
    refine ⟨hncPQ, ?_, ?_, ?_⟩
    · have hsub : H0 - P = (H0 - O) - (P - O) := by abel
      rw [hsub, hP, hQ, dot_sub_left, dot_smul_left, dot_smul_right, dot_smul_right, hH0_b]
      ring
    · have hsub : H0 - Q = (H0 - O) - (Q - O) := by abel
      rw [hsub, hP, hQ, dot_sub_left, dot_smul_left, dot_smul_right, dot_smul_right, hH0_a]
      ring
    · have hsub : Q - P = (Q - O) - (P - O) := by abel
      rw [hsub, hP, hQ, dot_sub_right, dot_smul_right, dot_smul_right, hH0_b, hH0_a, dot_comm b a]
      ring

public theorem imo_1965_p5 : statement := by
  intro O A B hnc hacute
  constructor
  · ext H
    simp only [locusSide, segment, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, ⟨t, ht0, ht1, rfl⟩, hOrtho⟩
      refine ⟨t, ht0, ht1, ?_⟩
      have hM : (1 - t) • A + t • B - O = (1 - t) • (A - O) + t • (B - O) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hiff := isOrthocenter_iff_linear_comb (H := H) hnc hacute (by linarith) ht0 (by linarith) hM
      rw [hiff.mp hOrtho]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨t, ht0, ht1, rfl⟩
      refine ⟨(1 - t) • A + t • B, ⟨t, ht0, ht1, rfl⟩, ?_⟩
      have hM : (1 - t) • A + t • B - O = (1 - t) • (A - O) + t • (B - O) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine (isOrthocenter_iff_linear_comb hnc hacute (by linarith) ht0 (by linarith) hM).mpr ?_
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  · ext H
    simp only [locusInterior, openTriangle, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨M, ⟨α, β, hα, hβ, hαβ, rfl⟩, hOrtho⟩
      refine ⟨α, β, hα, hβ, hαβ, ?_⟩
      have hM : (1 - α - β) • O + α • A + β • B - O = α • (A - O) + β • (B - O) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hiff := isOrthocenter_iff_linear_comb (H := H) hnc hacute (le_of_lt hα) (le_of_lt hβ) (by linarith) hM
      rw [hiff.mp hOrtho]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rintro ⟨α, β, hα, hβ, hαβ, rfl⟩
      refine ⟨(1 - α - β) • O + α • A + β • B, ⟨α, β, hα, hβ, hαβ, rfl⟩, ?_⟩
      have hM : (1 - α - β) • O + α • A + β • B - O = α • (A - O) + β • (B - O) := by
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine (isOrthocenter_iff_linear_comb hnc hacute (le_of_lt hα) (le_of_lt hβ) (by linarith) hM).mpr ?_
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring

end Imo1965P5
