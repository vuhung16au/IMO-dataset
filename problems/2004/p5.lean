/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2004/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2004P5` -> `Imo2004P5`; `public theorem main`
-> `public theorem imo_2004_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Imo2004P5

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Euclidean dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The signed area (cross product) of two planar vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The orientation of the ordered triple `(A,B,C)`. -/
@[expose] public def orient (A B C : Plane) : ℝ :=
  cross (B - A) (C - A)

/-- `P` lies on the internal angle bisector of `∠BAC`. -/
@[expose] public noncomputable def onInternalAngleBisector
    (P A B C : Plane) : Prop :=
  A ≠ B ∧ A ≠ C ∧ ∃ t : ℝ, 0 < t ∧
    P = A + t • (((dist A B)⁻¹) • (B - A) + ((dist A C)⁻¹) • (C - A))

/-- The four points form a strictly convex quadrilateral in this cyclic
order (all four consecutive turns have the same strict sign). -/
@[expose] public def convexQuadrilateral (A B C D : Plane) : Prop :=
  (0 < orient A B C ∧ 0 < orient B C D ∧ 0 < orient C D A ∧
      0 < orient D A B) ∨
    (orient A B C < 0 ∧ orient B C D < 0 ∧ orient C D A < 0 ∧
      orient D A B < 0)

/-- `P` lies strictly inside the convex quadrilateral `A,B,C,D`, in the same
orientation convention as `convexQuadrilateral`. -/
@[expose] public def insideConvex (A B C D P : Plane) : Prop :=
  (0 < orient A B C ∧ 0 < orient A B P ∧ 0 < orient B C P ∧
      0 < orient C D P ∧ 0 < orient D A P) ∨
    (orient A B C < 0 ∧ orient A B P < 0 ∧ orient B C P < 0 ∧
      orient C D P < 0 ∧ orient D A P < 0)

/-- The four points lie on a common circle with positive radius. -/
@[expose] public noncomputable def cyclicQuadrilateral
    (A B C D : Plane) : Prop :=
  ∃ (O : Plane) (r : ℝ), 0 < r ∧ dist O A = r ∧ dist O B = r ∧
    dist O C = r ∧ dist O D = r

/-- The cosine of the unoriented angle `∠ABC`; for nonzero side vectors this
lies in `[-1,1]` and determines the angle in `[0,π]`. -/
@[expose] public noncomputable def cosAngle (A B C : Plane) : ℝ :=
  dot (A - B) (C - B) / (dist A B * dist C B)

/-- Complete statement of IMO 2004 Problem 5.

`ABCD` is a convex quadrilateral; the diagonal `BD` does not bisect either
`∠ABC` or `∠CDA`; `P` lies strictly inside `ABCD`; and
`∠PBC = ∠DBA`, `∠PDC = ∠BDA` are encoded by equality of the cosines
`cosAngle`, which is equivalent for angles in `[0,π]`. The conclusion is
that `ABCD` is cyclic if and only if `AP = CP`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D P : Plane,
    convexQuadrilateral A B C D →
    ¬ onInternalAngleBisector D B A C →
    ¬ onInternalAngleBisector B D C A →
    insideConvex A B C D P →
    cosAngle P B C = cosAngle D B A →
    cosAngle P D C = cosAngle B D A →
    (cyclicQuadrilateral A B C D ↔ dist A P = dist C P)

/-! ### Helper lemmas and proof of `main` -/

private lemma dist_sq_eq_dot (A B : Plane) :
    dist A B ^ 2 = dot (A - B) (A - B) := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  unfold dot
  simp only [PiLp.sub_apply]
  ring

private lemma dot_self_pos_of_ne {u : Plane} (hu : u ≠ 0) : 0 < dot u u := by
  have h1 : dist u 0 ^ 2 = dot (u - 0) (u - 0) := dist_sq_eq_dot u 0
  simp only [sub_zero, dist_zero_right] at h1
  rw [← h1]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu)

private lemma dot_sq_add_cross_sq (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  unfold dot cross
  ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  unfold dot; ring

private lemma cross_anticomm (u v : Plane) : cross u v = - cross v u := by
  unfold cross; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  unfold dot; simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  unfold dot; simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  unfold cross; simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma orient_cyclic (A B C : Plane) : orient A B C = orient B C A := by
  unfold orient cross
  simp only [PiLp.sub_apply]
  ring

private lemma orient_swap (A B C : Plane) : orient A B C = - orient A C B := by
  unfold orient cross
  simp only [PiLp.sub_apply]
  ring

private lemma orient_self_left (A B : Plane) : orient A A B = 0 := by
  unfold orient cross
  simp only [PiLp.sub_apply]
  ring

private lemma orient_sum_id (P B D X : Plane) :
    orient X B D + orient P X D + orient P B X = orient P B D := by
  unfold orient cross
  simp only [PiLp.sub_apply]
  ring

private noncomputable def rot90 (u : Plane) : Plane :=
  !₂[-u 1, u 0]

private noncomputable def cmul (u v : Plane) : Plane :=
  !₂[u 0 * v 0 - u 1 * v 1, u 0 * v 1 + u 1 * v 0]

private lemma plane_ext_iff (u v : Plane) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma cmul_smul_left (c : ℝ) (u v : Plane) : cmul (c • u) v = c • cmul u v := by
  rw [plane_ext_iff]
  simp only [cmul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

private lemma cmul_smul_right (c : ℝ) (u v : Plane) : cmul u (c • v) = c • cmul u v := by
  rw [plane_ext_iff]
  simp only [cmul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

private lemma cmul_comm (u v : Plane) : cmul u v = cmul v u := by
  rw [plane_ext_iff]
  simp only [cmul, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma cmul_add_left (u₁ u₂ v : Plane) : cmul (u₁ + u₂) v = cmul u₁ v + cmul u₂ v := by
  rw [plane_ext_iff]
  simp only [cmul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply]
  constructor <;> ring

private lemma cmul_add_right (u v₁ v₂ : Plane) : cmul u (v₁ + v₂) = cmul u v₁ + cmul u v₂ := by
  rw [plane_ext_iff]
  simp only [cmul, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.add_apply]
  constructor <;> ring

private lemma cmul_rot90_left (u v : Plane) : cmul (rot90 u) v = rot90 (cmul u v) := by
  rw [plane_ext_iff]
  simp only [cmul, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma cmul_rot90_right (u v : Plane) : cmul u (rot90 v) = rot90 (cmul u v) := by
  rw [plane_ext_iff]
  simp only [cmul, rot90, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma basis_decomp {u : Plane} (hu : dot u u = 1) (v : Plane) :
    v = dot u v • u + cross u v • rot90 u := by
  rw [plane_ext_iff]
  simp only [dot, cross, rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hu ⊢
  constructor
  · linear_combination -(v 0) * hu
  · linear_combination -(v 1) * hu

private noncomputable def unitVec (u : Plane) : Plane :=
  (dist u 0)⁻¹ • u

private lemma dot_unitVec {u : Plane} (hu : u ≠ 0) : dot (unitVec u) (unitVec u) = 1 := by
  have hd : dist u 0 ≠ 0 := dist_ne_zero.mpr hu
  have hsq : dot u u = dist u 0 ^ 2 := by simpa using (dist_sq_eq_dot u 0).symm
  unfold unitVec
  rw [dot_smul_left, dot_smul_right, hsq]
  field_simp

private lemma cross_unitVec_pos {u v : Plane} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : 0 < cross u v) : 0 < cross (unitVec u) (unitVec v) := by
  unfold unitVec
  rw [cross_smul_left, cross_smul_right]
  have h1 : 0 < dist u 0 := dist_pos.mpr hu
  have h2 : 0 < dist v 0 := dist_pos.mpr hv
  positivity

private lemma dot_unitVec_eq_cosAngle (X Y Z : Plane) :
    dot (unitVec (X - Y)) (unitVec (Z - Y)) = cosAngle X Y Z := by
  unfold unitVec cosAngle
  rw [dot_smul_left, dot_smul_right]
  have h1 : dist (X - Y) 0 = dist X Y := by simp [dist_eq_norm]
  have h2 : dist (Z - Y) 0 = dist Z Y := by simp [dist_eq_norm]
  rw [h1, h2]
  ring

private lemma cross_eq_of_unit_dot_eq {u₁ v₁ u₂ v₂ : Plane}
    (hu₁ : dot u₁ u₁ = 1) (hv₁ : dot v₁ v₁ = 1)
    (hu₂ : dot u₂ u₂ = 1) (hv₂ : dot v₂ v₂ = 1)
    (hdot : dot u₁ v₁ = dot u₂ v₂)
    (hpos₁ : 0 < cross u₁ v₁) (hpos₂ : 0 < cross u₂ v₂) :
    cross u₁ v₁ = cross u₂ v₂ := by
  have h1 := dot_sq_add_cross_sq u₁ v₁
  have h2 := dot_sq_add_cross_sq u₂ v₂
  rw [hu₁, hv₁, mul_one] at h1
  rw [hu₂, hv₂, mul_one] at h2
  have hsq : cross u₁ v₁ ^ 2 = cross u₂ v₂ ^ 2 := by rw [hdot] at h1; linarith [h1, h2]
  nlinarith [sq_nonneg (cross u₁ v₁ - cross u₂ v₂)]

private lemma cmul_eq_of_dot_cross {u₁ v₁ u₂ v₂ : Plane}
    (hu₁ : dot u₁ u₁ = 1) (hu₂ : dot u₂ u₂ = 1)
    (hdot : dot u₁ v₁ = dot u₂ v₂)
    (hcross : cross u₁ v₁ = cross u₂ v₂) :
    cmul v₁ u₂ = cmul u₁ v₂ := by
  have hv₁ : v₁ = dot u₁ v₁ • u₁ + cross u₁ v₁ • rot90 u₁ := basis_decomp hu₁ v₁
  have hv₂ : v₂ = dot u₂ v₂ • u₂ + cross u₂ v₂ • rot90 u₂ := basis_decomp hu₂ v₂
  rw [hv₁, hv₂, hdot, hcross]
  rw [cmul_add_left, cmul_add_right, cmul_smul_left, cmul_smul_left,
      cmul_smul_right, cmul_smul_right, cmul_rot90_left, cmul_rot90_right]

private lemma cross_cmul_self (u : Plane) : cross u u = 0 := by
  unfold cross; ring

private lemma cross_cmul_pp (p d : Plane) :
    cross (cmul p d) (cmul p p) = dot p p * cross d p := by
  unfold cross cmul dot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross_cmul_dd (p d : Plane) :
    cross (cmul p d) (cmul d d) = -(dot d d) * cross d p := by
  unfold cross cmul dot
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  unfold cross; simp only [PiLp.add_apply]; ring

private lemma isogonal_bary_eq {p d a_v c_v : Plane} {xA zA xC zC : ℝ}
    (ha : a_v = xA • p + zA • d) (hc : c_v = xC • p + zC • d)
    (hdp : cross d p ≠ 0)
    (hcmul : cross (cmul p d) (cmul a_v c_v) = 0) :
    dot p p * xA * xC = dot d d * zA * zC := by
  have hexp : cmul a_v c_v =
      (xA * xC) • cmul p p + (xA * zC + zA * xC) • cmul p d + (zA * zC) • cmul d d := by
    rw [ha, hc, cmul_add_left, cmul_add_right, cmul_add_right,
        cmul_smul_left, cmul_smul_left, cmul_smul_left, cmul_smul_left,
        cmul_smul_right, cmul_smul_right, cmul_smul_right, cmul_smul_right]
    have hpd : cmul d p = cmul p d := by
      rw [plane_ext_iff]; simp [cmul]; constructor <;> ring
    rw [hpd, plane_ext_iff]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> ring
  rw [hexp, cross_add_right, cross_add_right,
      cross_smul_right, cross_smul_right, cross_smul_right,
      cross_cmul_pp, cross_cmul_self, cross_cmul_dd] at hcmul
  have hzero : (dot p p * xA * xC - dot d d * zA * zC) * cross d p = 0 := by
    linarith [hcmul]
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact absurd h hdp

private lemma bary_coords_id {P B D X : Plane} (hΔ : orient P B D ≠ 0) :
    let x := orient X B D / orient P B D
    let y := orient P X D / orient P B D
    let z := orient P B X / orient P B D
    x + y + z = 1 ∧ X = x • P + y • B + z • D := by
  intro x y z
  constructor
  · dsimp only [x, y, z]
    have hsum := orient_sum_id P B D X
    field_simp
    linarith
  · rw [plane_ext_iff]
    dsimp only [x, y, z]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    unfold orient cross at hΔ ⊢
    simp only [PiLp.sub_apply] at hΔ ⊢
    constructor <;> · field_simp; ring

private lemma bary_dist_sq (O P B D X : Plane) {x y z : ℝ}
    (hsum : x + y + z = 1) (hX : X = x • P + y • B + z • D) :
    dist O X ^ 2 = x * dist O P ^ 2 + y * dist O B ^ 2 + z * dist O D ^ 2 -
      (dist B D ^ 2 * y * z + dist D P ^ 2 * z * x + dist P B ^ 2 * x * y) := by
  rw [dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot,
      dist_sq_eq_dot, dist_sq_eq_dot, dist_sq_eq_dot]
  have hOX0 : (O - X) 0 = x * (O - P) 0 + y * (O - B) 0 + z * (O - D) 0 := by
    rw [hX]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(O 0) * hsum
  have hOX1 : (O - X) 1 = x * (O - P) 1 + y * (O - B) 1 + z * (O - D) 1 := by
    rw [hX]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -(O 1) * hsum
  unfold dot
  rw [hOX0, hOX1]
  simp only [PiLp.sub_apply]
  have hz : z = 1 - x - y := by linarith
  rw [hz]
  ring

private lemma circumcenter_exists {A B D : Plane} (h : orient B D A ≠ 0) :
    ∃ (O : Plane) (r : ℝ), 0 < r ∧ dist O A = r ∧ dist O B = r ∧ dist O D = r := by
  let u := B - A
  let v := D - A
  have hc : cross u v ≠ 0 := by
    have h1 : orient B D A = orient A B D := by rw [orient_cyclic, orient_cyclic]
    rw [h1] at h
    exact h
  have hc' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hc
  let denom := 2 * cross u v
  let W : Plane := (dot v v / denom) • rot90 u - (dot u u / denom) • rot90 v
  have hdot_sub : ∀ x y z : Plane, dot (x - y) z = dot x z - dot y z := by
    intro x y z; unfold dot; simp only [PiLp.sub_apply]; ring
  have hdot_rot_self : ∀ x : Plane, dot (rot90 x) x = 0 := by
    intro x; unfold dot rot90; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hdot_rot_uv : dot (rot90 v) u = - cross u v := by
    unfold dot rot90 cross; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hdot_rot_vu : dot (rot90 u) v = cross u v := by
    unfold dot rot90 cross; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hWu : 2 * dot W u = dot u u := by
    dsimp [W]
    rw [hdot_sub, dot_smul_left, dot_smul_left, hdot_rot_self, hdot_rot_uv]
    dsimp [denom]
    field_simp
    ring
  have hWv : 2 * dot W v = dot v v := by
    dsimp [W]
    rw [hdot_sub, dot_smul_left, dot_smul_left, hdot_rot_vu, hdot_rot_self]
    dsimp [denom]
    field_simp
    ring
  have hu0 : u ≠ 0 := by
    intro hu; rw [hu] at hc; unfold cross at hc; simp at hc
  have hW0 : W ≠ 0 := by
    intro hW
    have hdot0 : dot W u = 0 := by rw [hW]; unfold dot; simp
    have hduu : dot u u = 0 := by linarith [hWu, hdot0]
    exact absurd hduu (ne_of_gt (dot_self_pos_of_ne hu0))
  refine ⟨A + W, dist (A + W) A, dist_pos.mpr (by simpa using hW0), rfl, ?_, ?_⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    have hAB : A + W - B = W - u := by simp [u]; abel
    have hAA : A + W - A = W := by simp
    rw [hAB, hAA]
    unfold dot at hWu ⊢
    simp only [PiLp.sub_apply]
    linarith
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
    have hAD : A + W - D = W - v := by simp [v]; abel
    have hAA : A + W - A = W := by simp
    rw [hAD, hAA]
    unfold dot at hWv ⊢
    simp only [PiLp.sub_apply]
    linarith

private lemma ne_of_orient_ne_zero {X Y Z : Plane} (h : orient X Y Z ≠ 0) :
    X ≠ Y ∧ Y ≠ Z ∧ Z ≠ X := by
  refine ⟨?_, ?_, ?_⟩
  · intro hxy; subst hxy; exact h (orient_self_left X Z)
  · intro hyz; subst hyz
    have h0 : orient X Y Y = 0 := by rw [orient_cyclic, orient_self_left]
    exact h h0
  · intro hzx; subst hzx
    have h0 : orient Z Y Z = 0 := by rw [orient_swap, orient_self_left, neg_zero]
    exact h h0

private lemma bary_cyc_iff {A B C D P : Plane}
    {a b c u v w k xA yA zA xC yC zC N : ℝ}
    (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) (hc_ne : c ≠ 0)
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hw_ne : w ≠ 0) (hN_ne : N ≠ 0)
    (ha_def : a = dist B D) (hb_def : b = dist D P) (hc_def : c = dist P B)
    (hxA_sum : xA + yA + zA = 1) (hA_eq : A = xA • P + yA • B + zA • D)
    (hxC_sum : xC + yC + zC = 1) (hC_eq : C = xC • P + yC • B + zC • D)
    (hxA_val : xA = a * u) (hyA_val : yA = b * v) (hzA_val : zA = c * w)
    (hM : a * u + b * v + c * w = 1)
    (hxC_val : xC = k * a / u) (hyC_val : yC = k * b / v) (hzC_val : zC = k * c / w)
    (hN_def : N = a * v * w + b * w * u + c * u * v)
    (hkN : k * N = u * v * w) (hBDA : orient B D A ≠ 0) :
    cyclicQuadrilateral A B C D ↔ N ^ 2 = u ^ 2 := by
  have hA_bary_rhs : a ^ 2 * yA * zA + b ^ 2 * zA * xA + c ^ 2 * xA * yA =
      a * b * c * N := by
    rw [hxA_val, hyA_val, hzA_val, hN_def]; ring
  have hC_bary_rhs : a ^ 2 * yC * zC + b ^ 2 * zC * xC + c ^ 2 * xC * yC =
      k ^ 2 * (a * b * c / (u * v * w)) := by
    rw [hxC_val, hyC_val, hzC_val]
    have hnum : a ^ 2 * (k * b / v) * (k * c / w) + b ^ 2 * (k * c / w) * (k * a / u) +
        c ^ 2 * (k * a / u) * (k * b / v) =
        k ^ 2 * (a * b * c * (a * u + b * v + c * w) / (u * v * w)) := by
      field_simp
    rw [hnum, hM, mul_one]
  constructor
  · rintro ⟨O, r, _hr_pos, hrA, hrB, hrC, hrD⟩
    let lam := dist O P ^ 2 - r ^ 2
    have hA_d := bary_dist_sq O P B D A hxA_sum hA_eq
    have hC_d := bary_dist_sq O P B D C hxC_sum hC_eq
    rw [hrA, hrB, hrD, ← ha_def, ← hb_def, ← hc_def] at hA_d
    rw [hrC, hrB, hrD, ← ha_def, ← hb_def, ← hc_def] at hC_d
    have hlamA : lam * xA = a * b * c * N := by
      dsimp [lam]; rw [← hA_bary_rhs]
      linear_combination -hA_d - r ^ 2 * hxA_sum
    have hlamC : lam * xC = k ^ 2 * (a * b * c / (u * v * w)) := by
      dsimp [lam]; rw [← hC_bary_rhs]
      linear_combination -hC_d - r ^ 2 * hxC_sum
    rw [hxA_val] at hlamA
    rw [hxC_val] at hlamC
    have hlam_val : lam = b * c * N / u := by
      field_simp
      exact mul_left_cancel₀ ha_ne (by linarith [hlamA])
    have hk_val : k = u * v * w / N := by field_simp; linarith [hkN]
    rw [hlam_val, hk_val] at hlamC
    field_simp at hlamC
    exact hlamC
  · intro hNu
    rcases circumcenter_exists hBDA with ⟨O, r, hr_pos, hrA, hrB, hrD⟩
    refine ⟨O, r, hr_pos, hrA, hrB, ?_, hrD⟩
    let lam := dist O P ^ 2 - r ^ 2
    have hA_d := bary_dist_sq O P B D A hxA_sum hA_eq
    rw [hrA, hrB, hrD, ← ha_def, ← hb_def, ← hc_def] at hA_d
    have hlamA : lam * xA = a * b * c * N := by
      dsimp [lam]; rw [← hA_bary_rhs]
      linear_combination -hA_d - r ^ 2 * hxA_sum
    rw [hxA_val] at hlamA
    have hlam_val : lam = b * c * N / u := by
      field_simp
      exact mul_left_cancel₀ ha_ne (by linarith [hlamA])
    have hC_d := bary_dist_sq O P B D C hxC_sum hC_eq
    rw [hrB, hrD, ← ha_def, ← hb_def, ← hc_def] at hC_d
    have hOC_sq : dist O C ^ 2 - r ^ 2 = lam * xC - k ^ 2 * (a * b * c / (u * v * w)) := by
      dsimp [lam]; rw [← hC_bary_rhs]
      linear_combination hC_d + r ^ 2 * hxC_sum
    have hk_val : k = u * v * w / N := by field_simp; linarith [hkN]
    rw [hlam_val, hxC_val, hk_val] at hOC_sq
    have hdiff0 : (b * c * N / u) * (u * v * w / N * a / u) - (u * v * w / N) ^ 2 * (a * b * c / (u * v * w)) = 0 := by
      have h1 : (b * c * N / u) * (u * v * w / N * a / u) = a * b * c * v * w / u := by field_simp
      have h2 : (u * v * w / N) ^ 2 * (a * b * c / (u * v * w)) = a * b * c * u * v * w / N ^ 2 := by field_simp
      rw [h1, h2, hNu]; field_simp; ring
    have hOC_eq : dist O C ^ 2 = r ^ 2 := by linarith [hOC_sq, hdiff0]
    exact (sq_eq_sq₀ dist_nonneg (le_of_lt hr_pos)).mp hOC_eq

private lemma bary_dist_iff {A B C D P : Plane}
    {a b c u v w k xA yA zA xC yC zC N : ℝ}
    (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hw_ne : w ≠ 0) (hN_ne : N ≠ 0)
    (ha_def : a = dist B D) (hb_def : b = dist D P) (hc_def : c = dist P B)
    (hxA_sum : xA + yA + zA = 1) (hA_eq : A = xA • P + yA • B + zA • D)
    (hxC_sum : xC + yC + zC = 1) (hC_eq : C = xC • P + yC • B + zC • D)
    (hxA_val : xA = a * u) (hyA_val : yA = b * v) (hzA_val : zA = c * w)
    (hM : a * u + b * v + c * w = 1)
    (hxC_val : xC = k * a / u) (hyC_val : yC = k * b / v) (hzC_val : zC = k * c / w)
    (hN_def : N = a * v * w + b * w * u + c * u * v)
    (hkN : k * N = u * v * w) (hAP_ne : P ≠ A) :
    dist A P = dist C P ↔ N ^ 2 = u ^ 2 := by
  let Q := b * c * (v ^ 2 + w ^ 2) + v * w * (b ^ 2 + c ^ 2 - a ^ 2)
  have hPA_sq : dist P A ^ 2 = b * c * Q := by
    have hPA_d := bary_dist_sq P P B D A hxA_sum hA_eq
    rw [dist_self, dist_comm P D, ← ha_def, ← hb_def, ← hc_def] at hPA_d
    rw [hxA_val, hyA_val, hzA_val] at hPA_d
    dsimp [Q]
    linear_combination hPA_d - (b * c * (b * w + c * v)) * hM
  have hPC_sq : dist P C ^ 2 = (u ^ 2 / N ^ 2) * (b * c * Q) := by
    have hPC_d := bary_dist_sq P P B D C hxC_sum hC_eq
    rw [dist_self, dist_comm P D, ← ha_def, ← hb_def, ← hc_def] at hPC_d
    rw [hxC_val, hyC_val, hzC_val] at hPC_d
    have hk_val : k = u * v * w / N := by field_simp; linarith [hkN]
    rw [hk_val] at hPC_d
    have hsimp : (u * v * w / N * a / u) * 0 ^ 2 + (u * v * w / N * b / v) * c ^ 2 +
        (u * v * w / N * c / w) * b ^ 2 -
        (a ^ 2 * (u * v * w / N * b / v) * (u * v * w / N * c / w) +
         b ^ 2 * (u * v * w / N * c / w) * (u * v * w / N * a / u) +
         c ^ 2 * (u * v * w / N * a / u) * (u * v * w / N * b / v)) =
        (u ^ 2 / N ^ 2) * (b * c * Q) := by
      dsimp [Q]
      rw [hN_def]
      field_simp
      ring
    rw [hPC_d, hsimp]
  have hPA_pos : 0 < dist P A ^ 2 := sq_pos_of_pos (dist_pos.mpr hAP_ne)
  constructor
  · intro hAC
    have hsq : dist P A ^ 2 = dist P C ^ 2 := by
      rw [dist_comm P A, dist_comm P C, hAC]
    rw [hPA_sq, hPC_sq] at hsq
    have hratio : 1 = u ^ 2 / N ^ 2 := by
      have h1 : (b * c * Q) * 1 = (b * c * Q) * (u ^ 2 / N ^ 2) := by linarith [hsq]
      exact mul_left_cancel₀ (by rw [← hPA_sq]; exact ne_of_gt hPA_pos) h1
    field_simp at hratio
    linarith
  · intro hNu
    have hsq : dist P A ^ 2 = dist P C ^ 2 := by
      rw [hPA_sq, hPC_sq, hNu, div_self (pow_ne_zero 2 hu_ne), one_mul]
    rw [dist_comm A P, dist_comm C P]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma main_pos (A B C D P : Plane)
    (hABC : 0 < orient A B C) (hBCD : 0 < orient B C D)
    (hCDA : 0 < orient C D A) (hDAB : 0 < orient D A B)
    (hABP : 0 < orient A B P) (hBCP : 0 < orient B C P)
    (hCDP : 0 < orient C D P) (hDAP : 0 < orient D A P)
    (hnotBisB : ¬ onInternalAngleBisector D B A C)
    (hcosB : cosAngle P B C = cosAngle D B A)
    (hcosD : cosAngle P D C = cosAngle B D A) :
    cyclicQuadrilateral A B C D ↔ dist A P = dist C P := by
  -- Nonzero vectors from B
  have hAB_ne : A - B ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hABC)).1
  have hCB_ne : C - B ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hABC)).2.1.symm
  have hDB_ne : D - B ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hDAB)).2.2.symm
  have hPB_ne : P - B ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hABP)).2.1.symm
  -- Unit vectors at B
  let uA := unitVec (A - B)
  let uC := unitVec (C - B)
  let uD := unitVec (D - B)
  let uP := unitVec (P - B)
  have huA : dot uA uA = 1 := dot_unitVec hAB_ne
  have huC : dot uC uC = 1 := dot_unitVec hCB_ne
  have huD : dot uD uD = 1 := dot_unitVec hDB_ne
  have huP : dot uP uP = 1 := dot_unitVec hPB_ne
  -- Oriented angles at B
  have hcross_CP : 0 < cross uC uP := by
    apply cross_unitVec_pos hCB_ne hPB_ne
    simpa [orient] using hBCP
  have hcross_DA : 0 < cross uD uA := by
    apply cross_unitVec_pos hDB_ne hAB_ne
    have h2 : orient D A B = orient B D A := by rw [orient_cyclic, orient_cyclic]
    change 0 < orient B D A
    rw [← h2]
    exact hDAB
  have hdot_B : dot uC uP = dot uD uA := by
    rw [dot_comm uC uP, dot_unitVec_eq_cosAngle, dot_unitVec_eq_cosAngle, hcosB]
  have hcross_B : cross uC uP = cross uD uA :=
    cross_eq_of_unit_dot_eq huC huP huD huA hdot_B hcross_CP hcross_DA
  have hcmul_B : cmul uP uD = cmul uC uA :=
    cmul_eq_of_dot_cross huC huD hdot_B hcross_B
  -- Prove P is not on BD: orient P B D ≠ 0
  have hPBD : orient P B D ≠ 0 := by
    intro h0
    have hcross_DP : cross uD uP = 0 := by
      have h0' : cross (D - B) (P - B) = 0 := by
        have hc1 : orient P B D = orient B D P := orient_cyclic P B D
        rw [hc1] at h0
        exact h0
      unfold uD uP unitVec
      rw [cross_smul_left, cross_smul_right, h0', mul_zero, mul_zero]
    have hdot_DP_sq : dot uD uP ^ 2 = 1 := by
      have hsq := dot_sq_add_cross_sq uD uP
      rw [huD, huP, hcross_DP] at hsq
      linarith
    have hcross_CD : 0 < cross uC uD := by
      apply cross_unitVec_pos hCB_ne hDB_ne
      exact hBCD
    have hcross_CA : 0 < cross uC uA := by
      apply cross_unitVec_pos hCB_ne hAB_ne
      have h1 : orient A B C = orient B C A := orient_cyclic A B C
      rw [h1] at hABC
      exact hABC
    rcases sq_eq_one_iff.mp hdot_DP_sq with h1 | hm1
    · -- uP = uD
      have huPD : uP = uD := by
        rw [basis_decomp huD uP, h1, hcross_DP, one_smul, zero_smul, add_zero]
      rw [huPD] at hdot_B hcross_B
      set c := dot uC uD
      set s := cross uC uD
      have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
        have hsq := dot_sq_add_cross_sq uC uD
        rw [huC, huD] at hsq
        linarith
      have huD_exp : uD = c • uC + s • rot90 uC := basis_decomp huC uD
      have huA_exp : uA = c • uD + s • rot90 uD := by
        rw [hdot_B, hcross_B]
        exact basis_decomp huD uA
      have huAC_sum : uA + uC = (2 * c) • uD := by
        rw [huA_exp, huD_exp, plane_ext_iff]
        simp only [rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · linear_combination -(uC 0) * hcs_sq
        · linear_combination -(uC 1) * hcs_sq
      have hcross_CA_val : cross uC uA = 2 * c * s := by
        rw [huA_exp, huD_exp]
        unfold cross rot90
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have huC' : uC 0 * uC 0 + uC 1 * uC 1 = 1 := huC
        linear_combination (2 * c * s) * huC'
      have hc_pos : 0 < c := by nlinarith
      apply hnotBisB
      refine ⟨sub_ne_zero.mp hAB_ne |>.symm, sub_ne_zero.mp hCB_ne |>.symm,
        dist B D / (2 * c), div_pos (dist_pos.mpr (sub_ne_zero.mp hDB_ne |>.symm)) (by linarith), ?_⟩
      have huD_smul : dist B D • uD = D - B := by
        unfold uD unitVec
        have hdist : dist (D - B) 0 = dist B D := by rw [dist_zero_right, dist_comm, dist_eq_norm]
        have hd_ne : dist B D ≠ 0 := dist_ne_zero.mpr (sub_ne_zero.mp hDB_ne |>.symm)
        rw [hdist, smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
      have huA_eq : (dist B A)⁻¹ • (A - B) = uA := by
        unfold uA unitVec
        have hdist : dist (A - B) 0 = dist B A := by rw [dist_zero_right, dist_comm, dist_eq_norm]
        rw [hdist]
      have huC_eq : (dist B C)⁻¹ • (C - B) = uC := by
        unfold uC unitVec
        have hdist : dist (C - B) 0 = dist B C := by rw [dist_zero_right, dist_comm, dist_eq_norm]
        rw [hdist]
      rw [huA_eq, huC_eq, huAC_sum, smul_smul]
      have hc_ne : (2 * c) ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ hc_ne, huD_smul]
      abel
    · -- uP = -uD
      have huPD : uP = -uD := by
        rw [basis_decomp huD uP, hm1, hcross_DP, zero_smul, add_zero, neg_one_smul]
      have hneg : cross uC uP = - cross uC uD := by
        rw [huPD]
        unfold cross
        simp only [PiLp.neg_apply]
        ring
      linarith
  -- Now we have hPBD : orient P B D ≠ 0
  let a := dist B D
  let b := dist D P
  let c := dist P B
  have ha_pos : 0 < a := dist_pos.mpr (sub_ne_zero.mp hDB_ne |>.symm)
  have hb_pos : 0 < b := dist_pos.mpr (ne_of_orient_ne_zero (ne_of_gt hCDP)).2.1
  have hc_pos : 0 < c := dist_pos.mpr (sub_ne_zero.mp hPB_ne)
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
  let xA := orient A B D / orient P B D
  let yA := orient P A D / orient P B D
  let zA := orient P B A / orient P B D
  let xC := orient C B D / orient P B D
  let yC := orient P C D / orient P B D
  let zC := orient P B C / orient P B D
  have hA_bary := bary_coords_id hPBD (X := A)
  have hC_bary := bary_coords_id hPBD (X := C)
  have hxA_sum : xA + yA + zA = 1 := hA_bary.1
  have hA_eq : A = xA • P + yA • B + zA • D := hA_bary.2
  have hxC_sum : xC + yC + zC = 1 := hC_bary.1
  have hC_eq : C = xC • P + yC • B + zC • D := hC_bary.2
  -- All 6 barycentric coordinates are nonzero
  have hxA_ne : xA ≠ 0 := div_ne_zero (by rw [← orient_cyclic]; exact ne_of_gt hDAB) hPBD
  have hyA_ne : yA ≠ 0 := div_ne_zero (by
    rw [orient_swap P A D, ← orient_cyclic A P D, ← orient_cyclic D A P]
    exact neg_ne_zero.mpr (ne_of_gt hDAP)) hPBD
  have hzA_ne : zA ≠ 0 := div_ne_zero (by
    rw [orient_swap P B A, ← orient_cyclic B P A, ← orient_cyclic A B P]
    exact neg_ne_zero.mpr (ne_of_gt hABP)) hPBD
  have hxC_ne : xC ≠ 0 := div_ne_zero (by
    rw [orient_swap C B D, ← orient_cyclic B C D]
    exact neg_ne_zero.mpr (ne_of_gt hBCD)) hPBD
  have hyC_ne : yC ≠ 0 := div_ne_zero (by
    rw [orient_cyclic P C D]
    exact ne_of_gt hCDP) hPBD
  have hzC_ne : zC ≠ 0 := div_ne_zero (by
    rw [orient_cyclic P B C]
    exact ne_of_gt hBCP) hPBD
  -- Isogonal relation at B: c^2 * xA * xC = a^2 * zA * zC
  have hB_rel : c ^ 2 * xA * xC = a ^ 2 * zA * zC := by
    have hA_B : A - B = xA • (P - B) + zA • (D - B) := by
      rw [hA_eq, plane_ext_iff]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · linear_combination (B 0) * hxA_sum
      · linear_combination (B 1) * hxA_sum
    have hC_B : C - B = xC • (P - B) + zC • (D - B) := by
      rw [hC_eq, plane_ext_iff]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · linear_combination (B 0) * hxC_sum
      · linear_combination (B 1) * hxC_sum
    have hdp : cross (D - B) (P - B) ≠ 0 := by
      have h1 : orient P B D = cross (D - B) (P - B) := by
        rw [orient_cyclic P B D]; rfl
      rw [← h1]; exact hPBD
    have hcmul_zero : cross (cmul (P - B) (D - B)) (cmul (A - B) (C - B)) = 0 := by
      have hPB_s : P - B = dist (P - B) 0 • uP := by
        unfold uP unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hPB_ne), one_smul]
      have hDB_s : D - B = dist (D - B) 0 • uD := by
        unfold uD unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hDB_ne), one_smul]
      have hAB_s : A - B = dist (A - B) 0 • uA := by
        unfold uA unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hAB_ne), one_smul]
      have hCB_s : C - B = dist (C - B) 0 • uC := by
        unfold uC unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hCB_ne), one_smul]
      rw [hPB_s, hDB_s, hAB_s, hCB_s]
      simp only [cmul_smul_left, cmul_smul_right, cross_smul_left, cross_smul_right,
        hcmul_B, cmul_comm uA uC, cross_cmul_self, mul_zero]
    have hiso := isogonal_bary_eq hA_B hC_B hdp hcmul_zero
    have hpp : dot (P - B) (P - B) = c ^ 2 := by
      rw [← dist_sq_eq_dot]
    have hdd : dot (D - B) (D - B) = a ^ 2 := by
      rw [← dist_sq_eq_dot, dist_comm]
    rw [hpp, hdd] at hiso
    exact hiso
  -- Isogonal relation at D: b^2 * xA * xC = a^2 * yA * yC
  have hD_rel : b ^ 2 * xA * xC = a ^ 2 * yA * yC := by
    have hAD_ne : A - D ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hCDA)).2.1.symm
    have hBD_ne : B - D ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hDAB)).2.2
    have hCD_ne : C - D ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hBCD)).2.1
    have hPD_ne : P - D ≠ 0 := sub_ne_zero.mpr (ne_of_orient_ne_zero (ne_of_gt hCDP)).2.1.symm
    let vA := unitVec (A - D)
    let vB := unitVec (B - D)
    let vC := unitVec (C - D)
    let vP := unitVec (P - D)
    have hvA : dot vA vA = 1 := dot_unitVec hAD_ne
    have hvB : dot vB vB = 1 := dot_unitVec hBD_ne
    have hvC : dot vC vC = 1 := dot_unitVec hCD_ne
    have hvP : dot vP vP = 1 := dot_unitVec hPD_ne
    have hcross_PC : 0 < cross vP vC := by
      apply cross_unitVec_pos hPD_ne hCD_ne
      have h1 : orient C D P = cross (P - D) (C - D) := by rw [orient_cyclic]; rfl
      rw [← h1]; exact hCDP
    have hcross_AB : 0 < cross vA vB := by
      apply cross_unitVec_pos hAD_ne hBD_ne
      exact hDAB
    have hdot_D : dot vP vC = dot vA vB := by
      rw [dot_unitVec_eq_cosAngle, dot_comm vA vB, dot_unitVec_eq_cosAngle, hcosD]
    have hcross_D : cross vP vC = cross vA vB :=
      cross_eq_of_unit_dot_eq hvP hvC hvA hvB hdot_D hcross_PC hcross_AB
    have hcmul_D : cmul vC vA = cmul vP vB :=
      cmul_eq_of_dot_cross hvP hvA hdot_D hcross_D
    have hA_D : A - D = xA • (P - D) + yA • (B - D) := by
      rw [hA_eq, plane_ext_iff]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · linear_combination (D 0) * hxA_sum
      · linear_combination (D 1) * hxA_sum
    have hC_D : C - D = xC • (P - D) + yC • (B - D) := by
      rw [hC_eq, plane_ext_iff]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor
      · linear_combination (D 0) * hxC_sum
      · linear_combination (D 1) * hxC_sum
    have hbp : cross (B - D) (P - D) ≠ 0 := by
      have h1 : orient P B D = - cross (B - D) (P - D) := by
        unfold orient cross; simp only [PiLp.sub_apply]; ring
      rw [h1] at hPBD
      exact neg_ne_zero.mp hPBD
    have hcmul_zero : cross (cmul (P - D) (B - D)) (cmul (A - D) (C - D)) = 0 := by
      have hPD_s : P - D = dist (P - D) 0 • vP := by
        unfold vP unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hPD_ne), one_smul]
      have hBD_s : B - D = dist (B - D) 0 • vB := by
        unfold vB unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hBD_ne), one_smul]
      have hAD_s : A - D = dist (A - D) 0 • vA := by
        unfold vA unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hAD_ne), one_smul]
      have hCD_s : C - D = dist (C - D) 0 • vC := by
        unfold vC unitVec
        rw [smul_smul, mul_inv_cancel₀ (dist_ne_zero.mpr hCD_ne), one_smul]
      rw [hPD_s, hBD_s, hAD_s, hCD_s]
      simp only [cmul_smul_left, cmul_smul_right, cross_smul_left, cross_smul_right,
        cmul_comm vA vC, hcmul_D, cross_cmul_self, mul_zero]
    have hiso := isogonal_bary_eq hA_D hC_D hbp hcmul_zero
    have hpp : dot (P - D) (P - D) = b ^ 2 := by
      rw [← dist_sq_eq_dot]; rw [dist_comm]
    have hdd : dot (B - D) (B - D) = a ^ 2 := by
      rw [← dist_sq_eq_dot]
    rw [hpp, hdd] at hiso
    exact hiso
  -- Parameterize A = (au, bv, cw), C = k(a/u, b/v, c/w)
  let u := xA / a
  let v := yA / b
  let w := zA / c
  have hu_ne : u ≠ 0 := div_ne_zero hxA_ne ha_ne
  have hv_ne : v ≠ 0 := div_ne_zero hyA_ne hb_ne
  have hw_ne : w ≠ 0 := div_ne_zero hzA_ne hc_ne
  have hxA_val : xA = a * u := by dsimp [u]; field_simp
  have hyA_val : yA = b * v := by dsimp [v]; field_simp
  have hzA_val : zA = c * w := by dsimp [w]; field_simp
  have hM : a * u + b * v + c * w = 1 := by
    rw [← hxA_val, ← hyA_val, ← hzA_val]; exact hxA_sum
  let k := xC * u / a
  have hk_ne : k ≠ 0 := div_ne_zero (mul_ne_zero hxC_ne hu_ne) ha_ne
  have hxC_val : xC = k * a / u := by dsimp [k]; field_simp
  have hyC_val : yC = k * b / v := by
    dsimp [k]
    rw [hxA_val, hyA_val] at hD_rel
    field_simp
    have h1 : a * b * (yC * a * v) = a * b * (xC * u * b) := by linarith [hD_rel]
    exact mul_left_cancel₀ (mul_ne_zero ha_ne hb_ne) h1
  have hzC_val : zC = k * c / w := by
    dsimp [k]
    rw [hxA_val, hzA_val] at hB_rel
    field_simp
    have h1 : a * c * (zC * a * w) = a * c * (xC * u * c) := by linarith [hB_rel]
    exact mul_left_cancel₀ (mul_ne_zero ha_ne hc_ne) h1
  let N := a * v * w + b * w * u + c * u * v
  have hkN : k * N = u * v * w := by
    have h1 : k * a / u + k * b / v + k * c / w = 1 := by
      rw [← hxC_val, ← hyC_val, ← hzC_val]; exact hxC_sum
    dsimp [N]
    field_simp at h1
    linarith [h1]
  have hN_ne : N ≠ 0 := by
    intro hN0
    rw [hN0, mul_zero] at hkN
    exact absurd hkN.symm (mul_ne_zero (mul_ne_zero hu_ne hv_ne) hw_ne)
  have hBDA : orient B D A ≠ 0 := by
    rw [← orient_cyclic, ← orient_cyclic]; exact ne_of_gt hDAB
  have hAP_ne : P ≠ A := (ne_of_orient_ne_zero (ne_of_gt hABP)).2.2
  have hcyc_iff := bary_cyc_iff ha_ne hb_ne hc_ne hu_ne hv_ne hw_ne hN_ne
    rfl rfl rfl hxA_sum hA_eq hxC_sum hC_eq hxA_val hyA_val hzA_val hM
    hxC_val hyC_val hzC_val rfl hkN hBDA
  have hdist_iff := bary_dist_iff hu_ne hv_ne hw_ne hN_ne
    rfl rfl rfl hxA_sum hA_eq hxC_sum hC_eq hxA_val hyA_val hzA_val hM
    hxC_val hyC_val hzC_val rfl hkN hAP_ne
  exact hcyc_iff.trans hdist_iff.symm

private noncomputable def reflect (X : Plane) : Plane :=
  !₂[X 0, -X 1]

private lemma reflect_sub (X Y : Plane) : reflect (X - Y) = reflect X - reflect Y := by
  rw [plane_ext_iff]
  simp only [reflect, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨trivial, by ring⟩

private lemma dist_reflect (X Y : Plane) : dist (reflect X) (reflect Y) = dist X Y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_dot, dist_sq_eq_dot]
  unfold dot reflect
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma dot_reflect (u v : Plane) : dot (reflect u) (reflect v) = dot u v := by
  unfold dot reflect
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma orient_reflect (A B C : Plane) :
    orient (reflect A) (reflect B) (reflect C) = - orient A B C := by
  unfold orient cross reflect
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma onInternalAngleBisector_reflect (P A B C : Plane) :
    onInternalAngleBisector (reflect P) (reflect A) (reflect B) (reflect C) ↔
      onInternalAngleBisector P A B C := by
  have hinj : ∀ X Y : Plane, reflect X = reflect Y ↔ X = Y := by
    intro X Y
    rw [plane_ext_iff, plane_ext_iff]
    simp only [reflect, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩; exact ⟨h0, by linarith⟩
  unfold onInternalAngleBisector
  simp only [ne_eq, hinj, dist_reflect]
  constructor
  · rintro ⟨h1, h2, t, ht, hP⟩
    refine ⟨h1, h2, t, ht, ?_⟩
    rw [← hinj P _]
    rw [hP, plane_ext_iff]
    simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨trivial, by ring⟩
  · rintro ⟨h1, h2, t, ht, hP⟩
    refine ⟨h1, h2, t, ht, ?_⟩
    rw [hP, plane_ext_iff]
    simp only [reflect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨trivial, by ring⟩

private lemma cyclicQuadrilateral_reflect (A B C D : Plane) :
    cyclicQuadrilateral (reflect A) (reflect B) (reflect C) (reflect D) ↔
      cyclicQuadrilateral A B C D := by
  have hrr : ∀ X : Plane, reflect (reflect X) = X := by
    intro X; rw [plane_ext_iff]
    simp only [reflect, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨trivial, neg_neg _⟩
  constructor
  · rintro ⟨O, r, hr, hA, hB, hC, hD⟩
    refine ⟨reflect O, r, hr, ?_, ?_, ?_, ?_⟩
    · rw [← dist_reflect (reflect O) A, hrr]; exact hA
    · rw [← dist_reflect (reflect O) B, hrr]; exact hB
    · rw [← dist_reflect (reflect O) C, hrr]; exact hC
    · rw [← dist_reflect (reflect O) D, hrr]; exact hD
  · rintro ⟨O, r, hr, hA, hB, hC, hD⟩
    refine ⟨reflect O, r, hr, ?_, ?_, ?_, ?_⟩
    · rw [dist_reflect]; exact hA
    · rw [dist_reflect]; exact hB
    · rw [dist_reflect]; exact hC
    · rw [dist_reflect]; exact hD

private lemma cosAngle_reflect (A B C : Plane) :
    cosAngle (reflect A) (reflect B) (reflect C) = cosAngle A B C := by
  unfold cosAngle
  rw [← reflect_sub, ← reflect_sub, dot_reflect, dist_reflect, dist_reflect]

/-- Main theorem: IMO 2004 Problem 5. -/
public theorem imo_2004_p5 : statement := by
  intro A B C D P hconv hnotB _hnotD hins hcosB hcosD
  rcases hconv with ⟨hABC, hBCD, hCDA, hDAB⟩ | ⟨hABC, hBCD, hCDA, hDAB⟩
  · rcases hins with ⟨_, hABP, hBCP, hCDP, hDAP⟩ | ⟨hABC', _, _, _, _⟩
    · exact main_pos A B C D P hABC hBCD hCDA hDAB hABP hBCP hCDP hDAP hnotB hcosB hcosD
    · linarith
  · rcases hins with ⟨hABC', _, _, _, _⟩ | ⟨_, hABP, hBCP, hCDP, hDAP⟩
    · linarith
    · have hpos := main_pos (reflect A) (reflect B) (reflect C) (reflect D) (reflect P)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [orient_reflect]; linarith)
        (by rw [onInternalAngleBisector_reflect]; exact hnotB)
        (by rw [cosAngle_reflect, cosAngle_reflect]; exact hcosB)
        (by rw [cosAngle_reflect, cosAngle_reflect]; exact hcosD)
      rw [cyclicQuadrilateral_reflect, dist_reflect, dist_reflect] at hpos
      exact hpos

end Imo2004P5
