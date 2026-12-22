/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1988/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1988P5` -> `Imo1988P5`; `public theorem main`
-> `public theorem imo_1988_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Module

open scoped RealInnerProductSpace

namespace Imo1988P5

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product in the plane. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `Z` lies on the line through `X` and `Y`. -/
@[expose] public def onLine (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, Z = X + t • (Y - X)

/-- `Z` lies on the closed segment `XY`. -/
@[expose] public def onSegment (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Z = (1 - t) • X + t • Y

/-- The three points `X`, `Y`, `Z` are collinear. -/
@[expose] public def collinear (X Y Z : Plane) : Prop :=
  cross (Y - X) (Z - X) = 0

/-- `ABC` is a non-degenerate triangle right-angled at `A`. -/
@[expose] public noncomputable def rightTriangleAt (A B C : Plane) : Prop :=
  0 < dist A B ∧ 0 < dist A C ∧ dot (B - A) (C - A) = 0

/-- `D` is the foot of the altitude from `A` to the line `BC`. -/
@[expose] public noncomputable def isAltitudeFoot (D A B C : Plane) : Prop :=
  onLine B C D ∧ dot (A - D) (C - B) = 0

/-- The incenter of a triangle, computed by the standard side-length weighted
barycentric formula
`(a X + b Y + c Z) / (a + b + c)` with `a = |YZ|`, `b = |ZX|`, `c = |XY|`.
For a non-degenerate triangle this is the intersection of the internal angle
bisectors. -/
@[expose] public noncomputable def incenter (X Y Z : Plane) : Plane :=
  ((dist Y Z + dist Z X + dist X Y)⁻¹) •
    (dist Y Z • X + dist Z X • Y + dist X Y • Z)

/-- The (unsigned) area of triangle `XYZ`. -/
@[expose] public noncomputable def triangleArea (X Y Z : Plane) : ℝ :=
  |cross (Y - X) (Z - X)| / 2

/-- Complete statement of IMO 1988 Problem 5.

For every non-degenerate triangle `ABC` right-angled at `A`, with `D` the foot
of the altitude from `A`, `I₁`, `I₂` the incenters of `ABD`, `ACD`, and
`K`, `L` the points where the line `I₁I₂` meets the sides `AB`, `AC`, the area
`S` of `ABC` and the area `T` of `AKL` satisfy `S ≥ 2T`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D I₁ I₂ K L : Plane,
    rightTriangleAt A B C →
      isAltitudeFoot D A B C →
        I₁ = incenter A B D →
          I₂ = incenter A C D →
            onSegment A B K →
              onSegment A C L →
                collinear I₁ I₂ K →
                  collinear I₁ I₂ L →
                    I₁ ≠ I₂ →
                      triangleArea A B C ≥ 2 * triangleArea A K L


/-! ### Basic vector identities -/

private lemma norm_sq_coord (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma dot_self (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [norm_sq_coord]; simp [dot]; ring

private lemma dist_sq_dot (u v : Plane) : dist u v ^ 2 = dot (u - v) (u - v) := by
  rw [dot_self, dist_eq_norm]

private lemma inner_eq_dot (u v : Plane) : ⟪u, v⟫ = dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, dotProduct, Fin.sum_univ_two]; ring

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by simp [dot]; ring
private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by simp [dot]; ring
private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by simp [dot]; ring
private lemma dot_smul_right (u v : Plane) (x : ℝ) : dot u (x • v) = x * dot u v := by simp [dot]; ring
private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by simp [dot]; ring
private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by simp [dot]; ring
private lemma dot_smul_left (u v : Plane) (x : ℝ) : dot (x • u) v = x * dot u v := by simp [dot]; ring
private lemma dot_neg_left (u v : Plane) : dot (-u) v = - dot u v := by simp [dot]; ring
private lemma dot_neg_right (u v : Plane) : dot u (-v) = - dot u v := by simp [dot]; ring
private lemma cross_self (u : Plane) : cross u u = 0 := by simp [cross]; ring
private lemma cross_antisymm (u v : Plane) : cross v u = - cross u v := by simp [cross]; ring
private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by simp [cross]; ring
private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by simp [cross]; ring
private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by simp [cross]; ring
private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by simp [cross]; ring
private lemma cross_smul_right (u v : Plane) (x : ℝ) : cross u (x • v) = x * cross u v := by simp [cross]; ring
private lemma cross_smul_left (x : ℝ) (u v : Plane) : cross (x • u) v = x * cross u v := by simp [cross]; ring

private lemma cross_sq_add_dot_sq (u v : Plane) :
    cross u v ^ 2 + dot u v ^ 2 = dot u u * dot v v := by
  rw [dot_self, dot_self, norm_sq_coord u, norm_sq_coord v]
  simp [dot, cross]; ring

private lemma dot_sq_mul_cross_sq {u v : Plane} (huv : dot u v = 0) :
    cross u v ^ 2 = dot u u * dot v v := by
  have h := cross_sq_add_dot_sq u v
  rw [huv] at h
  nlinarith [h]

private lemma cross_ne_zero_of_ortho {u v : Plane} (hu : dot u u ≠ 0) (hv : dot v v ≠ 0)
    (huv : dot u v = 0) : cross u v ≠ 0 := by
  have h := dot_sq_mul_cross_sq huv
  intro hc
  rw [hc] at h
  have : dot u u * dot v v = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hu h1
  · exact hv h1

/-! ### Orthonormal coordinates -/

private lemma exists_orthonormal_basis (e1 e2 : Plane)
    (h1 : dot e1 e1 = 1) (h2 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, b 0 = e1 ∧ b 1 = e2 := by
  have hdiag1 : ⟪e1, e1⟫ = 1 := by rw [inner_eq_dot]; exact h1
  have hdiag2 : ⟪e2, e2⟫ = 1 := by rw [inner_eq_dot]; exact h2
  have hoff12 : ⟪e1, e2⟫ = 0 := by rw [inner_eq_dot]; exact h12
  have hoff21 : ⟪e2, e1⟫ = 0 := by rw [inner_eq_dot, dot_comm]; exact h12
  let e : Fin 2 → Plane := ![e1, e2]
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [e] using hdiag1
    · simpa [e] using hoff12
    · simpa [e] using hoff21
    · simpa [e] using hdiag2
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ Plane := by simp
  let B : Module.Basis (Fin 2) ℝ Plane := basisOfOrthonormalOfCardEqFinrank horth hcard
  have hB : Orthonormal ℝ B := by
    rw [show (B : Fin 2 → Plane) = e from coe_basisOfOrthonormalOfCardEqFinrank horth hcard]
    exact horth
  let b : OrthonormalBasis (Fin 2) ℝ Plane := B.toOrthonormalBasis hB
  have hcoe : (b : Fin 2 → Plane) = e := by
    rw [show b = B.toOrthonormalBasis hB from rfl, Module.Basis.coe_toOrthonormalBasis]
    exact coe_basisOfOrthonormalOfCardEqFinrank horth hcard
  refine ⟨b, ?_, ?_⟩
  · rw [hcoe]; rfl
  · rw [hcoe]; rfl

private lemma decomp_of_ortho {e1 e2 : Plane}
    (h1 : dot e1 e1 = 1) (h2 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) (x : Plane) :
    x = dot e1 x • e1 + dot e2 x • e2 := by
  obtain ⟨b, hb0, hb1⟩ := exists_orthonormal_basis e1 e2 h1 h2 h12
  have h := (b.sum_repr' x).symm
  rw [Fin.sum_univ_two] at h
  rw [hb0, hb1, inner_eq_dot, inner_eq_dot] at h
  exact h


private lemma dot_coords {e1 e2 : Plane}
    (h1 : dot e1 e1 = 1) (h2 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) (x y : Plane) :
    dot x y = dot e1 x * dot e1 y + dot e2 x * dot e2 y := by
  have h21 : dot e2 e1 = 0 := by rw [dot_comm]; exact h12
  rw [decomp_of_ortho h1 h2 h12 x, decomp_of_ortho h1 h2 h12 y]
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
  rw [h1, h2, h12, h21]
  ring

private lemma dot_coords_self {e1 e2 : Plane}
    (h1 : dot e1 e1 = 1) (h2 : dot e2 e2 = 1) (h12 : dot e1 e2 = 0) (x : Plane) :
    dot x x = dot e1 x ^ 2 + dot e2 x ^ 2 := by
  have h := dot_coords h1 h2 h12 x x
  nlinarith [h]

private lemma incenter_sub_left (X Y Z : Plane)
    (hS : dist Y Z + dist Z X + dist X Y ≠ 0) :
    incenter X Y Z - X = (dist Y Z + dist Z X + dist X Y)⁻¹ •
      (dist Z X • (Y - X) + dist X Y • (Z - X)) := by
  set a := dist Y Z
  set b := dist Z X
  set c := dist X Y
  set S := a + b + c
  have hS' : S ≠ 0 := hS
  have hL : S • (incenter X Y Z - X) = b • (Y - X) + c • (Z - X) := by
    unfold incenter
    rw [show dist Y Z + dist Z X + dist X Y = S from rfl]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hS', one_smul]
    rw [show S = a + b + c from rfl]
    module
  have hR : S • (S⁻¹ • (b • (Y - X) + c • (Z - X))) = b • (Y - X) + c • (Z - X) := by
    rw [smul_smul, mul_inv_cancel₀ hS', one_smul]
  have hEq : S • (incenter X Y Z - X) = S • (S⁻¹ • (b • (Y - X) + c • (Z - X))) := by
    rw [hL, hR]
  exact (smul_right_injective Plane hS') hEq


private lemma altitude_decomp {A B C D : Plane} {u v w : ℝ}
    (hw : 0 < w)
    (hb : dot (B - A) (B - A) = u ^ 2)
    (hc : dot (C - A) (C - A) = v ^ 2)
    (hbc : dot (B - A) (C - A) = 0)
    (hw2 : w ^ 2 = u ^ 2 + v ^ 2)
    (hDline : onLine B C D) (hDperp : dot (A - D) (C - B) = 0) :
    D - A = (v ^ 2 / w ^ 2) • (B - A) + (u ^ 2 / w ^ 2) • (C - A) := by
  let b := B - A
  let c := C - A
  obtain ⟨s, hs⟩ := hDline
  have hd : D - A = (1 - s) • b + s • c := by
    rw [show D = B + s • (C - B) from hs]
    simp only [b, c]
    module
  have hperpb : dot (A - D) (C - B) = 0 := hDperp
  have hperpb' : dot (D - A) (c - b) = 0 := by
    have h1 : A - D = -(D - A) := by abel
    have h2 : C - B = c - b := by simp [b, c]
    rw [h1, h2, dot_neg_left] at hperpb
    exact neg_eq_zero.mp hperpb
  have hdot : dot ((1 - s) • b + s • c) (c - b) = 0 := by
    rwa [← hd]
  have hexp : dot ((1 - s) • b + s • c) (c - b) = -(1 - s) * u ^ 2 + s * v ^ 2 := by
    simp only [dot_add_left, dot_sub_right, dot_smul_left]
    rw [hbc, dot_comm c b, hbc, hb, hc]
    ring
  rw [hexp] at hdot
  have hsw2 : s * w ^ 2 = s * u ^ 2 + s * v ^ 2 := by rw [hw2]; ring
  have h1 : s * v ^ 2 = (1 - s) * u ^ 2 := by linarith [hdot]
  have hsw : s * w ^ 2 = u ^ 2 := by nlinarith [hsw2, h1]
  have hw2ne : w ^ 2 ≠ 0 := by positivity
  have hs_eq : s = u ^ 2 / w ^ 2 := by
    rw [eq_div_iff hw2ne]
    exact hsw
  have hcoef : 1 - u ^ 2 / w ^ 2 = v ^ 2 / w ^ 2 := by
    field_simp [hw2ne]
    nlinarith [hw2]
  rw [hd, hs_eq, hcoef]


private lemma norm_eq_of_sq {x : Plane} {s : ℝ} (hs : 0 ≤ s) (h : dot x x = s ^ 2) : ‖x‖ = s := by
  have h1 : ‖x‖ ^ 2 = s ^ 2 := by rw [← dot_self]; exact h
  exact (sq_eq_sq₀ (norm_nonneg x) hs).mp h1

private lemma altitude_facts {A B C D : Plane} {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hb : dot (B - A) (B - A) = u ^ 2)
    (hc : dot (C - A) (C - A) = v ^ 2)
    (hbc : dot (B - A) (C - A) = 0)
    (hw2 : w ^ 2 = u ^ 2 + v ^ 2)
    (hBC : dist B C = w)
    (hDline : onLine B C D) (hDperp : dot (A - D) (C - B) = 0) :
    dot (B - A) (D - A) = u ^ 2 * v ^ 2 / w ^ 2 ∧
    dot (C - A) (D - A) = u ^ 2 * v ^ 2 / w ^ 2 ∧
    dist B D = u ^ 2 / w ∧
    dist D A = u * v / w ∧
    dist C D = v ^ 2 / w := by
  let b := B - A
  let c := C - A
  let d := D - A
  have hw2ne : w ^ 2 ≠ 0 := by positivity
  have hd : d = (v ^ 2 / w ^ 2) • b + (u ^ 2 / w ^ 2) • c :=
    altitude_decomp hw hb hc hbc hw2 hDline hDperp
  have hbb : dot b b = u ^ 2 := hb
  have hcc : dot c c = v ^ 2 := hc
  have hbc0 : dot b c = 0 := hbc
  have hcb0 : dot c b = 0 := by rw [dot_comm]; exact hbc0
  have hbd : dot b d = u ^ 2 * v ^ 2 / w ^ 2 := by
    rw [hd, dot_add_right, dot_smul_right, dot_smul_right, hbb, hbc0]
    field_simp [hw2ne]; ring
  have hcd : dot c d = u ^ 2 * v ^ 2 / w ^ 2 := by
    rw [hd, dot_add_right, dot_smul_right, dot_smul_right, hcb0, hcc]
    field_simp [hw2ne]; ring
  have hbc_norm : ‖b - c‖ = w := by
    have h := hBC
    rw [dist_eq_norm, show B - C = b - c by simp [b, c]] at h
    exact h
  have hcoefB : 1 - v ^ 2 / w ^ 2 = u ^ 2 / w ^ 2 := by
    field_simp [hw2ne]; nlinarith [hw2]
  have hcoefC : 1 - u ^ 2 / w ^ 2 = v ^ 2 / w ^ 2 := by
    field_simp [hw2ne]; nlinarith [hw2]
  have hBDvec : b - d = (u ^ 2 / w ^ 2) • (b - c) := by
    rw [hd]
    have h1 : b - ((v ^ 2 / w ^ 2) • b + (u ^ 2 / w ^ 2) • c)
        = (1 - v ^ 2 / w ^ 2) • b - (u ^ 2 / w ^ 2) • c := by module
    rw [h1, hcoefB]; conv_rhs => rw [smul_sub]
  have hCDvec : c - d = (v ^ 2 / w ^ 2) • (c - b) := by
    rw [hd]
    have h1 : c - ((v ^ 2 / w ^ 2) • b + (u ^ 2 / w ^ 2) • c)
        = (1 - u ^ 2 / w ^ 2) • c - (v ^ 2 / w ^ 2) • b := by module
    rw [h1, hcoefC]; conv_rhs => rw [smul_sub]
  have hcb_norm : ‖c - b‖ = w := by rw [norm_sub_rev]; exact hbc_norm
  have hBD : dist B D = u ^ 2 / w := by
    have hvec : B - D = b - d := by simp [b, d]
    rw [dist_eq_norm, hvec, hBDvec, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 2 / w ^ 2), hbc_norm]
    field_simp [ne_of_gt hw]
  have hCD : dist C D = v ^ 2 / w := by
    have hvec : C - D = c - d := by simp [c, d]
    rw [dist_eq_norm, hvec, hCDvec, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ v ^ 2 / w ^ 2), hcb_norm]
    field_simp [ne_of_gt hw]
  have hdd : dot d d = (u * v / w) ^ 2 := by
    rw [hd, show dot ((v ^ 2 / w ^ 2) • b + (u ^ 2 / w ^ 2) • c)
        ((v ^ 2 / w ^ 2) • b + (u ^ 2 / w ^ 2) • c)
        = (v ^ 2 / w ^ 2) ^ 2 * dot b b + (u ^ 2 / w ^ 2) ^ 2 * dot c c by
      simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right]
      rw [dot_comm c b, hbc]; ring]
    rw [hb, hc]
    field_simp [hw2ne]
    nlinarith [hw2]
  have hDA : dist D A = u * v / w := by
    rw [dist_eq_norm]
    have hvec : D - A = d := by simp [d]
    rw [hvec]
    exact norm_eq_of_sq (by positivity) hdd
  exact ⟨hbd, hcd, hBD, hDA, hCD⟩


private lemma dot_of_dist_eq {O X : Plane} {s : ℝ} (h : dist O X = s) :
    dot (X - O) (X - O) = s ^ 2 := by
  have h1 : ‖X - O‖ = s := by
    simpa [dist_eq_norm, norm_sub_rev] using h
  rw [dot_self, h1]

private lemma parallel_of_cross_eq_zero {u v : Plane} (hu : u ≠ 0) (h : cross u v = 0) :
    ∃ t : ℝ, v = t • u := by
  have hc : u 0 * v 1 - u 1 * v 0 = 0 := h
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i; fin_cases i <;> simp [hu0, h1]
    have hv0 : v 0 = 0 := by
      have hc' : u 1 * v 0 = 0 := by
        have := hc
        rw [hu0] at this
        simpa using this
      exact (mul_eq_zero.mp hc').resolve_left hu1
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [hv0, hu0]; simp
    · change v 1 = v 1 / u 1 * u 1
      field_simp
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · change v 0 = v 0 / u 0 * u 0
      field_simp
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      nlinarith [hc]



public theorem imo_1988_p5 : statement := by
  intro A B C D I₁ I₂ K L hrt halt hI1 hI2 hKseg hLseg hKcol hLcol hIne
  obtain ⟨hABpos, hACpos, hbc0_raw⟩ := hrt
  obtain ⟨hDline, hDperp⟩ := halt
  let u := dist A B
  let v := dist A C
  let w := dist B C
  let b := B - A
  let c := C - A
  let d := D - A
  have hu : 0 < u := hABpos
  have hv : 0 < v := hACpos
  have hune : u ≠ 0 := ne_of_gt hu
  have hvne : v ≠ 0 := ne_of_gt hv
  have hAB_eq : dist A B = u := rfl
  have hAC_eq : dist A C = v := rfl
  have hb : dot b b = u ^ 2 := by
    simpa [b, u] using dot_of_dist_eq (O := A) (X := B) (s := u) rfl
  have hc : dot c c = v ^ 2 := by
    simpa [c, v] using dot_of_dist_eq (O := A) (X := C) (s := v) rfl
  have hbc0 : dot b c = 0 := by simpa [b, c] using hbc0_raw
  have hBCne : B ≠ C := by
    intro hBC
    have hbc_eq : b = c := by
      have := congrArg (fun X : Plane => X - A) hBC
      simpa [b, c] using this
    rw [hbc_eq] at hbc0
    nlinarith [hb, hbc0, hu]
  have hw : 0 < w := by
    simpa [w] using dist_pos.mpr hBCne
  have hwne : w ≠ 0 := ne_of_gt hw
  have hw2 : w ^ 2 = u ^ 2 + v ^ 2 := by
    have h := dot_of_dist_eq (O := B) (X := C) (s := w) rfl
    have hcb : C - B = c - b := by simp [b, c]
    rw [hcb] at h
    have hh : dot (c - b) (c - b) = u ^ 2 + v ^ 2 := by
      rw [show dot (c - b) (c - b) = dot c c - 2 * dot c b + dot b b by simp [dot]; ring]
      rw [dot_comm c b, hbc0, hb, hc]; ring
    rw [← h, hh]
  have hfacts := altitude_facts hu hv hw hb hc hbc0 hw2 rfl hDline hDperp
  obtain ⟨hbd, hcd, hBD, hDA, hCD⟩ := hfacts
  let e1 := u⁻¹ • b
  let e2 := v⁻¹ • c
  let q := e1 + e2
  have he1 : dot e1 e1 = 1 := by
    rw [show e1 = u⁻¹ • b from rfl, dot_smul_left, dot_smul_right, hb]
    field_simp [hune]
  have he2 : dot e2 e2 = 1 := by
    rw [show e2 = v⁻¹ • c from rfl, dot_smul_left, dot_smul_right, hc]
    field_simp [hvne]
  have he12 : dot e1 e2 = 0 := by
    rw [show e1 = u⁻¹ • b from rfl, show e2 = v⁻¹ • c from rfl,
      dot_smul_left, dot_smul_right, hbc0]
    ring
  have hqb : dot q (B - A) = u := by
    have h1 : dot e1 (B - A) = u := by
      rw [show e1 = u⁻¹ • b from rfl, show B - A = b from rfl, dot_smul_left, hb]
      field_simp [hune]
    have h2 : dot e2 (B - A) = 0 := by
      rw [show e2 = v⁻¹ • c from rfl, show B - A = b from rfl, dot_smul_left,
        dot_comm c b, hbc0]
      ring
    rw [show q = e1 + e2 from rfl, dot_add_left, h1, h2]; ring
  have hqc : dot q (C - A) = v := by
    have h1 : dot e1 (C - A) = 0 := by
      rw [show e1 = u⁻¹ • b from rfl, show C - A = c from rfl, dot_smul_left, hbc0]
      ring
    have h2 : dot e2 (C - A) = v := by
      rw [show e2 = v⁻¹ • c from rfl, show C - A = c from rfl, dot_smul_left, hc]
      field_simp [hvne]
    rw [show q = e1 + e2 from rfl, dot_add_left, h1, h2]; ring
  have hqd : dot q (D - A) = u * v * (u + v) / w ^ 2 := by
    have h1 : dot e1 (D - A) = u⁻¹ * dot b (D - A) := by
      rw [show e1 = u⁻¹ • b from rfl, dot_smul_left]
    have h2 : dot e2 (D - A) = v⁻¹ * dot c (D - A) := by
      rw [show e2 = v⁻¹ • c from rfl, dot_smul_left]
    rw [show q = e1 + e2 from rfl, dot_add_left, h1, h2, hbd, hcd]
    field_simp [hune, hvne, ne_of_gt hw]
    ring
  have hS1 : dist B D + dist D A + dist A B ≠ 0 := by
    rw [hBD, hDA, hAB_eq]
    have h1 : 0 < u ^ 2 / w := by positivity
    have h2 : 0 < u * v / w := by positivity
    linarith
  have hS2 : dist C D + dist D A + dist A C ≠ 0 := by
    rw [hCD, hDA, hAC_eq]
    have h1 : 0 < v ^ 2 / w := by positivity
    have h2 : 0 < u * v / w := by positivity
    linarith
  have hI1line : dot q (I₁ - A) = u * v / w := by
    rw [hI1, incenter_sub_left A B D hS1]
    rw [dot_smul_right, dot_add_right, dot_smul_right, dot_smul_right]
    rw [hDA, hqb, hqd, hAB_eq, hBD]
    field_simp [hune, hvne, hwne]
    ring
  have hI2line : dot q (I₂ - A) = u * v / w := by
    rw [hI2, incenter_sub_left A C D hS2]
    rw [dot_smul_right, dot_add_right, dot_smul_right, dot_smul_right]
    rw [hDA, hqc, hqd, hAC_eq, hCD]
    field_simp [hune, hvne, hwne]
    ring
  have hI1ne : I₂ - I₁ ≠ 0 := by
    intro h0
    apply hIne
    exact (sub_eq_zero.mp h0).symm
  have hKline : dot q (K - A) = u * v / w := by
    obtain ⟨t, ht⟩ := parallel_of_cross_eq_zero (u := I₂ - I₁) (v := K - I₁)
      hI1ne (by simpa [collinear] using hKcol)
    have hKsub : K - A = (I₁ - A) + t • (I₂ - I₁) := by rw [← ht]; abel
    have hdiff : dot q (I₂ - I₁) = 0 := by
      have hvec : I₂ - I₁ = (I₂ - A) - (I₁ - A) := by abel
      rw [hvec, dot_sub_right, hI2line, hI1line]; ring
    rw [hKsub, dot_add_right, dot_smul_right, hdiff, hI1line]; ring
  have hLline : dot q (L - A) = u * v / w := by
    obtain ⟨t, ht⟩ := parallel_of_cross_eq_zero (u := I₂ - I₁) (v := L - I₁)
      hI1ne (by simpa [collinear] using hLcol)
    have hLsub : L - A = (I₁ - A) + t • (I₂ - I₁) := by rw [← ht]; abel
    have hdiff : dot q (I₂ - I₁) = 0 := by
      have hvec : I₂ - I₁ = (I₂ - A) - (I₁ - A) := by abel
      rw [hvec, dot_sub_right, hI2line, hI1line]; ring
    rw [hLsub, dot_add_right, dot_smul_right, hdiff, hI1line]; ring
  obtain ⟨tK, htK0, htK1, hKform⟩ := hKseg
  obtain ⟨tL, htL0, htL1, hLform⟩ := hLseg
  have hK_A : K - A = tK • (B - A) := by
    rw [hKform]; module
  have hL_A : L - A = tL • (C - A) := by
    rw [hLform]; module
  have hKcoef : tK * u = u * v / w := by
    have := hKline
    rw [hK_A, dot_smul_right, hqb] at this
    exact this
  have hLcoef : tL * v = u * v / w := by
    have := hLline
    rw [hL_A, dot_smul_right, hqc] at this
    exact this
  have htK : tK = v / w := by
    have h : (tK - v / w) * u = 0 := by
      rw [sub_mul, hKcoef]
      field_simp [hwne]
      ring
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · exact absurd h1 hune
  have htL : tL = u / w := by
    have h : (tL - u / w) * v = 0 := by
      rw [sub_mul, hLcoef]
      field_simp [hwne]
      ring
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · exact absurd h1 hvne
  have hcross_abs : |cross b c| = u * v := by
    have hsq : |cross b c| ^ 2 = (u * v) ^ 2 := by
      rw [sq_abs, dot_sq_mul_cross_sq hbc0, hb, hc]; ring
    exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (le_of_lt hu) (le_of_lt hv))).mp hsq
  have hSarea : triangleArea A B C = u * v / 2 := by
    rw [triangleArea, show B - A = b from rfl, show C - A = c from rfl, hcross_abs]
  have hTarea : triangleArea A K L = u ^ 2 * v ^ 2 / (2 * w ^ 2) := by
    rw [triangleArea, hK_A, hL_A, show B - A = b from rfl, show C - A = c from rfl,
      cross_smul_left, cross_smul_right, abs_mul, abs_mul,
      abs_of_pos (by rw [htK]; exact div_pos hv hw),
      abs_of_pos (by rw [htL]; exact div_pos hu hw), hcross_abs]
    rw [htK, htL]
    field_simp [hwne]
  rw [hSarea, hTarea]
  have hdiff : 0 ≤ u * v * (u - v) ^ 2 :=
    mul_nonneg (mul_nonneg (le_of_lt hu) (le_of_lt hv)) (sq_nonneg _)
  field_simp [hune, hvne, hwne]
  nlinarith [hw2, hdiff]

end Imo1988P5
