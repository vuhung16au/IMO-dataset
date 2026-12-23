/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1975/P3.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1975P3` -> `Imo1975P3`; `public theorem main`
-> `public theorem imo_1975_p3`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module

open scoped RealInnerProductSpace BigOperators

namespace Imo1975P3

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- `W` and `Z` lie on opposite strict sides of the line through `X` and `Y`.
This encodes the word "externally": the apex of a triangle built externally
on side `XY` lies on the side opposite the remaining vertex of `ABC`. -/
@[expose] public def oppositeSide (X Y Z W : Plane) : Prop :=
  cross (Y - X) (Z - X) * cross (Y - X) (W - X) < 0

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt B A R` is `∠ABR`, `angleAt A B R` is `∠BAR`,
`angleAt B C P` is `∠CBP`, `angleAt C B P` is `∠BCP`, `angleAt A C Q` is
`∠CAQ`, `angleAt C A Q` is `∠ACQ`, and `angleAt R Q P` is `∠QRP`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The configuration of IMO 1975 Problem 3: `ABC` is a non-degenerate
triangle; `R`, `P`, `Q` are external to sides `AB`, `BC`, `CA` respectively;
and the prescribed angles are `∠ABR = ∠BAR = 15°`,
`∠CBP = 45°`, `∠BCP = 30°`, `∠CAQ = 45°`, `∠ACQ = 30°`. -/
@[expose] public noncomputable def validConfig
    (A B C R P Q : Plane) : Prop :=
  noncollinear A B C ∧
    oppositeSide A B C R ∧
    oppositeSide B C A P ∧
    oppositeSide C A B Q ∧
    angleAt B A R = Real.pi / 12 ∧
    angleAt A B R = Real.pi / 12 ∧
    angleAt B C P = Real.pi / 4 ∧
    angleAt C B P = Real.pi / 6 ∧
    angleAt A C Q = Real.pi / 4 ∧
    angleAt C A Q = Real.pi / 6

/-- Complete statement of IMO 1975 Problem 3: for every configuration of the
external triangles as specified, `∠QRP = 90°` and `QR = RP`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C R P Q : Plane,
    validConfig A B C R P Q →
      angleAt R Q P = Real.pi / 2 ∧ dist Q R = dist R P

private noncomputable def J (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

private lemma inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma decomp {d : Plane} (hd : d ≠ 0) (x : Plane) :
    x = (⟪d, x⟫ / ⟪d, d⟫) • d + (cross d x / ⟪d, d⟫) • J d := by
  have hdd : ⟪d, d⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hd)
  have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq]
    ring
  ext i
  fin_cases i
  · simp [J, cross, inner_eq]
    field_simp
    rw [hnorm]
    ring
  · simp [J, cross, inner_eq]
    field_simp
    rw [hnorm]
    ring

private lemma J_sub (u v : Plane) : J (u - v) = J u - J v := by
  ext i
  fin_cases i
  · simp [J]; ring
  · simp [J]

private lemma cross_sq (u v : Plane) :
    cross u v ^ 2 = ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  rw [inner_eq, inner_eq, inner_eq]
  simp [cross]
  ring

private lemma dot_of_angle {x y : Plane} {θ : ℝ}
    (h : InnerProductGeometry.angle x y = θ) :
    ⟪x, y⟫ = ‖x‖ * ‖y‖ * Real.cos θ := by
  have hc := InnerProductGeometry.cos_angle_mul_norm_mul_norm x y
  rw [h] at hc
  rw [← hc]
  ring

private lemma cross_abs_of_angle {x y : Plane} {θ : ℝ}
    (h : InnerProductGeometry.angle x y = θ) :
    |cross x y| = ‖x‖ * ‖y‖ * Real.sin θ := by
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm x y
  rw [h] at hsin
  have hcs : ⟪x, x⟫ * ⟪y, y⟫ - ⟪x, y⟫ * ⟪x, y⟫ = cross x y ^ 2 := by
    rw [cross_sq]
    ring
  rw [hcs, Real.sqrt_sq_eq_abs] at hsin
  rw [mul_comm (‖x‖ * ‖y‖) (Real.sin θ)]
  exact hsin.symm

private lemma tan_angle_relation {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) {θ : ℝ}
    (hθ0 : 0 < θ) (hθπ2 : θ < Real.pi / 2)
    (h : InnerProductGeometry.angle x y = θ) :
    0 < ⟪x, y⟫ ∧ |cross x y| = Real.tan θ * ⟪x, y⟫ := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hdot := dot_of_angle h
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hdotpos : 0 < ⟪x, y⟫ := by
    rw [hdot]
    positivity
  have hcross := cross_abs_of_angle h
  refine ⟨hdotpos, ?_⟩
  rw [hcross, hdot, Real.tan_eq_sin_div_cos]
  field_simp [ne_of_gt hcos]

private lemma R_det {A B R : Plane} (hAB : A ≠ B) {s : ℝ} (hs2 : s ^ 2 = 1)
    (hside : 0 < s * cross (A - B) (R - B))
    (h1 : angleAt B A R = Real.pi / 12)
    (h2 : angleAt A B R = Real.pi / 12) :
    R = (1 / 2 : ℝ) • (A + B) - (s * (Real.tan (Real.pi / 12) / 2)) • J (B - A) := by
  let d : Plane := A - B
  let X : Plane := R - B
  have hd : d ≠ 0 := sub_ne_zero.mpr hAB
  have hangle1 : InnerProductGeometry.angle d X = Real.pi / 12 := by
    simpa [angleAt, d, X] using h1
  have hX : X ≠ 0 := by
    intro hX0
    rw [hX0, InnerProductGeometry.angle_zero_right] at hangle1
    linarith [Real.pi_pos]
  have htan1 := tan_angle_relation hd hX
    (θ := Real.pi / 12) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle1
  have hBA : B - A = -d := by dsimp [d]; abel
  have hRA : R - A = X - d := by dsimp [X, d]; abel
  have hangle2 : InnerProductGeometry.angle (-d) (X - d) = Real.pi / 12 := by
    have h := h2
    unfold angleAt at h
    rw [hBA, hRA] at h
    exact h
  have hY : X - d ≠ 0 := by
    intro hY0
    rw [hY0, InnerProductGeometry.angle_zero_right] at hangle2
    linarith [Real.pi_pos]
  have htan2 := tan_angle_relation (x := -d) (y := X - d) (neg_ne_zero.mpr hd) hY
    (θ := Real.pi / 12) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle2
  have hdot2_eq : ⟪-d, X - d⟫ = ‖d‖ ^ 2 - ⟪d, X⟫ := by
    have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      ring
    rw [inner_eq, inner_eq, hnorm]
    simp
    ring
  have hcross2_eq : |cross (-d) (X - d)| = |cross d X| := by
    have : cross (-d) (X - d) = -cross d X := by
      simp [cross]
      ring
    rw [this, abs_neg]
  have hB := htan2.2
  rw [hcross2_eq, hdot2_eq] at hB
  have hdotval : ⟪d, X⟫ = ‖d‖ ^ 2 / 2 := by
    have htpos : 0 < Real.tan (Real.pi / 12) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hnormpos : 0 < ‖d‖ ^ 2 := by
      have := norm_pos_iff.mpr hd
      positivity
    nlinarith [htan1.2, hB, htpos, hnormpos]
  have hsign : cross d X = s * |cross d X| := by
    rcases sq_eq_one_iff.mp hs2 with hs1 | hs1
    · subst s
      have hpos : 0 < cross d X := by simpa using hside
      rw [abs_of_pos hpos]
      ring
    · subst s
      have hneg : cross d X < 0 := by
        have := hside
        linarith
      rw [abs_of_neg hneg]
      ring
  have hcrossval : cross d X = s * (Real.tan (Real.pi / 12) * ‖d‖ ^ 2 / 2) := by
    rw [hsign, htan1.2, hdotval]
    ring
  have hddne : ⟪d, d⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hd)
  have hddval : ⟪d, d⟫ = ‖d‖ ^ 2 := real_inner_self_eq_norm_sq d
  have hcoef1 : ⟪d, X⟫ / ⟪d, d⟫ = 1 / 2 := by
    rw [hddval, hdotval]
    field_simp
  have hcoef2 : cross d X / ⟪d, d⟫ = s * Real.tan (Real.pi / 12) / 2 := by
    rw [hddval, hcrossval]
    field_simp
  have hXeq : X = (1 / 2 : ℝ) • d + (s * Real.tan (Real.pi / 12) / 2) • J d := by
    rw [decomp hd X, hcoef1, hcoef2]
  have hR : R = B + ((1 / 2 : ℝ) • d + (s * Real.tan (Real.pi / 12) / 2) • J d) := by
    calc
      R = B + (R - B) := by abel
      _ = B + X := rfl
      _ = B + ((1 / 2 : ℝ) • d + (s * Real.tan (Real.pi / 12) / 2) • J d) := by rw [hXeq]
  calc
    R = B + ((1 / 2 : ℝ) • d + (s * Real.tan (Real.pi / 12) / 2) • J d) := hR
    _ = (1 / 2 : ℝ) • (A + B) -
        (s * (Real.tan (Real.pi / 12) / 2)) • J (B - A) := by
      dsimp [d]
      simp only [J_sub]
      module

private lemma P_det {B C P : Plane} (hBC : B ≠ C) {s : ℝ} (hs2 : s ^ 2 = 1)
    (hside : s * cross (C - B) (P - B) < 0)
    (h1 : angleAt B C P = Real.pi / 4)
    (h2 : angleAt C B P = Real.pi / 6) :
    P = B + ((Real.sqrt 3 - 1) / 2) • (C - B) -
      (s * ((Real.sqrt 3 - 1) / 2)) • J (C - B) := by
  let u : Plane := C - B
  let X : Plane := P - B
  have hu : u ≠ 0 := sub_ne_zero.mpr hBC.symm
  have hangle1 : InnerProductGeometry.angle u X = Real.pi / 4 := by
    simpa [angleAt, u, X] using h1
  have hX : X ≠ 0 := by
    intro hX0
    rw [hX0, InnerProductGeometry.angle_zero_right] at hangle1
    linarith [Real.pi_pos]
  have htan1 := tan_angle_relation hu hX
    (θ := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle1
  have htan1' : |cross u X| = ⟪u, X⟫ := by
    have h := htan1.2
    rw [Real.tan_pi_div_four] at h
    simpa using h
  have hCB : B - C = -u := by dsimp [u]; abel
  have hPC : P - C = X - u := by dsimp [X, u]; abel
  have hangle2 : InnerProductGeometry.angle (-u) (X - u) = Real.pi / 6 := by
    have h := h2
    unfold angleAt at h
    rw [hCB, hPC] at h
    exact h
  have hY : X - u ≠ 0 := by
    intro hY0
    rw [hY0, InnerProductGeometry.angle_zero_right] at hangle2
    linarith [Real.pi_pos]
  have htan2 := tan_angle_relation (x := -u) (y := X - u) (neg_ne_zero.mpr hu) hY
    (θ := Real.pi / 6) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle2
  have hdot2_eq : ⟪-u, X - u⟫ = ‖u‖ ^ 2 - ⟪u, X⟫ := by
    have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      ring
    rw [inner_eq, inner_eq, hnorm]
    simp
    ring
  have hcross2_eq : |cross (-u) (X - u)| = |cross u X| := by
    have : cross (-u) (X - u) = -cross u X := by
      simp [cross]
      ring
    rw [this, abs_neg]
  have h2' : Real.sqrt 3 * |cross u X| = ‖u‖ ^ 2 - ⟪u, X⟫ := by
    have h := htan2.2
    rw [hcross2_eq, hdot2_eq, Real.tan_pi_div_six] at h
    have hsqrt3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt3] at h
    nlinarith [h, hsq]
  have hdotval : ⟪u, X⟫ = (Real.sqrt 3 - 1) / 2 * ‖u‖ ^ 2 := by
    have h := h2'
    rw [htan1'] at h
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [h, hsq, hsqrt3]
  have hsign : cross u X = -s * |cross u X| := by
    rcases sq_eq_one_iff.mp hs2 with hs1 | hs1
    · subst s
      have hneg : cross u X < 0 := by
        have := hside
        simpa using this
      rw [abs_of_neg hneg]
      ring
    · subst s
      have hpos : 0 < cross u X := by
        have := hside
        linarith
      rw [abs_of_pos hpos]
      ring
  have hcrossval : cross u X = -s * ((Real.sqrt 3 - 1) / 2 * ‖u‖ ^ 2) := by
    rw [hsign, htan1', hdotval]
  have hddne : ⟪u, u⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hu)
  have hddval : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hcoef1 : ⟪u, X⟫ / ⟪u, u⟫ = (Real.sqrt 3 - 1) / 2 := by
    rw [hddval, hdotval]
    field_simp
  have hcoef2 : cross u X / ⟪u, u⟫ = -s * ((Real.sqrt 3 - 1) / 2) := by
    rw [hddval, hcrossval]
    field_simp
  have hXeq : X = ((Real.sqrt 3 - 1) / 2 : ℝ) • u +
      (-s * ((Real.sqrt 3 - 1) / 2)) • J u := by
    rw [decomp hu X, hcoef1, hcoef2]
  have hP : P = B + (((Real.sqrt 3 - 1) / 2 : ℝ) • u +
      (-s * ((Real.sqrt 3 - 1) / 2)) • J u) := by
    calc
      P = B + (P - B) := by abel
      _ = B + X := rfl
      _ = B + (((Real.sqrt 3 - 1) / 2 : ℝ) • u +
          (-s * ((Real.sqrt 3 - 1) / 2)) • J u) := by rw [hXeq]
  calc
    P = B + (((Real.sqrt 3 - 1) / 2 : ℝ) • u +
        (-s * ((Real.sqrt 3 - 1) / 2)) • J u) := hP
    _ = B + ((Real.sqrt 3 - 1) / 2) • (C - B) -
        (s * ((Real.sqrt 3 - 1) / 2)) • J (C - B) := by
      dsimp [u]
      simp only [J_sub]
      module

private lemma Q_det {A C Q : Plane} (hAC : A ≠ C) {s : ℝ} (hs2 : s ^ 2 = 1)
    (hside : s * cross (A - C) (Q - C) < 0)
    (h1 : angleAt C A Q = Real.pi / 6)
    (h2 : angleAt A C Q = Real.pi / 4) :
    Q = C + ((3 - Real.sqrt 3) / 2) • (A - C) -
      (s * ((Real.sqrt 3 - 1) / 2)) • J (A - C) := by
  let v : Plane := A - C
  let Y : Plane := Q - C
  have hv : v ≠ 0 := sub_ne_zero.mpr hAC
  have hangle1 : InnerProductGeometry.angle v Y = Real.pi / 6 := by
    simpa [angleAt, v, Y] using h1
  have hY : Y ≠ 0 := by
    intro hY0
    rw [hY0, InnerProductGeometry.angle_zero_right] at hangle1
    linarith [Real.pi_pos]
  have htan1 := tan_angle_relation hv hY
    (θ := Real.pi / 6) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle1
  have hCA : C - A = -v := by dsimp [v]; abel
  have hQA : Q - A = Y - v := by dsimp [Y, v]; abel
  have hangle2 : InnerProductGeometry.angle (-v) (Y - v) = Real.pi / 4 := by
    have h := h2
    unfold angleAt at h
    rw [hCA, hQA] at h
    exact h
  have hZ : Y - v ≠ 0 := by
    intro hZ0
    rw [hZ0, InnerProductGeometry.angle_zero_right] at hangle2
    linarith [Real.pi_pos]
  have htan2 := tan_angle_relation (x := -v) (y := Y - v) (neg_ne_zero.mpr hv) hZ
    (θ := Real.pi / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hangle2
  have hdot2_eq : ⟪-v, Y - v⟫ = ‖v‖ ^ 2 - ⟪v, Y⟫ := by
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq]
      ring
    rw [inner_eq, inner_eq, hnorm]
    simp
    ring
  have hcross2_eq : |cross (-v) (Y - v)| = |cross v Y| := by
    have : cross (-v) (Y - v) = -cross v Y := by
      simp [cross]
      ring
    rw [this, abs_neg]
  have h1' : Real.sqrt 3 * |cross v Y| = ⟪v, Y⟫ := by
    have h := htan1.2
    rw [Real.tan_pi_div_six] at h
    have hsqrt3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp [hsqrt3] at h
    nlinarith [h, hsq]
  have h2' : |cross v Y| = ‖v‖ ^ 2 - ⟪v, Y⟫ := by
    have h := htan2.2
    rw [hcross2_eq, hdot2_eq, Real.tan_pi_div_four] at h
    simpa using h
  have hdotval : ⟪v, Y⟫ = (3 - Real.sqrt 3) / 2 * ‖v‖ ^ 2 := by
    have h := h1'
    rw [h2'] at h
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith [h, hsq, hsqrt3]
  have hsign : cross v Y = -s * |cross v Y| := by
    rcases sq_eq_one_iff.mp hs2 with hs1 | hs1
    · subst s
      have hneg : cross v Y < 0 := by
        have := hside
        simpa using this
      rw [abs_of_neg hneg]
      ring
    · subst s
      have hpos : 0 < cross v Y := by
        have := hside
        linarith
      rw [abs_of_pos hpos]
      ring
  have hcrossval : cross v Y = -s * ((Real.sqrt 3 - 1) / 2 * ‖v‖ ^ 2) := by
    rw [hsign, h2', hdotval]
    ring
  have hddne : ⟪v, v⟫ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hv)
  have hddval : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hcoef1 : ⟪v, Y⟫ / ⟪v, v⟫ = (3 - Real.sqrt 3) / 2 := by
    rw [hddval, hdotval]
    field_simp
  have hcoef2 : cross v Y / ⟪v, v⟫ = -s * ((Real.sqrt 3 - 1) / 2) := by
    rw [hddval, hcrossval]
    field_simp
  have hYeq : Y = ((3 - Real.sqrt 3) / 2 : ℝ) • v +
      (-s * ((Real.sqrt 3 - 1) / 2)) • J v := by
    rw [decomp hv Y, hcoef1, hcoef2]
  have hQ : Q = C + (((3 - Real.sqrt 3) / 2 : ℝ) • v +
      (-s * ((Real.sqrt 3 - 1) / 2)) • J v) := by
    calc
      Q = C + (Q - C) := by abel
      _ = C + Y := rfl
      _ = C + (((3 - Real.sqrt 3) / 2 : ℝ) • v +
          (-s * ((Real.sqrt 3 - 1) / 2)) • J v) := by rw [hYeq]
  calc
    Q = C + (((3 - Real.sqrt 3) / 2 : ℝ) • v +
        (-s * ((Real.sqrt 3 - 1) / 2)) • J v) := hQ
    _ = C + ((3 - Real.sqrt 3) / 2) • (A - C) -
        (s * ((Real.sqrt 3 - 1) / 2)) • J (A - C) := by
      dsimp [v]
      simp only [J_sub]
      module

private noncomputable def sgn (t : ℝ) : ℝ := if 0 < t then 1 else -1

private lemma sgn_sq (t : ℝ) : sgn t ^ 2 = 1 := by
  unfold sgn
  split_ifs <;> norm_num

private lemma sgn_mul_pos {t : ℝ} (ht : t ≠ 0) : 0 < sgn t * t := by
  unfold sgn
  split_ifs with h
  · simpa using h
  · have hneg : t < 0 := by
      rcases lt_or_gt_of_ne (Ne.symm ht) with hlt | hgt
      · exact absurd hlt h
      · exact hgt
    have : -1 * t = -t := by ring
    rw [this]
    linarith

private lemma sgn_mul_pos_of_prod_pos {U W : ℝ} (hU : U ≠ 0) (hprod : 0 < U * W) :
    0 < sgn U * W := by
  unfold sgn
  split_ifs with h
  · simp only [one_mul]
    by_contra hW
    have hWle : W ≤ 0 := le_of_not_gt hW
    have : U * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h) hWle
    linarith
  · have hUneg : U < 0 := by
      rcases lt_or_gt_of_ne (Ne.symm hU) with hlt | hgt
      · exact absurd hlt h
      · exact hgt
    have hWneg : W < 0 := by
      by_contra hW
      have hWge : 0 ≤ W := le_of_not_gt hW
      have : U * W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hUneg) hWge
      linarith
    have : (-1 : ℝ) * W = -W := by ring
    rw [this]
    linarith

private lemma sgn_mul_neg_of_prod_neg {U W : ℝ} (hU : U ≠ 0) (hprod : U * W < 0) :
    sgn U * W < 0 := by
  unfold sgn
  split_ifs with h
  · simp only [one_mul]
    by_contra hW
    have hWge : 0 ≤ W := le_of_not_gt hW
    have : 0 ≤ U * W := mul_nonneg (le_of_lt h) hWge
    linarith
  · have hUneg : U < 0 := by
      rcases lt_or_gt_of_ne (Ne.symm hU) with hlt | hgt
      · exact absurd hlt h
      · exact hgt
    have hWpos : 0 < W := by
      by_contra hW
      have hWle : W ≤ 0 := le_of_not_gt hW
      have : 0 ≤ U * W := mul_nonneg_of_nonpos_of_nonpos (le_of_lt hUneg) hWle
      linarith
    have : (-1 : ℝ) * W = -W := by ring
    rw [this]
    linarith


private lemma tan_pi_div_twelve : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  have hx : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  have hcos_ne : Real.cos (Real.pi / 12) ≠ 0 := by
    apply ne_of_gt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin2 : Real.sin (2 * (Real.pi / 12)) = 1 / 2 := by rw [hx, Real.sin_pi_div_six]
  have hcos2 : Real.cos (2 * (Real.pi / 12)) = Real.sqrt 3 / 2 := by rw [hx, Real.cos_pi_div_six]
  have h1 : Real.sin (2 * (Real.pi / 12)) = 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) :=
    Real.sin_two_mul _
  have h2 : Real.cos (2 * (Real.pi / 12)) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 :=
    Real.cos_two_mul _
  have hden : 2 * Real.cos (Real.pi / 12) ^ 2 = 1 + Real.sqrt 3 / 2 := by
    rw [h2] at hcos2
    linarith
  rw [Real.tan_eq_sin_div_cos]
  have hratio : Real.sin (Real.pi / 12) / Real.cos (Real.pi / 12) =
      (1 / 2) / (1 + Real.sqrt 3 / 2) := by
    have hsin_eq : Real.sin (Real.pi / 12) = (1 / 2) / (2 * Real.cos (Real.pi / 12)) := by
      rw [hsin2] at h1
      field_simp [hcos_ne]
      linarith [h1]
    rw [hsin_eq]
    field_simp [hcos_ne]
    linarith [hden]
  rw [hratio]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  nlinarith [hsq, hpos]

private lemma cross_CB_AB (A B C : Plane) :
    cross (C - B) (A - B) = cross (B - A) (C - A) := by
  simp [cross]
  ring

private lemma cross_AC_BC (A B C : Plane) :
    cross (A - C) (B - C) = cross (B - A) (C - A) := by
  simp [cross]
  ring

private lemma cross_BA_RA (A B R : Plane) :
    cross (B - A) (R - A) = -cross (A - B) (R - B) := by
  simp [cross]
  ring

private lemma vec_identity (A B C : Plane) {s : ℝ} (hs2 : s ^ 2 = 1) :
    (C + ((3 - Real.sqrt 3) / 2) • (A - C) -
        (s * ((Real.sqrt 3 - 1) / 2)) • J (A - C)) -
      ((1 / 2 : ℝ) • (A + B) - (s * ((2 - Real.sqrt 3) / 2)) • J (B - A)) =
    s • J ((B + ((Real.sqrt 3 - 1) / 2) • (C - B) -
        (s * ((Real.sqrt 3 - 1) / 2)) • J (C - B)) -
      ((1 / 2 : ℝ) • (A + B) - (s * ((2 - Real.sqrt 3) / 2)) • J (B - A))) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases sq_eq_one_iff.mp hs2 with hs | hs
  · subst s
    ext i
    fin_cases i <;> simp [J] <;> nlinarith [hsq]
  · subst s
    ext i
    fin_cases i <;> simp [J] <;> nlinarith [hsq]

private noncomputable def orient (A B C : Plane) : ℝ :=
  sgn (cross (B - A) (C - A))

private lemma J_inner_left (u v : Plane) : ⟪J u, v⟫ = cross u v := by
  rw [inner_eq]
  simp [J, cross]
  ring

private lemma J_norm (u : Plane) : ‖J u‖ = ‖u‖ := by
  have h : ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq, inner_eq]
    simp [J]
    ring
  nlinarith [norm_nonneg (J u), norm_nonneg u]

private lemma side_R {A B C R : Plane} (hnc : noncollinear A B C)
    (h : oppositeSide A B C R) :
    0 < orient A B C * cross (A - B) (R - B) := by
  have hU : cross (B - A) (C - A) ≠ 0 := hnc
  have hprod : cross (B - A) (C - A) * cross (B - A) (R - A) < 0 := by
    simpa [oppositeSide] using h
  have hrel : cross (B - A) (R - A) = -cross (A - B) (R - B) := cross_BA_RA A B R
  rw [hrel] at hprod
  have hpos : 0 < cross (B - A) (C - A) * cross (A - B) (R - B) := by
    have htmp : -(cross (B - A) (C - A) * cross (A - B) (R - B)) < 0 := by
      simpa [mul_neg] using hprod
    linarith
  unfold orient
  exact sgn_mul_pos_of_prod_pos hU hpos

private lemma side_P {A B C P : Plane} (hnc : noncollinear A B C)
    (h : oppositeSide B C A P) :
    orient A B C * cross (C - B) (P - B) < 0 := by
  have hU : cross (B - A) (C - A) ≠ 0 := hnc
  have hprod : cross (C - B) (A - B) * cross (C - B) (P - B) < 0 := by
    simpa [oppositeSide] using h
  rw [cross_CB_AB A B C] at hprod
  unfold orient
  exact sgn_mul_neg_of_prod_neg hU hprod

private lemma side_Q {A B C Q : Plane} (hnc : noncollinear A B C)
    (h : oppositeSide C A B Q) :
    orient A B C * cross (A - C) (Q - C) < 0 := by
  have hU : cross (B - A) (C - A) ≠ 0 := hnc
  have hprod : cross (A - C) (B - C) * cross (A - C) (Q - C) < 0 := by
    simpa [oppositeSide] using h
  rw [cross_AC_BC A B C] at hprod
  unfold orient
  exact sgn_mul_neg_of_prod_neg hU hprod

public theorem imo_1975_p3 : statement := by
  intro A B C R P Q hcfg
  unfold validConfig at hcfg
  rcases hcfg with ⟨hnc, hRopp, hPopp, hQopp, hABR, hBAR, hCBP, hBCP, hACQ, hCAQ⟩
  have hAB : A ≠ B := by
    intro h
    apply hnc
    simp [h, cross]
  have hBC : B ≠ C := by
    intro h
    apply hnc
    rw [← h]
    simp [cross]
    ring
  have hAC : A ≠ C := by
    intro h
    apply hnc
    rw [h]
    simp [cross]
  let s : ℝ := orient A B C
  have hs2 : s ^ 2 = 1 := by
    dsimp [s, orient]
    exact sgn_sq _
  have hRside : 0 < s * cross (A - B) (R - B) := side_R hnc hRopp
  have hPside : s * cross (C - B) (P - B) < 0 := side_P hnc hPopp
  have hQside : s * cross (A - C) (Q - C) < 0 := side_Q hnc hQopp
  have hRform : R = (1 / 2 : ℝ) • (A + B) -
      (s * (Real.tan (Real.pi / 12) / 2)) • J (B - A) :=
    R_det hAB hs2 hRside hABR hBAR
  have hPform : P = B + ((Real.sqrt 3 - 1) / 2) • (C - B) -
      (s * ((Real.sqrt 3 - 1) / 2)) • J (C - B) :=
    P_det hBC hs2 hPside hCBP hBCP
  have hQform : Q = C + ((3 - Real.sqrt 3) / 2) • (A - C) -
      (s * ((Real.sqrt 3 - 1) / 2)) • J (A - C) :=
    Q_det hAC hs2 hQside hCAQ hACQ
  have htan : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := tan_pi_div_twelve
  have hid : Q - R = s • J (P - R) := by
    rw [hQform, hRform, hPform, htan]
    exact vec_identity A B C hs2
  have hinner : ⟪Q - R, P - R⟫ = 0 := by
    rw [hid, real_inner_smul_left, J_inner_left]
    have hcc : cross (P - R) (P - R) = 0 := by
      simp [cross]
      ring
    rw [hcc, mul_zero]
  have hang : angleAt R Q P = Real.pi / 2 := by
    unfold angleAt
    exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (Q - R) (P - R)).mp hinner
  have hdist : dist Q R = dist R P := by
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev R P]
    rw [hid, norm_smul, J_norm]
    have hsabs : ‖s‖ = 1 := by
      rcases sq_eq_one_iff.mp hs2 with hs | hs
      · have hs' : s = 1 := hs
        rw [hs']
        norm_num
      · have hs' : s = -1 := hs
        rw [hs']
        norm_num
    rw [hsabs, one_mul]
  exact ⟨hang, hdist⟩


end Imo1975P3
