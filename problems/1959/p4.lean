/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1959/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1959P4` -> `Imo1959P4`; `public theorem main`
-> `public theorem imo_1959_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

namespace Imo1959P4

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Non-collinearity of three points; this makes `ABC` a genuine triangle. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt C A B` is `∠ACB`, the angle at `C`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The midpoint of `A` and `B`. -/
@[expose] public noncomputable def midpoint (A B : Plane) : Plane :=
  (1 / 2 : ℝ) • (A + B)

/-- The longer leg `c cos 15° = c(√6 + √2)/4` of the required triangle. -/
@[expose] public noncomputable def legLarge (c : ℝ) : ℝ :=
  c * (Real.sqrt 6 + Real.sqrt 2) / 4

/-- The shorter leg `c sin 15° = c(√6 − √2)/4` of the required triangle. -/
@[expose] public noncomputable def legSmall (c : ℝ) : ℝ :=
  c * (Real.sqrt 6 - Real.sqrt 2) / 4

/-- `isRightWithMedianGM c A B C` says that `ABC` is a nondegenerate right
triangle with hypotenuse `AB = c` (right angle at `C`) and that the median
from `C` to the hypotenuse, namely the distance from `C` to the midpoint of
`AB`, equals the geometric mean `√(AC · BC)` of the two legs. -/
@[expose] public noncomputable def isRightWithMedianGM
    (c : ℝ) (A B C : Plane) : Prop :=
  0 < c ∧
    noncollinear A B C ∧
      angleAt C A B = Real.pi / 2 ∧
        dist A B = c ∧
          dist (midpoint A B) C = Real.sqrt (dist A C * dist B C)

/-- Complete statement of IMO 1959 Problem 4.

For every `c > 0`:

* there exists a right triangle `ABC` with hypotenuse `AB = c` whose median
  from `C` equals the geometric mean of the legs `AC` and `BC`;
* in every such triangle the two leg lengths are
  `c cos 15° = c(√6 + √2)/4` and `c sin 15° = c(√6 − √2)/4`, in either order.

The straightedge-and-compass construction (the `15°–75°–90°` triangle with
hypotenuse `c`) is given in `years/1959/solutions/p4.tex`; the Lean statement
records existence and the complete characterization of the leg lengths, i.e.
uniqueness up to congruence. The `angleAt` helper is vertex-first:
`angleAt C A B = ∠ACB = π/2` is the right angle at `C`. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ c : ℝ, 0 < c →
    (∃ A B C : Plane, isRightWithMedianGM c A B C) ∧
      (∀ A B C : Plane,
        isRightWithMedianGM c A B C →
          (dist A C = legLarge c ∧ dist B C = legSmall c) ∨
            (dist A C = legSmall c ∧ dist B C = legLarge c))

private lemma legLarge_pos {c : ℝ} (hc : 0 < c) : 0 < legLarge c := by
  unfold legLarge
  positivity

private lemma legSmall_pos {c : ℝ} (hc : 0 < c) : 0 < legSmall c := by
  unfold legSmall
  have h26 : Real.sqrt 2 < Real.sqrt 6 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

private lemma legLarge_sq_add_legSmall_sq (c : ℝ) :
    legLarge c ^ 2 + legSmall c ^ 2 = c ^ 2 := by
  unfold legLarge legSmall
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (c ^ 2 / 8) * h6 + (c ^ 2 / 8) * h2

private lemma legLarge_mul_legSmall (c : ℝ) :
    legLarge c * legSmall c = c ^ 2 / 4 := by
  unfold legLarge legSmall
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (c ^ 2 / 16) * h6 - (c ^ 2 / 16) * h2

private lemma exists_isRightWithMedianGM {c : ℝ} (hc : 0 < c) :
    ∃ A B C : Plane, isRightWithMedianGM c A B C := by
  let a : ℝ := legLarge c
  let b : ℝ := legSmall c
  let A : Plane := !₂[a, 0]
  let B : Plane := !₂[0, b]
  let C : Plane := 0
  refine ⟨A, B, C, hc, ?_, ?_, ?_, ?_⟩
  · unfold noncollinear cross
    have hmul : a * b = c ^ 2 / 4 := legLarge_mul_legSmall c
    have hval : (B - A) 0 * (C - A) 1 - (B - A) 1 * (C - A) 0 = a * b := by
      simp [A, B, C]
      ring
    rw [hval, hmul]
    positivity
  · unfold angleAt
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [A, B, C]
  · have hAB_sq : dist A B ^ 2 = c ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, A, B, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero, zero_sub, neg_sq]
      exact legLarge_sq_add_legSmall_sq c
    nlinarith [dist_nonneg (x := A) (y := B)]
  · have ha_pos : 0 < a := legLarge_pos hc
    have hb_pos : 0 < b := legSmall_pos hc
    have hAC_sq : dist A C ^ 2 = a ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [A, C]
    have hBC_sq : dist B C ^ 2 = b ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [B, C]
    have hAC : dist A C = a := by nlinarith [dist_nonneg (x := A) (y := C)]
    have hBC : dist B C = b := by nlinarith [dist_nonneg (x := B) (y := C)]
    have hmed_sq : dist (midpoint A B) C ^ 2 = (c / 2) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [midpoint, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, A, B, C, sub_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, zero_add]
      linear_combination (1 / 4 : ℝ) * legLarge_sq_add_legSmall_sq c
    have hmed : dist (midpoint A B) C = c / 2 := by
      nlinarith [dist_nonneg (x := midpoint A B) (y := C)]
    rw [hmed, hAC, hBC, legLarge_mul_legSmall]
    have hsq : c ^ 2 / 4 = (c / 2) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]

private lemma legs_of_isRightWithMedianGM {c : ℝ} {A B C : Plane}
    (h : isRightWithMedianGM c A B C) :
    (dist A C = legLarge c ∧ dist B C = legSmall c) ∨
      (dist A C = legSmall c ∧ dist B C = legLarge c) := by
  rcases h with ⟨hc, _, hang, hAB, hmed⟩
  have hinner : inner ℝ (A - C) (B - C) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (A - C) (B - C)).mpr hang
  set a : ℝ := dist A C
  set b : ℝ := dist B C
  have ha : 0 ≤ a := dist_nonneg
  have hb : 0 ≤ b := dist_nonneg
  have hpyth : a ^ 2 + b ^ 2 = c ^ 2 := by
    have hsub : (A - C) - (B - C) = A - B := by abel
    calc
      a ^ 2 + b ^ 2 = ‖A - C‖ ^ 2 + ‖B - C‖ ^ 2 := by simp [a, b, dist_eq_norm]
      _ = ‖A - C‖ ^ 2 - 2 * inner ℝ (A - C) (B - C) + ‖B - C‖ ^ 2 := by rw [hinner]; ring
      _ = ‖(A - C) - (B - C)‖ ^ 2 := (norm_sub_sq_real (A - C) (B - C)).symm
      _ = ‖A - B‖ ^ 2 := by rw [hsub]
      _ = dist A B ^ 2 := by rw [dist_eq_norm]
      _ = c ^ 2 := by rw [hAB]
  have hmed_sq : dist (midpoint A B) C ^ 2 = c ^ 2 / 4 := by
    have hmid : midpoint A B - C = (1 / 2 : ℝ) • ((A - C) + (B - C)) := by
      ext i
      simp [midpoint]
      ring
    calc
      dist (midpoint A B) C ^ 2 = ‖midpoint A B - C‖ ^ 2 := by rw [dist_eq_norm]
      _ = ‖(1 / 2 : ℝ) • ((A - C) + (B - C))‖ ^ 2 := by rw [hmid]
      _ = (1 / 4 : ℝ) * ‖(A - C) + (B - C)‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
      _ = (1 / 4 : ℝ) * (‖A - C‖ ^ 2 + 2 * inner ℝ (A - C) (B - C) + ‖B - C‖ ^ 2) := by
        rw [norm_add_sq_real]
      _ = (1 / 4 : ℝ) * (a ^ 2 + b ^ 2) := by
        rw [hinner]; simp [a, b, dist_eq_norm]
      _ = c ^ 2 / 4 := by rw [hpyth]; ring
  have hab : a * b = c ^ 2 / 4 := by
    calc
      a * b = Real.sqrt (a * b) ^ 2 := (Real.sq_sqrt (mul_nonneg ha hb)).symm
      _ = dist (midpoint A B) C ^ 2 := by rw [← hmed]
      _ = c ^ 2 / 4 := hmed_sq
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_sq : (a + b) ^ 2 = (c * Real.sqrt 6 / 2) ^ 2 := by
    linear_combination hpyth + 2 * hab - (c ^ 2 / 4) * h6
  have hdiff_sq : (a - b) ^ 2 = (c * Real.sqrt 2 / 2) ^ 2 := by
    linear_combination hpyth - 2 * hab - (c ^ 2 / 4) * h2
  have hsum : a + b = c * Real.sqrt 6 / 2 := by
    have hs6 : 0 ≤ c * Real.sqrt 6 / 2 := by positivity
    nlinarith
  have hdiff : a - b = c * Real.sqrt 2 / 2 ∨ a - b = -(c * Real.sqrt 2 / 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq
  rcases hdiff with hpos | hneg
  · left
    unfold legLarge legSmall
    constructor <;> linarith
  · right
    unfold legLarge legSmall
    constructor <;> linarith

public theorem imo_1959_p4 : statement := by
  intro c hc
  exact ⟨exists_isRightWithMedianGM hc, fun _ _ _ h => legs_of_isRightWithMedianGM h⟩

end Imo1959P4
