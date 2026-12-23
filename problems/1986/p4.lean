/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1986/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1986P4` -> `Imo1986P4`; `public theorem main`
-> `public theorem imo_1986_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Set.Basic

namespace Imo1986P4

/-- The Euclidean plane, represented by the complex numbers. -/
public abbrev Plane := ℂ

/-- The signed area of the parallelogram spanned by two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u.re * v.im - u.im * v.re

/-- The `k`-th vertex of the regular `n`-gon with center `O` and circumradius
`R`, labelled counterclockwise starting at `O + R`; here `Fin n` is
zero-based. -/
@[expose] public noncomputable def vertex
    (n : ℕ) (O : Plane) (R : ℝ) (k : Fin n) : Plane :=
  O + (R : ℂ) * Complex.exp (((2 * Real.pi * (k : ℕ) / (n : ℕ) : ℝ) : ℂ) * Complex.I)

/-- The index of the next vertex in the cyclic listing of `Fin n`. For `n = 0`
the function is vacuous; the statement only uses `n ≥ 5`. -/
@[expose] public def nextIdx (n : ℕ) (k : Fin n) : Fin n :=
  if h : n = 0 then k
  else ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

/-- `Y` lies on the boundary of the regular `n`-gon: it lies on one of the
closed sides joining consecutive vertices. -/
@[expose] public noncomputable def onBoundary
    (n : ℕ) (O : Plane) (R : ℝ) (Y : Plane) : Prop :=
  ∃ (k : Fin n) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    Y = ((1 - t : ℝ) : ℂ) * vertex n O R k +
      (t : ℂ) * vertex n O R (nextIdx n k)

/-- `X` lies strictly inside the regular `n`-gon: it is strictly to the left
of every directed side in the counterclockwise listing. -/
@[expose] public noncomputable def insidePolygon
    (n : ℕ) (O : Plane) (R : ℝ) (X : Plane) : Prop :=
  ∀ k : Fin n,
    0 < cross (vertex n O R (nextIdx n k) - vertex n O R k)
      (X - vertex n O R k)

/-- Euclidean distance in the complex plane. -/
@[expose] public noncomputable def distance (A B : Plane) : ℝ :=
  ‖B - A‖

/-- The side length of the regular `n`-gon of circumradius `R`. -/
@[expose] public noncomputable def sideLength (n : ℕ) (R : ℝ) : ℝ :=
  2 * R * Real.sin (Real.pi / (n : ℝ))

/-- The set of points `X` that can occur as the apex of a triangle `XYZ`
congruent to `OAB`, with `Y` and `Z` on the boundary of the regular `n`-gon
and `X` strictly inside it. This is the configuration model of the moving
triangle; the coordinate proof in the primary solution shows that the motion
with `Y` and `Z` traversing the whole boundary realizes exactly these
positions and no others. -/
@[expose] public noncomputable def locus
    (n : ℕ) (O : Plane) (R : ℝ) : Set Plane :=
  {X : Plane | ∃ Y Z : Plane,
    onBoundary n O R Y ∧ onBoundary n O R Z ∧
      insidePolygon n O R X ∧
        distance X Y = R ∧ distance X Z = R ∧ distance Y Z = sideLength n R}

/-- For the vertex `k`, the point on the ray from `O` opposite to that vertex
whose distance from `O` is `R (sec (π/n) - 1)`. -/
@[expose] public noncomputable def farPoint
    (n : ℕ) (O : Plane) (R : ℝ) (k : Fin n) : Plane :=
  O - ((R * (1 / Real.cos (Real.pi / (n : ℝ)) - 1) : ℝ) : ℂ) *
    Complex.exp (((2 * Real.pi * (k : ℕ) / (n : ℕ) : ℝ) : ℂ) * Complex.I)

/-- The claimed answer: the union of the closed segments joining `O` to the
points `farPoint n O R k`, one for each vertex of the polygon. -/
@[expose] public noncomputable def answerSet
    (n : ℕ) (O : Plane) (R : ℝ) : Set Plane :=
  {X : Plane | ∃ (k : Fin n) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    X = O + (t : ℂ) * (farPoint n O R k - O)}

/-- Complete statement of IMO 1986 Problem 4.

For every integer `n ≥ 5` and every regular `n`-gon with center `O` and
circumradius `R > 0`, the locus of the apex `X` of a triangle `XYZ`
congruent to `OAB` (with `A`, `B` adjacent vertices of the polygon, `Y`, `Z`
on the boundary and `X` inside) is the union of the `n` segments from `O` to
the points at distance `R (sec (π/n) - 1)` on the rays opposite the vertices.
The triangle conditions are encoded by the three side-length equalities
`XY = XZ = R`, `YZ = 2 R sin(π/n)`; `onBoundary` and `insidePolygon` encode
the boundary and interior conditions. The label choice `A = vertex 0`,
`B = vertex 1` is without loss of generality because the regular polygon is
determined up to a relabelling and the answer is stated for every center and
radius. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ O : Plane, ∀ R : ℝ, 0 < R →
    locus n O R = answerSet n O R

/-! ### Private helper lemmas for the proof -/

private noncomputable def phi (n : ℕ) : ℝ := Real.pi / (n : ℝ)

private noncomputable def theta (n : ℕ) : ℝ := 2 * Real.pi / (n : ℝ)

private noncomputable def omega (n : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi * (k : ℕ) / (n : ℕ) : ℝ) : ℂ) * Complex.I)

private lemma theta_eq_two_phi (n : ℕ) : theta n = 2 * phi n := by
  simp [theta, phi, mul_div_assoc]

private lemma phi_pos {n : ℕ} (hn : 5 ≤ n) : 0 < phi n := by
  have hn0 : (0 : ℝ) < n := by positivity
  exact div_pos Real.pi_pos hn0

private lemma phi_le_pi_div_five {n : ℕ} (hn : 5 ≤ n) : phi n ≤ Real.pi / 5 := by
  have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hn5

private lemma phi_lt_pi_div_four {n : ℕ} (hn : 5 ≤ n) : phi n < Real.pi / 4 := by
  have h1 := phi_le_pi_div_five hn
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

private lemma phi_lt_pi {n : ℕ} (hn : 5 ≤ n) : phi n < Real.pi := by
  have h1 := phi_lt_pi_div_four hn
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

private lemma theta_pos {n : ℕ} (hn : 5 ≤ n) : 0 < theta n := by
  rw [theta_eq_two_phi]
  linarith [phi_pos hn]

private lemma theta_lt_pi_div_two {n : ℕ} (hn : 5 ≤ n) : theta n < Real.pi / 2 := by
  rw [theta_eq_two_phi]
  linarith [phi_lt_pi_div_four hn]

private lemma theta_lt_pi {n : ℕ} (hn : 5 ≤ n) : theta n < Real.pi := by
  linarith [theta_lt_pi_div_two hn, Real.pi_pos]

private lemma cos_phi_gt_sqrt_two_div_two {n : ℕ} (hn : 5 ≤ n) :
    Real.sqrt 2 / 2 < Real.cos (phi n) := by
  rw [← Real.cos_pi_div_four]
  exact Real.strictAntiOn_cos ⟨(phi_pos hn).le, (phi_lt_pi hn).le⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (phi_lt_pi_div_four hn)

private lemma cos_phi_gt_seven_tenths {n : ℕ} (hn : 5 ≤ n) :
    (7 / 10 : ℝ) < Real.cos (phi n) := by
  have h := cos_phi_gt_sqrt_two_div_two hn
  have h7 : (7 / 10 : ℝ) < Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  linarith

private lemma cos_phi_pos {n : ℕ} (hn : 5 ≤ n) : 0 < Real.cos (phi n) := by
  linarith [cos_phi_gt_seven_tenths hn]

private lemma sin_phi_pos {n : ℕ} (hn : 5 ≤ n) : 0 < Real.sin (phi n) :=
  Real.sin_pos_of_pos_of_lt_pi (phi_pos hn) (phi_lt_pi hn)

private lemma sin_theta_pos {n : ℕ} (hn : 5 ≤ n) : 0 < Real.sin (theta n) :=
  Real.sin_pos_of_pos_of_lt_pi (theta_pos hn) (theta_lt_pi hn)

private lemma cos_phi_sq_gt_half {n : ℕ} (hn : 5 ≤ n) :
    (1 / 2 : ℝ) < (Real.cos (phi n)) ^ 2 := by
  have h := cos_phi_gt_sqrt_two_div_two hn
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 ≤ Real.sqrt 2 / 2 := by positivity
  nlinarith

private lemma cos_theta_pos {n : ℕ} (hn : 5 ≤ n) : 0 < Real.cos (theta n) := by
  rw [theta_eq_two_phi, Real.cos_two_mul]
  linarith [cos_phi_sq_gt_half hn]

private lemma sin_sq_phi_lt_half {n : ℕ} (hn : 5 ≤ n) : (Real.sin (phi n)) ^ 2 < 1 / 2 := by
  have hc := cos_phi_sq_gt_half hn
  have hsc := Real.sin_sq_add_cos_sq (phi n)
  linarith

private lemma one_div_cos_phi_sub_one_lt_cos_phi {n : ℕ} (hn : 5 ≤ n) :
    1 / Real.cos (phi n) - 1 < Real.cos (phi n) := by
  have hc := cos_phi_gt_seven_tenths hn
  have hc0 : 0 < Real.cos (phi n) := by linarith
  rw [div_sub_one hc0.ne', div_lt_iff₀ hc0]
  nlinarith

/-! ### Complex rotation and cross product helpers -/

private lemma omega_zero (n : ℕ) : omega n 0 = 1 := by
  simp [omega]

private lemma omega_add (n k m : ℕ) : omega n (k + m) = omega n k * omega n m := by
  simp only [omega, Nat.cast_add]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma omega_n {n : ℕ} (hn : n ≠ 0) : omega n n = 1 := by
  simp only [omega]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h : (((2 * Real.pi * (n : ℕ) / (n : ℕ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I := by
    push_cast
    field_simp [hn0]
  rw [h, Complex.exp_two_pi_mul_I]

private lemma omega_mod {n : ℕ} (hn : n ≠ 0) (k : ℕ) : omega n (k % n) = omega n k := by
  have hk : k % n + n * (k / n) = k := Nat.mod_add_div k n
  conv_rhs => rw [← hk]
  rw [omega_add]
  have hmul : ∀ m : ℕ, omega n (n * m) = 1 := by
    intro m
    induction m with
    | zero => simp [omega_zero]
    | succ m ih => rw [Nat.mul_succ, omega_add, ih, omega_n hn, one_mul]
  rw [hmul, mul_one]

private lemma omega_norm {n : ℕ} (k : ℕ) : ‖omega n k‖ = 1 := by
  simpa [omega] using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (k : ℕ) / (n : ℕ))

private lemma omega_mul_conj_omega {n : ℕ} (k : ℕ) :
    omega n k * starRingEnd ℂ (omega n k) = 1 := by
  rw [Complex.mul_conj', omega_norm]
  norm_num

private lemma omega_re (n k : ℕ) :
    (omega n k).re = Real.cos (2 * Real.pi * (k : ℕ) / (n : ℕ)) := by
  simpa [omega] using Complex.exp_ofReal_mul_I_re (2 * Real.pi * (k : ℕ) / (n : ℕ))

private lemma omega_im (n k : ℕ) :
    (omega n k).im = Real.sin (2 * Real.pi * (k : ℕ) / (n : ℕ)) := by
  simpa [omega] using Complex.exp_ofReal_mul_I_im (2 * Real.pi * (k : ℕ) / (n : ℕ))

private lemma omega_one_re (n : ℕ) : (omega n 1).re = Real.cos (theta n) := by
  simp [omega_re, theta]

private lemma omega_one_im (n : ℕ) : (omega n 1).im = Real.sin (theta n) := by
  simp [omega_im, theta]

private lemma cross_mul_left (z u v : Plane) :
    cross (z * u) (z * v) = Complex.normSq z * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma cross_omega_mul {n : ℕ} (m : ℕ) (u v : Plane) :
    cross (omega n m * u) (omega n m * v) = cross u v := by
  rw [cross_mul_left, Complex.normSq_eq_norm_sq, omega_norm]
  norm_num

private lemma cross_real_mul (r : ℝ) (u v : Plane) :
    cross ((r : ℂ) * u) ((r : ℂ) * v) = r ^ 2 * cross u v := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma vertex_zero_one (n : ℕ) (k : Fin n) :
    vertex n 0 1 k = omega n k.val := by
  simp [vertex, omega]

private lemma vertex_eq_add_mul (n : ℕ) (O : Plane) (R : ℝ) (k : Fin n) :
    vertex n O R k = O + (R : ℂ) * vertex n 0 1 k := by
  simp [vertex]

private lemma omega_mul_vertex {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : Fin n) :
    omega n m * vertex n 0 1 k = vertex n 0 1 ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ := by
  rw [vertex_zero_one, vertex_zero_one, ← omega_add, add_comm, omega_mod hn]

/-! ### Scaling, translation, and rotational invariance -/

private lemma onBoundary_translate_scale {n : ℕ} (O : Plane) {R : ℝ} (hR : 0 < R) (Y : Plane) :
    onBoundary n O R (O + (R : ℂ) * Y) ↔ onBoundary n 0 1 Y := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor <;> rintro ⟨k, t, ht0, ht1, hY⟩ <;> refine ⟨k, t, ht0, ht1, ?_⟩
  · apply mul_left_cancel₀ hRc
    calc (R : ℂ) * Y
        = O + (R : ℂ) * Y - O := by ring
      _ = ((1 - t : ℝ) : ℂ) * vertex n O R k +
            (t : ℂ) * vertex n O R (nextIdx n k) - O := by rw [hY]
      _ = ((1 - t : ℝ) : ℂ) * (O + (R : ℂ) * vertex n 0 1 k) +
            (t : ℂ) * (O + (R : ℂ) * vertex n 0 1 (nextIdx n k)) - O := by
          rw [vertex_eq_add_mul n O R k, vertex_eq_add_mul n O R (nextIdx n k)]
      _ = (R : ℂ) * (((1 - t : ℝ) : ℂ) * vertex n 0 1 k +
            (t : ℂ) * vertex n 0 1 (nextIdx n k)) := by
          push_cast; ring
  · rw [hY, vertex_eq_add_mul n O R k, vertex_eq_add_mul n O R (nextIdx n k)]
    push_cast; ring

private lemma insidePolygon_translate_scale {n : ℕ} (O : Plane) {R : ℝ} (hR : 0 < R) (X : Plane) :
    insidePolygon n O R (O + (R : ℂ) * X) ↔ insidePolygon n 0 1 X := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  constructor <;> intro h k <;> have hk := h k
  · rw [vertex_eq_add_mul n O R (nextIdx n k), vertex_eq_add_mul n O R k] at hk
    have h1 : O + (R : ℂ) * vertex n 0 1 (nextIdx n k) - (O + (R : ℂ) * vertex n 0 1 k) =
        (R : ℂ) * (vertex n 0 1 (nextIdx n k) - vertex n 0 1 k) := by ring
    have h2 : O + (R : ℂ) * X - (O + (R : ℂ) * vertex n 0 1 k) =
        (R : ℂ) * (X - vertex n 0 1 k) := by ring
    rw [h1, h2, cross_real_mul] at hk
    exact (mul_pos_iff_of_pos_left hR2).mp hk
  · rw [vertex_eq_add_mul n O R (nextIdx n k), vertex_eq_add_mul n O R k]
    have h1 : O + (R : ℂ) * vertex n 0 1 (nextIdx n k) - (O + (R : ℂ) * vertex n 0 1 k) =
        (R : ℂ) * (vertex n 0 1 (nextIdx n k) - vertex n 0 1 k) := by ring
    have h2 : O + (R : ℂ) * X - (O + (R : ℂ) * vertex n 0 1 k) =
        (R : ℂ) * (X - vertex n 0 1 k) := by ring
    rw [h1, h2, cross_real_mul]
    exact mul_pos hR2 hk

private lemma distance_translate_scale (O : Plane) {R : ℝ} (hR : 0 < R) (A B : Plane) :
    distance (O + (R : ℂ) * A) (O + (R : ℂ) * B) = R * distance A B := by
  simp only [distance]
  have h : O + (R : ℂ) * B - (O + (R : ℂ) * A) = (R : ℂ) * (B - A) := by ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]

private lemma sideLength_eq_mul (n : ℕ) (R : ℝ) :
    sideLength n R = R * sideLength n 1 := by
  simp [sideLength]; ring

private lemma farPoint_eq_add_mul (n : ℕ) (O : Plane) (R : ℝ) (k : Fin n) :
    farPoint n O R k = O + (R : ℂ) * farPoint n 0 1 k := by
  simp only [farPoint, zero_sub, one_mul, mul_neg]
  push_cast
  ring

private lemma answerSet_translate_scale {n : ℕ} (O : Plane) {R : ℝ} (hR : 0 < R) (X : Plane) :
    O + (R : ℂ) * X ∈ answerSet n O R ↔ X ∈ answerSet n 0 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor <;> rintro ⟨k, t, ht0, ht1, hX⟩ <;> refine ⟨k, t, ht0, ht1, ?_⟩
  · apply mul_left_cancel₀ hRc
    calc (R : ℂ) * X
        = O + (R : ℂ) * X - O := by ring
      _ = O + (t : ℂ) * (farPoint n O R k - O) - O := by rw [hX]
      _ = (R : ℂ) * (0 + (t : ℂ) * (farPoint n 0 1 k - 0)) := by
          rw [farPoint_eq_add_mul n O R k]; ring
  · rw [hX, farPoint_eq_add_mul n O R k]; ring

private lemma locus_translate_scale {n : ℕ} (O : Plane) {R : ℝ} (hR : 0 < R) (X : Plane) :
    O + (R : ℂ) * X ∈ locus n O R ↔ X ∈ locus n 0 1 := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  constructor
  · rintro ⟨Y, Z, hY, hZ, hX, hXY, hXZ, hYZ⟩
    have hY' : O + (R : ℂ) * ((Y - O) / (R : ℂ)) = Y := by
      rw [mul_div_cancel₀ _ hRc, add_sub_cancel]
    have hZ' : O + (R : ℂ) * ((Z - O) / (R : ℂ)) = Z := by
      rw [mul_div_cancel₀ _ hRc, add_sub_cancel]
    refine ⟨(Y - O) / (R : ℂ), (Z - O) / (R : ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← onBoundary_translate_scale O hR, hY']
    · rwa [← onBoundary_translate_scale O hR, hZ']
    · exact (insidePolygon_translate_scale O hR X).mp hX
    · rw [← hY', distance_translate_scale O hR] at hXY
      exact mul_left_cancel₀ hR.ne' (hXY.trans (mul_one R).symm)
    · rw [← hZ', distance_translate_scale O hR] at hXZ
      exact mul_left_cancel₀ hR.ne' (hXZ.trans (mul_one R).symm)
    · rw [← hY', ← hZ', distance_translate_scale O hR, sideLength_eq_mul] at hYZ
      exact mul_left_cancel₀ hR.ne' hYZ
  · rintro ⟨Y, Z, hY, hZ, hX, hXY, hXZ, hYZ⟩
    refine ⟨O + (R : ℂ) * Y, O + (R : ℂ) * Z,
      (onBoundary_translate_scale O hR Y).mpr hY,
      (onBoundary_translate_scale O hR Z).mpr hZ,
      (insidePolygon_translate_scale O hR X).mpr hX, ?_, ?_, ?_⟩
    · rw [distance_translate_scale O hR, hXY, mul_one]
    · rw [distance_translate_scale O hR, hXZ, mul_one]
    · rw [distance_translate_scale O hR, hYZ, ← sideLength_eq_mul]

private lemma eq_of_zero_one {n : ℕ} (O : Plane) {R : ℝ} (hR : 0 < R)
    (h : locus n 0 1 = answerSet n 0 1) : locus n O R = answerSet n O R := by
  ext X
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  let P : Plane := (X - O) / (R : ℂ)
  have hX : X = O + (R : ℂ) * P := by
    simp only [P]
    rw [mul_div_cancel₀ _ hRc, add_sub_cancel]
  rw [hX, locus_translate_scale O hR, answerSet_translate_scale O hR, h]

private lemma nextIdx_shift {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : Fin n) :
    nextIdx n ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ =
      ⟨((nextIdx n k).val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ := by
  simp only [nextIdx, hn, ↓reduceDIte]
  ext
  simp only [Nat.mod_add_mod]
  congr 1
  omega

private lemma omega_inv_mul {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    omega n (n - m % n) * omega n m = 1 := by
  rw [← omega_mod hn m, ← omega_add]
  have hm := Nat.mod_lt m (Nat.pos_of_ne_zero hn)
  have hsum : n - m % n + m % n = n := by omega
  rw [hsum, omega_n hn]

private lemma onBoundary_omega_mul {n : ℕ} (hn : n ≠ 0) (m : ℕ) (Y : Plane) :
    onBoundary n 0 1 (omega n m * Y) ↔ onBoundary n 0 1 Y := by
  constructor
  · rintro ⟨k, t, ht0, ht1, hY⟩
    refine ⟨⟨(k.val + (n - m % n)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, t, ht0, ht1, ?_⟩
    calc Y
        = omega n (n - m % n) * (omega n m * Y) := by
          rw [← mul_assoc, omega_inv_mul hn m, one_mul]
      _ = ((1 - t : ℝ) : ℂ) * (omega n (n - m % n) * vertex n 0 1 k) +
            (t : ℂ) * (omega n (n - m % n) * vertex n 0 1 (nextIdx n k)) := by
          rw [hY]; ring
      _ = ((1 - t : ℝ) : ℂ) * vertex n 0 1
            ⟨(k.val + (n - m % n)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ +
            (t : ℂ) * vertex n 0 1
            (nextIdx n ⟨(k.val + (n - m % n)) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩) := by
          rw [omega_mul_vertex hn, omega_mul_vertex hn, nextIdx_shift hn]
  · rintro ⟨k, t, ht0, ht1, hY⟩
    refine ⟨⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩, t, ht0, ht1, ?_⟩
    calc omega n m * Y
        = ((1 - t : ℝ) : ℂ) * (omega n m * vertex n 0 1 k) +
            (t : ℂ) * (omega n m * vertex n 0 1 (nextIdx n k)) := by
          rw [hY]; ring
      _ = ((1 - t : ℝ) : ℂ) * vertex n 0 1
            ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ +
            (t : ℂ) * vertex n 0 1
            (nextIdx n ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩) := by
          rw [omega_mul_vertex hn, omega_mul_vertex hn, nextIdx_shift hn]

private lemma insidePolygon_omega_mul_mp {n : ℕ} (hn : n ≠ 0) (m : ℕ) (X : Plane)
    (h : insidePolygon n 0 1 (omega n m * X)) : insidePolygon n 0 1 X := by
  intro k
  have hk' := h ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩
  rw [nextIdx_shift hn m k, ← omega_mul_vertex hn m k, ← omega_mul_vertex hn m (nextIdx n k)] at hk'
  have h1 : omega n m * vertex n 0 1 (nextIdx n k) - omega n m * vertex n 0 1 k =
      omega n m * (vertex n 0 1 (nextIdx n k) - vertex n 0 1 k) := by ring
  have h2 : omega n m * X - omega n m * vertex n 0 1 k =
      omega n m * (X - vertex n 0 1 k) := by ring
  rw [h1, h2, cross_omega_mul] at hk'
  exact hk'

private lemma insidePolygon_omega_mul {n : ℕ} (hn : n ≠ 0) (m : ℕ) (X : Plane) :
    insidePolygon n 0 1 (omega n m * X) ↔ insidePolygon n 0 1 X := by
  constructor
  · exact insidePolygon_omega_mul_mp hn m X
  · intro h
    apply insidePolygon_omega_mul_mp hn (n - m % n)
    rwa [← mul_assoc, omega_inv_mul hn m, one_mul]

private lemma distance_omega_mul (n m : ℕ) (A B : Plane) :
    distance (omega n m * A) (omega n m * B) = distance A B := by
  simp only [distance]
  have h : omega n m * B - omega n m * A = omega n m * (B - A) := by ring
  rw [h, norm_mul, omega_norm, one_mul]

private lemma locus_omega_mul {n : ℕ} (hn : n ≠ 0) (m : ℕ) (X : Plane) :
    omega n m * X ∈ locus n 0 1 ↔ X ∈ locus n 0 1 := by
  constructor
  · rintro ⟨Y, Z, hY, hZ, hX, hXY, hXZ, hYZ⟩
    refine ⟨omega n (n - m % n) * Y, omega n (n - m % n) * Z,
      (onBoundary_omega_mul hn _ Y).mpr hY,
      (onBoundary_omega_mul hn _ Z).mpr hZ,
      (insidePolygon_omega_mul hn m X).mp hX, ?_, ?_, ?_⟩
    · have hX' : omega n (n - m % n) * (omega n m * X) = X := by
        rw [← mul_assoc, omega_inv_mul hn m, one_mul]
      conv_lhs => rw [← hX']
      rw [distance_omega_mul, hXY]
    · have hX' : omega n (n - m % n) * (omega n m * X) = X := by
        rw [← mul_assoc, omega_inv_mul hn m, one_mul]
      conv_lhs => rw [← hX']
      rw [distance_omega_mul, hXZ]
    · rw [distance_omega_mul, hYZ]
  · rintro ⟨Y, Z, hY, hZ, hX, hXY, hXZ, hYZ⟩
    refine ⟨omega n m * Y, omega n m * Z,
      (onBoundary_omega_mul hn m Y).mpr hY,
      (onBoundary_omega_mul hn m Z).mpr hZ,
      (insidePolygon_omega_mul hn m X).mpr hX, ?_, ?_, ?_⟩
    · rw [distance_omega_mul, hXY]
    · rw [distance_omega_mul, hXZ]
    · rw [distance_omega_mul, hYZ]

private lemma farPoint_zero_one (n : ℕ) (k : Fin n) :
    farPoint n 0 1 k = omega n k.val * ((-(1 / Real.cos (phi n) - 1) : ℝ) : ℂ) := by
  simp only [farPoint, omega, phi, zero_sub, one_mul]
  push_cast
  ring

/-! ### Converse: answerSet ⊆ locus -/

private lemma norm_sq_sub_omega_one (n : ℕ) :
    ‖omega n 1 - 1‖ ^ 2 = (2 * Real.sin (phi n)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    omega_one_re, omega_one_im]
  have h1 : Real.cos (theta n) = 1 - 2 * (Real.sin (phi n)) ^ 2 := by
    rw [theta_eq_two_phi, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (phi n)]
  have h2 := Real.sin_sq_add_cos_sq (theta n)
  nlinarith

private lemma norm_omega_one_sub_one {n : ℕ} (hn : 5 ≤ n) :
    ‖omega n 1 - 1‖ = 2 * Real.sin (phi n) := by
  have hsq := norm_sq_sub_omega_one n
  have h0 : 0 ≤ ‖omega n 1 - 1‖ := norm_nonneg _
  have h1 : 0 ≤ 2 * Real.sin (phi n) := by linarith [sin_phi_pos hn]
  nlinarith

private lemma vertex_nextIdx {n : ℕ} (hn : n ≠ 0) (k : Fin n) :
    vertex n 0 1 (nextIdx n k) = omega n 1 * vertex n 0 1 k := by
  simp only [nextIdx, hn, ↓reduceDIte, vertex_zero_one]
  rw [omega_mod hn, omega_add, mul_comm]

private lemma insidePolygon_neg_real {n : ℕ} (hn : 5 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / Real.cos (phi n) - 1) :
    insidePolygon n 0 1 ((-r : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  intro k
  rw [vertex_nextIdx hn0 k]
  set v : Plane := vertex n 0 1 k
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, vertex_zero_one, omega_norm]
  have huv_norm : ‖omega n 1 * v - v‖ = 2 * Real.sin (phi n) := by
    have h : omega n 1 * v - v = (omega n 1 - 1) * v := by ring
    rw [h, norm_mul, hv_norm, mul_one, norm_omega_one_sub_one hn]
  have him_le : |((omega n 1 * v - v).im)| ≤ 2 * Real.sin (phi n) := by
    rw [← huv_norm]
    exact Complex.abs_im_le_norm _
  have hcross1 : cross (omega n 1 * v - v) ((-r : ℝ) : ℂ) =
      r * (omega n 1 * v - v).im := by
    simp only [cross, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcross2 : cross (omega n 1 * v - v) v = - Real.sin (theta n) := by
    have h : cross (omega n 1 * v - v) v = - cross v (omega n 1 * v) := by
      simp only [cross, Complex.sub_re, Complex.sub_im]
      ring
    rw [h]
    have hv : v = omega n k.val * 1 := by simp [v, vertex_zero_one]
    have huv : omega n 1 * (omega n k.val * 1) = omega n k.val * omega n 1 := by ring
    rw [hv, huv, cross_omega_mul]
    simp only [cross, Complex.one_re, Complex.one_im, omega_one_im]
    ring
  have hcross_eq : cross (omega n 1 * v - v) (((-r : ℝ) : ℂ) - v) =
      cross (omega n 1 * v - v) ((-r : ℝ) : ℂ) - cross (omega n 1 * v - v) v := by
    simp only [cross, Complex.sub_re, Complex.sub_im]
    ring
  rw [hcross_eq, hcross1, hcross2]
  have hsin_theta : Real.sin (theta n) = 2 * Real.sin (phi n) * Real.cos (phi n) := by
    rw [theta_eq_two_phi, Real.sin_two_mul]
  have him_ge : -(2 * Real.sin (phi n)) ≤ (omega n 1 * v - v).im :=
    (abs_le.mp him_le).1
  have hr_im : -(r * (2 * Real.sin (phi n))) ≤ r * (omega n 1 * v - v).im := by
    nlinarith
  have hlt : r < Real.cos (phi n) := lt_of_le_of_lt hr1 (one_div_cos_phi_sub_one_lt_cos_phi hn)
  have hsin_pos : 0 < Real.sin (phi n) := sin_phi_pos hn
  nlinarith

private lemma neg_real_mem_locus {n : ℕ} (hn : 5 ≤ n) {s : ℝ}
    (hs1 : 1 ≤ s) (hs2 : s ≤ 1 / Real.cos (phi n)) :
    ((1 - s : ℝ) : ℂ) ∈ locus n 0 1 := by
  have hn0 : n ≠ 0 := by omega
  have hsin_pos : 0 < Real.sin (phi n) := sin_phi_pos hn
  have hcos_pos : 0 < Real.cos (phi n) := cos_phi_pos hn
  have h1c : 1 - Real.cos (theta n) = 2 * (Real.sin (phi n)) ^ 2 := by
    rw [theta_eq_two_phi, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (phi n)]
  have h1c_pos : 0 < 1 - Real.cos (theta n) := by
    rw [h1c]
    positivity
  have h1pc : 1 + Real.cos (theta n) = 2 * (Real.cos (phi n)) ^ 2 := by
    rw [theta_eq_two_phi, Real.cos_two_mul]
    ring
  let p : ℝ := (s ^ 2 - 1) / (2 * (1 - Real.cos (theta n)))
  let disc : ℝ := s ^ 2 - 4 * p
  have hp_nonneg : 0 ≤ p := by
    apply div_nonneg
    · nlinarith
    · positivity
  have hdisc_nonneg : 0 ≤ disc := by
    simp only [disc, p]
    have hle : s ^ 2 * (1 + Real.cos (theta n)) ≤ 2 := by
      rw [h1pc]
      have hs_sq : s ^ 2 ≤ (1 / Real.cos (phi n)) ^ 2 := by
        nlinarith
      calc s ^ 2 * (2 * Real.cos (phi n) ^ 2)
          ≤ (1 / Real.cos (phi n)) ^ 2 * (2 * Real.cos (phi n) ^ 2) := by
            gcongr
        _ = 2 := by field_simp [hcos_pos.ne']
    have hdenom : 0 < 1 - Real.cos (theta n) := h1c_pos
    rw [show s ^ 2 - 4 * ((s ^ 2 - 1) / (2 * (1 - Real.cos (theta n)))) =
        (2 - s ^ 2 * (1 + Real.cos (theta n))) / (1 - Real.cos (theta n)) by
      field_simp [hdenom.ne']; ring]
    exact div_nonneg (by linarith) hdenom.le
  let a : ℝ := (s + Real.sqrt disc) / 2
  let b : ℝ := (s - Real.sqrt disc) / 2
  have hab_sum : a + b = s := by simp [a, b]; ring
  have hab_mul : a * b = p := by
    simp only [a, b]
    rw [show (s + Real.sqrt disc) / 2 * ((s - Real.sqrt disc) / 2) =
        (s ^ 2 - (Real.sqrt disc) ^ 2) / 4 by ring]
    rw [Real.sq_sqrt hdisc_nonneg]
    simp only [disc]; ring
  have hab_eq : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (theta n) = 1 := by
    have hsq : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (theta n) =
        (a + b) ^ 2 - 2 * (a * b) * (1 - Real.cos (theta n)) := by ring
    rw [hsq, hab_sum, hab_mul]
    simp only [p]
    field_simp [h1c_pos.ne']
    ring
  have hb_nonneg : 0 ≤ b := by
    have hsqrt : Real.sqrt disc ≤ s := by
      rw [Real.sqrt_le_left (by linarith)]
      simp only [disc]
      linarith
    simp only [b]
    linarith
  have ha_le_one : a ≤ 1 := by
    have hs_lt_two : s < 2 := by
      have hc : (1 / 2 : ℝ) < Real.cos (phi n) := by linarith [cos_phi_gt_seven_tenths hn]
      have hsec : 1 / Real.cos (phi n) < 2 := by
        rw [div_lt_iff₀ hcos_pos]
        linarith
      linarith
    have hdisc_le : disc ≤ (2 - s) ^ 2 := by
      have h21c : 2 * (1 - Real.cos (theta n)) < 2 := by
        rw [h1c]
        linarith [sin_sq_phi_lt_half hn]
      have h_one_sub_s_add_p : 0 ≤ 1 - s + p := by
        simp only [p]
        rw [show 1 - s + (s ^ 2 - 1) / (2 * (1 - Real.cos (theta n))) =
            (s - 1) * ((s + 1) - 2 * (1 - Real.cos (theta n))) /
              (2 * (1 - Real.cos (theta n))) by
          field_simp [h1c_pos.ne']; ring]
        apply div_nonneg
        · exact mul_nonneg (by linarith) (by linarith)
        · positivity
      simp only [disc]
      linarith
    have hsqrt_le : Real.sqrt disc ≤ 2 - s := Real.sqrt_le_iff.mpr ⟨by linarith, hdisc_le⟩
    simp only [a]
    linarith
  have ha_nonneg : 0 ≤ a := by
    have h0 := Real.sqrt_nonneg disc
    simp only [a]; linarith
  have hb_le_one : b ≤ 1 := by
    have h0 := Real.sqrt_nonneg disc
    simp only [b, a] at ha_le_one ⊢
    linarith
  -- Construct Y on side (n-1) and Z on side 0
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hkLast_next : nextIdx n kLast = ⟨0, by omega⟩ := by
    simp only [nextIdx, hn0, ↓reduceDIte, kLast]
    ext
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  let Y : Plane := ((1 - (1 - a) : ℝ) : ℂ) * vertex n 0 1 kLast +
      ((1 - a : ℝ) : ℂ) * vertex n 0 1 (nextIdx n kLast)
  let Z : Plane := ((1 - b : ℝ) : ℂ) * vertex n 0 1 ⟨0, by omega⟩ +
      (b : ℂ) * vertex n 0 1 (nextIdx n ⟨0, by omega⟩)
  have hY_on : onBoundary n 0 1 Y := ⟨kLast, 1 - a, by linarith, by linarith, rfl⟩
  have hZ_on : onBoundary n 0 1 Z := ⟨⟨0, by omega⟩, b, hb_nonneg, hb_le_one, rfl⟩
  have hX_in : insidePolygon n 0 1 ((1 - s : ℝ) : ℂ) := by
    have hr_eq : ((1 - s : ℝ) : ℂ) = ((-(s - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hr_eq]
    exact insidePolygon_neg_real hn (by linarith) (by linarith)
  have homega_kLast : vertex n 0 1 kLast * omega n 1 = 1 := by
    rw [← mul_comm (omega n 1), ← vertex_nextIdx hn0 kLast, hkLast_next, vertex_zero_one, omega_zero]
  have homega_next0 : vertex n 0 1 (nextIdx n ⟨0, by omega⟩) = omega n 1 := by
    rw [vertex_nextIdx hn0, vertex_zero_one, omega_zero, mul_one]
  have hV0 : vertex n 0 1 ⟨0, by omega⟩ = 1 := by
    rw [vertex_zero_one, omega_zero]
  have hY_sub_X : Y - ((1 - s : ℝ) : ℂ) = (a : ℂ) * vertex n 0 1 kLast + (b : ℂ) := by
    simp only [Y, hkLast_next, hV0]
    push_cast
    have hs_eq : (s : ℂ) = (a : ℂ) + (b : ℂ) := by exact_mod_cast hab_sum.symm
    rw [hs_eq]
    ring
  have hZ_sub_X : Z - ((1 - s : ℝ) : ℂ) = (a : ℂ) + (b : ℂ) * omega n 1 := by
    simp only [Z, hV0, homega_next0]
    push_cast
    have hs_eq : (s : ℂ) = (a : ℂ) + (b : ℂ) := by exact_mod_cast hab_sum.symm
    rw [hs_eq]
    ring
  have hZX_rot : Z - ((1 - s : ℝ) : ℂ) = omega n 1 * (Y - ((1 - s : ℝ) : ℂ)) := by
    rw [hZ_sub_X, hY_sub_X]
    calc (a : ℂ) + (b : ℂ) * omega n 1
        = (a : ℂ) * (vertex n 0 1 kLast * omega n 1) + omega n 1 * (b : ℂ) := by
          rw [homega_kLast]; ring
      _ = omega n 1 * ((a : ℂ) * vertex n 0 1 kLast + (b : ℂ)) := by ring
  have hXZ_norm : ‖Z - ((1 - s : ℝ) : ℂ)‖ = 1 := by
    have hsq : ‖Z - ((1 - s : ℝ) : ℂ)‖ ^ 2 = 1 := by
      rw [hZ_sub_X, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, omega_one_re, omega_one_im, zero_mul, sub_zero,
        add_zero, zero_add]
      have hsc := Real.sin_sq_add_cos_sq (theta n)
      nlinarith [hab_eq]
    have h0 : 0 ≤ ‖Z - ((1 - s : ℝ) : ℂ)‖ := norm_nonneg _
    nlinarith
  have hXY_norm : ‖Y - ((1 - s : ℝ) : ℂ)‖ = 1 := by
    have h := congr_arg norm hZX_rot
    rw [norm_mul, omega_norm, one_mul, hXZ_norm] at h
    exact h.symm
  refine ⟨Y, Z, hY_on, hZ_on, hX_in, ?_, ?_, ?_⟩
  · simpa [distance] using hXY_norm
  · simpa [distance] using hXZ_norm
  · simp only [distance]
    have hZY : Z - Y = (omega n 1 - 1) * (Y - ((1 - s : ℝ) : ℂ)) := by
      calc Z - Y
          = (Z - ((1 - s : ℝ) : ℂ)) - (Y - ((1 - s : ℝ) : ℂ)) := by ring
        _ = omega n 1 * (Y - ((1 - s : ℝ) : ℂ)) - (Y - ((1 - s : ℝ) : ℂ)) := by rw [hZX_rot]
        _ = (omega n 1 - 1) * (Y - ((1 - s : ℝ) : ℂ)) := by ring
    rw [hZY, norm_mul, hXY_norm, mul_one, norm_omega_one_sub_one hn]
    simp [sideLength, phi]

private lemma answerSet_subset_locus {n : ℕ} (hn : 5 ≤ n) :
    answerSet n 0 1 ⊆ locus n 0 1 := by
  have hn0 : n ≠ 0 := by omega
  intro X ⟨k, t, ht0, ht1, hX⟩
  have hcos_pos : 0 < Real.cos (phi n) := cos_phi_pos hn
  have hsec_ge : 1 ≤ 1 / Real.cos (phi n) :=
    one_le_div hcos_pos |>.mpr (Real.cos_le_one _)
  let s : ℝ := 1 + t * (1 / Real.cos (phi n) - 1)
  have hs1 : 1 ≤ s := by
    simp only [s]
    nlinarith
  have hs2 : s ≤ 1 / Real.cos (phi n) := by
    simp only [s]
    nlinarith
  have hX_eq : X = omega n k.val * ((1 - s : ℝ) : ℂ) := by
    rw [hX, zero_add, sub_zero, farPoint_zero_one]
    have h1s : (1 - s : ℝ) = -(t * (1 / Real.cos (phi n) - 1)) := by
      simp only [s]; ring
    rw [h1s]
    push_cast
    ring
  rw [hX_eq, locus_omega_mul hn0 k.val]
  exact neg_real_mem_locus hn hs1 hs2

/-! ### Forward: locus ⊆ answerSet -/

private lemma eq_omega_mul_or_symm {n : ℕ} (_hn : 5 ≤ n) {u v : Plane}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ‖v - u‖ = 2 * Real.sin (phi n)) :
    v = omega n 1 * u ∨ u = omega n 1 * v := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  let w : Plane := v / u
  have hw_norm : ‖w‖ = 1 := by simp [w, hu, hv]
  have hw1_norm : ‖w - 1‖ = 2 * Real.sin (phi n) := by
    have h : w - 1 = (v - u) / u := by simp [w, div_sub_one hu0]
    rw [h, norm_div, hu, div_one, huv]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hw_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    nlinarith
  have hw1_sq : (w.re - 1) ^ 2 + w.im ^ 2 = 2 - 2 * Real.cos (theta n) := by
    have h := congr_arg (· ^ 2) hw1_norm
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h
    have hcos : Real.cos (theta n) = 1 - 2 * Real.sin (phi n) ^ 2 := by
      rw [theta_eq_two_phi, Real.cos_two_mul']
      nlinarith [Real.sin_sq_add_cos_sq (phi n)]
    nlinarith
  have hw_re : w.re = Real.cos (theta n) := by linarith
  have hw_im_sq : w.im ^ 2 = Real.sin (theta n) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (theta n)
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_im_sq with hw_im | hw_im
  · left
    have hw_eq : w = omega n 1 := by
      apply Complex.ext
      · rw [hw_re, omega_one_re]
      · rw [hw_im, omega_one_im]
    calc v = w * u := by simp [w, div_mul_cancel₀ _ hu0]
      _ = omega n 1 * u := by rw [hw_eq]
  · right
    have hw_eq : w = starRingEnd ℂ (omega n 1) := by
      apply Complex.ext
      · simp [hw_re, omega_one_re]
      · simp [hw_im, omega_one_im]
    calc u = omega n 1 * starRingEnd ℂ (omega n 1) * u := by
          rw [omega_mul_conj_omega, one_mul]
      _ = omega n 1 * (w * u) := by rw [← hw_eq]; ring
      _ = omega n 1 * v := by simp [w, div_mul_cancel₀ _ hu0]

private lemma insidePolygon_re_lt_one {n : ℕ} (hn : 5 ≤ n) {X : Plane}
    (hX : insidePolygon n 0 1 X) : X.re < 1 := by
  have hn0 : n ≠ 0 := by omega
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  let k0 : Fin n := ⟨0, by omega⟩
  have hkLast_next : nextIdx n kLast = k0 := by
    simp only [nextIdx, hn0, ↓reduceDIte, kLast, k0]
    ext
    simp only [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
  have hV0 : vertex n 0 1 k0 = 1 := by simp [vertex_zero_one, k0, omega_zero]
  have hV1 : vertex n 0 1 (nextIdx n k0) = omega n 1 := by
    rw [vertex_nextIdx hn0, hV0, mul_one]
  have hVLast : vertex n 0 1 kLast = starRingEnd ℂ (omega n 1) := by
    have hmul : omega n 1 * vertex n 0 1 kLast = 1 := by
      rw [← vertex_nextIdx hn0 kLast, hkLast_next, hV0]
    calc vertex n 0 1 kLast
        = starRingEnd ℂ (omega n 1) * (omega n 1 * vertex n 0 1 kLast) := by
          rw [← mul_assoc, mul_comm (starRingEnd ℂ (omega n 1)), omega_mul_conj_omega, one_mul]
      _ = starRingEnd ℂ (omega n 1) := by rw [hmul, mul_one]
  have h1 := hX kLast
  rw [hkLast_next, hV0, hVLast] at h1
  have h2 := hX k0
  rw [hV1, hV0] at h2
  have h1_val : cross (1 - starRingEnd ℂ (omega n 1)) (X - starRingEnd ℂ (omega n 1)) =
      (1 - Real.cos (theta n)) * X.im - Real.sin (theta n) * (X.re - 1) := by
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im, omega_one_re, omega_one_im]
    have hsc := Real.sin_sq_add_cos_sq (theta n)
    nlinarith
  have h2_val : cross (omega n 1 - 1) (X - 1) =
      (Real.cos (theta n) - 1) * X.im - Real.sin (theta n) * (X.re - 1) := by
    simp only [cross, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      omega_one_re, omega_one_im]
    ring
  rw [h1_val] at h1
  rw [h2_val] at h2
  have hsum : -2 * Real.sin (theta n) * (X.re - 1) > 0 := by linarith
  have hsin := sin_theta_pos hn
  nlinarith

private def onSide (n : ℕ) (k : Fin n) (P : Plane) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    P = ((1 - t : ℝ) : ℂ) * vertex n 0 1 k + (t : ℂ) * vertex n 0 1 (nextIdx n k)

private lemma onSide_omega_mul {n : ℕ} (hn : n ≠ 0) (m : ℕ) (k : Fin n) (P : Plane) :
    onSide n ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩ (omega n m * P) ↔
      onSide n k P := by
  constructor <;> rintro ⟨t, ht0, ht1, hP⟩ <;> refine ⟨t, ht0, ht1, ?_⟩
  · apply mul_left_cancel₀ (show omega n m ≠ 0 from by
      intro h; have := omega_norm (n := n) m; rw [h, norm_zero] at this; norm_num at this)
    rw [hP, nextIdx_shift hn m k, ← omega_mul_vertex hn m k, ← omega_mul_vertex hn m (nextIdx n k)]
    ring
  · rw [hP, nextIdx_shift hn m k, ← omega_mul_vertex hn m k, ← omega_mul_vertex hn m (nextIdx n k)]
    ring

private lemma norm_sq_onSide_zero {n : ℕ} (hn : 5 ≤ n) {Y : Plane}
    (hY : onSide n ⟨0, by omega⟩ Y) : (Real.cos (phi n)) ^ 2 ≤ ‖Y‖ ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  rcases hY with ⟨t, ht0, ht1, rfl⟩
  have hV0 : vertex n 0 1 ⟨0, by omega⟩ = 1 := by simp [vertex_zero_one, omega_zero]
  have hV1 : vertex n 0 1 (nextIdx n ⟨0, by omega⟩) = omega n 1 := by
    rw [vertex_nextIdx hn0, hV0, mul_one]
  rw [hV0, hV1, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im,
    omega_one_re, omega_one_im, mul_one, sub_zero, add_zero, zero_mul, zero_add]
  have hcos : Real.cos (theta n) = 1 - 2 * Real.sin (phi n) ^ 2 := by
    rw [theta_eq_two_phi, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (phi n)]
  have hsc_theta := Real.sin_sq_add_cos_sq (theta n)
  have hsc_phi := Real.sin_sq_add_cos_sq (phi n)
  have h4t : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hsin_sq : 0 ≤ Real.sin (phi n) ^ 2 := sq_nonneg _
  nlinarith

private lemma norm_sq_onSide {n : ℕ} (hn : 5 ≤ n) {k : Fin n} {P : Plane}
    (hP : onSide n k P) : (Real.cos (phi n)) ^ 2 ≤ ‖P‖ ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  let m : ℕ := n - k.val
  have hm_shift : (k.val + m) % n = 0 := by
    have hk := k.isLt
    have hsum : k.val + m = n := by
      simp only [m]
      omega
    rw [hsum, Nat.mod_self]
  have hP' : onSide n ⟨0, by omega⟩ (omega n m * P) := by
    have h1 : (⟨0, by omega⟩ : Fin n) = ⟨(k.val + m) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn0)⟩ := by
      ext; exact hm_shift.symm
    rw [h1]
    exact (onSide_omega_mul hn0 m k P).mpr hP
  have hnorm : ‖omega n m * P‖ = ‖P‖ := by rw [norm_mul, omega_norm, one_mul]
  rw [← hnorm]
  exact norm_sq_onSide_zero hn hP'

private lemma cos_mul_theta_le_cos_two_theta {n m : ℕ} (hn : 6 ≤ n)
    (hm2 : 2 ≤ m) (hmn : m ≤ n - 2) :
    Real.cos ((m : ℝ) * theta n) ≤ Real.cos (2 * theta n) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have htp : 0 ≤ theta n := (theta_pos (by omega)).le
  have h2t_nonneg : 0 ≤ 2 * theta n := mul_nonneg (by norm_num) htp
  have h2t_le_pi : 2 * theta n ≤ Real.pi := by
    have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast hn
    have : theta n ≤ Real.pi / 3 := by
      simp only [theta]
      rw [div_le_div_iff₀ hn0 (by norm_num : (0 : ℝ) < 3)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  by_cases hle : (m : ℝ) * theta n ≤ Real.pi
  · apply Real.strictAntiOn_cos.antitoneOn ⟨h2t_nonneg, h2t_le_pi⟩
      ⟨mul_nonneg (Nat.cast_nonneg m) htp, hle⟩
    have hm2r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    nlinarith
  · push Not at hle
    have hcos_sym : Real.cos ((m : ℝ) * theta n) = Real.cos (((n - m : ℕ) : ℝ) * theta n) := by
      have hsub : ((n - m : ℕ) : ℝ) * theta n = 2 * Real.pi - (m : ℝ) * theta n := by
        have hmn' : m ≤ n := by omega
        rw [Nat.cast_sub hmn']
        simp only [theta]
        field_simp [hn0.ne']
      rw [hsub, Real.cos_two_pi_sub]
    rw [hcos_sym]
    have hnm_nonneg : 0 ≤ ((n - m : ℕ) : ℝ) * theta n :=
      mul_nonneg (Nat.cast_nonneg _) htp
    have hnm_le_pi : ((n - m : ℕ) : ℝ) * theta n ≤ Real.pi := by
      have hmn' : m ≤ n := by omega
      rw [Nat.cast_sub hmn']
      have hsub : (n : ℝ) * theta n = 2 * Real.pi := by
        simp only [theta]; field_simp [hn0.ne']
      nlinarith
    apply Real.strictAntiOn_cos.antitoneOn ⟨h2t_nonneg, h2t_le_pi⟩ ⟨hnm_nonneg, hnm_le_pi⟩
    have hnm2 : (2 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      have : 2 ≤ n - m := by omega
      exact_mod_cast this
    nlinarith

private lemma real_mul_conj_le_norm_mul {z u : Plane} :
    (z * starRingEnd ℂ u).re ≤ ‖z‖ * ‖u‖ := by
  calc (z * starRingEnd ℂ u).re
      ≤ |((z * starRingEnd ℂ u).re)| := le_abs_self _
    _ ≤ ‖z * starRingEnd ℂ u‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * ‖u‖ := by rw [norm_mul, Complex.norm_conj]

private lemma boundary_pair_adjacent_zero {n : ℕ} (hn : 5 ≤ n) {k : Fin n} {Y Z : Plane}
    (hY : onSide n ⟨0, by omega⟩ Y) (hZ : onSide n k Z)
    (hYZ : ‖Z - Y‖ = 2 * Real.sin (phi n)) :
    ∃ m : Fin n,
      (onSide n ⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ Y ∧ onSide n m Z) ∨
      (onSide n ⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ Z ∧ onSide n m Y) := by
  have hn0 : n ≠ 0 := by omega
  have hsin_pos : 0 < Real.sin (phi n) := sin_phi_pos hn
  have hcos_pos : 0 < Real.cos (theta n) := cos_theta_pos hn
  have hV0 : vertex n 0 1 ⟨0, by omega⟩ = 1 := by simp [vertex_zero_one, omega_zero]
  have hV1 : vertex n 0 1 (nextIdx n ⟨0, by omega⟩) = omega n 1 := by
    rw [vertex_nextIdx hn0, hV0, mul_one]
  rcases hY with ⟨t1, ht10, ht11, rfl⟩
  rw [hV0, hV1]
  by_cases hk0 : k.val = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq] at hZ
    rcases hZ with ⟨t2, ht20, ht21, rfl⟩
    rw [hV0, hV1] at hYZ ⊢
    have hdiff : ((1 - t2 : ℝ) : ℂ) * 1 + (t2 : ℂ) * omega n 1 -
        (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1) =
        ((t2 - t1 : ℝ) : ℂ) * (omega n 1 - 1) := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_omega_one_sub_one hn] at hYZ
    have habs : |t2 - t1| = 1 := by nlinarith
    have h01 : (t1 = 0 ∧ t2 = 1) ∨ (t1 = 1 ∧ t2 = 0) := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h <;>
        [left; right] <;> constructor <;> linarith
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hmPrev : (⟨(0 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
      ext; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have hmNext : nextIdx n ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = ⟨0, by omega⟩ := by
      simp only [nextIdx, hn0, ↓reduceDIte]; ext
      simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      refine ⟨⟨1, by norm_num, by norm_num, ?_⟩, ⟨1, by norm_num, by norm_num, ?_⟩⟩
      · rw [hmPrev, hmNext, hV0]; push_cast; ring
      · rw [hV0, hV1]
    · right
      refine ⟨⟨1, by norm_num, by norm_num, ?_⟩, ⟨1, by norm_num, by norm_num, ?_⟩⟩
      · rw [hmPrev, hmNext, hV0]; push_cast; ring
      · rw [hV0, hV1]
  · by_cases hk1 : k.val = 1
    · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
      rw [hk_eq] at hZ
      have hmPrev : (⟨((⟨1, by omega⟩ : Fin n).val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨0, by omega⟩ := by
        ext; simp [Nat.add_sub_cancel' (by omega : 1 ≤ n)]
      refine ⟨⟨1, by omega⟩, Or.inl ⟨⟨t1, ht10, ht11, ?_⟩, hZ⟩⟩
      rw [hmPrev, hV0, hV1]
    · by_cases hkn1 : k.val = n - 1
      · have hk_eq : k = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := Fin.ext hkn1
        rw [hk_eq] at hZ
        refine ⟨⟨0, by omega⟩, Or.inr ⟨?_, ⟨t1, ht10, ht11, by rw [hV0, hV1]⟩⟩⟩
        simpa [Nat.mod_eq_of_lt (by omega : n - 1 < n)] using hZ
      · by_cases hk2 : k.val = 2
        · have hk_eq : k = ⟨2, by omega⟩ := Fin.ext hk2
          rw [hk_eq] at hZ
          rcases hZ with ⟨t2, ht20, ht21, rfl⟩
          have hVk : vertex n 0 1 ⟨2, by omega⟩ = omega n 1 * omega n 1 := by
            simp [vertex_zero_one, ← omega_add]
          have hVk_next : vertex n 0 1 (nextIdx n ⟨2, by omega⟩) =
              omega n 1 * omega n 1 * omega n 1 := by
            rw [vertex_nextIdx hn0, hVk]; ring
          rw [hVk, hVk_next, hV0, hV1] at hYZ
          let u : Plane := omega n 1 * (omega n 1 - 1)
          have hu_norm : ‖u‖ = 2 * Real.sin (phi n) := by
            simp only [u, norm_mul, omega_norm, one_mul, norm_omega_one_sub_one hn]
          have hdiff : ((1 - t2 : ℝ) : ℂ) * (omega n 1 * omega n 1) +
              (t2 : ℂ) * (omega n 1 * omega n 1 * omega n 1) -
              (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1) =
              u + ((1 - t1 : ℝ) : ℂ) * (omega n 1 - 1) + (t2 : ℂ) * (omega n 1 * u) := by
            simp only [u]; push_cast; ring
          have hdot1 : (u * starRingEnd ℂ u).re = (2 * Real.sin (phi n)) ^ 2 := by
            rw [Complex.mul_conj', hu_norm]
            norm_cast
          have hdot2 : ((omega n 1 - 1) * starRingEnd ℂ u).re =
              (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
            have h : (omega n 1 - 1) * starRingEnd ℂ u =
                ((omega n 1 - 1) * starRingEnd ℂ (omega n 1 - 1)) * starRingEnd ℂ (omega n 1) := by
              simp only [u, map_mul]; ring
            rw [h, Complex.mul_conj', norm_omega_one_sub_one hn, ← Complex.ofReal_pow,
              Complex.re_ofReal_mul, Complex.conj_re, omega_one_re]
          have hdot3 : ((omega n 1 * u) * starRingEnd ℂ u).re =
              (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
            have h : (omega n 1 * u) * starRingEnd ℂ u =
                (u * starRingEnd ℂ u) * omega n 1 := by ring
            rw [h, Complex.mul_conj', hu_norm, ← Complex.ofReal_pow,
              Complex.re_ofReal_mul, omega_one_re]
          have hdot : (((((1 - t2 : ℝ) : ℂ) * (omega n 1 * omega n 1) +
              (t2 : ℂ) * (omega n 1 * omega n 1 * omega n 1) -
              (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1))) * starRingEnd ℂ u).re =
              (2 * Real.sin (phi n)) ^ 2 * (1 + (1 - t1 + t2) * Real.cos (theta n)) := by
            rw [hdiff]
            simp only [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]
            rw [hdot1]
            have h2' : ((omega n 1 - 1) * starRingEnd ℂ u).re =
                (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := hdot2
            have h3' : (omega n 1 * (u * starRingEnd ℂ u)).re =
                (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
              simpa [mul_assoc] using hdot3
            rw [h2', h3']
            ring
          have hle : (((((1 - t2 : ℝ) : ℂ) * (omega n 1 * omega n 1) +
              (t2 : ℂ) * (omega n 1 * omega n 1 * omega n 1) -
              (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1))) * starRingEnd ℂ u).re ≤
              (2 * Real.sin (phi n)) ^ 2 := by
            calc _ ≤ ‖((1 - t2 : ℝ) : ℂ) * (omega n 1 * omega n 1) +
                    (t2 : ℂ) * (omega n 1 * omega n 1 * omega n 1) -
                    (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1)‖ * ‖u‖ :=
                  real_mul_conj_le_norm_mul
              _ = (2 * Real.sin (phi n)) ^ 2 := by rw [hYZ, hu_norm]; ring
          rw [hdot] at hle
          have hpos : 0 < (2 * Real.sin (phi n)) ^ 2 := by positivity
          have h1t1_t2_cos : 1 + (1 - t1 + t2) * Real.cos (theta n) ≤ 1 := by nlinarith
          have h1t1_t2 : 1 - t1 + t2 ≤ 0 := by nlinarith
          have ht1_eq : t1 = 1 := by linarith
          have ht2_eq : t2 = 0 := by linarith
          subst ht1_eq; subst ht2_eq
          have hmPrev : (⟨((⟨1, by omega⟩ : Fin n).val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
              ⟨0, by omega⟩ := by
            ext; simp [Nat.add_sub_cancel' (by omega : 1 ≤ n)]
          refine ⟨⟨1, by omega⟩, Or.inl ⟨⟨1, by norm_num, by norm_num, ?_⟩,
            ⟨1, by norm_num, by norm_num, ?_⟩⟩⟩
          · rw [hmPrev, hV0, hV1]
          · simp only [nextIdx, hn0, ↓reduceDIte, vertex_zero_one,
              Nat.mod_eq_of_lt (by omega : 1 + 1 < n)]
            norm_num
        · by_cases hkn2 : k.val = n - 2
          · have hk_eq : k = ⟨n - 2, by omega⟩ := Fin.ext hkn2
            rw [hk_eq] at hZ
            rcases hZ with ⟨t2, ht20, ht21, rfl⟩
            let v : Plane := starRingEnd ℂ (omega n 1) - 1
            have hv_norm : ‖v‖ = 2 * Real.sin (phi n) := by
              have h : omega n 1 * v = 1 - omega n 1 := by
                simp only [v, mul_sub, omega_mul_conj_omega, mul_one]
              have h2 : ‖omega n 1 * v‖ = ‖v‖ := by rw [norm_mul, omega_norm, one_mul]
              rw [← h2, h, norm_sub_rev, norm_omega_one_sub_one hn]
            have hV_n1 : vertex n 0 1 (nextIdx n ⟨n - 2, by omega⟩) =
                starRingEnd ℂ (omega n 1) := by
              have h1 : (nextIdx n ⟨n - 2, by omega⟩).val = n - 1 := by
                simp only [nextIdx, hn0, ↓reduceDIte]
                rw [Nat.mod_eq_of_lt (by omega)]
                omega
              rw [vertex_zero_one, h1]
              apply mul_left_cancel₀ (show omega n 1 ≠ 0 from by
                intro h; have := omega_norm (n := n) 1; rw [h, norm_zero] at this; norm_num at this)
              rw [omega_mul_conj_omega, ← omega_add, show 1 + (n - 1) = n by omega, omega_n hn0]
            have hV_n2 : vertex n 0 1 ⟨n - 2, by omega⟩ =
                starRingEnd ℂ (omega n 1) * starRingEnd ℂ (omega n 1) := by
              apply mul_left_cancel₀ (show omega n 1 ≠ 0 from by
                intro h; have := omega_norm (n := n) 1; rw [h, norm_zero] at this; norm_num at this)
              rw [← mul_assoc, omega_mul_conj_omega, one_mul, ← vertex_nextIdx hn0, hV_n1]
            rw [hV_n2, hV_n1, hV0, hV1] at hYZ
            have hdiff : ((1 - t2 : ℝ) : ℂ) * (starRingEnd ℂ (omega n 1) * starRingEnd ℂ (omega n 1)) +
                (t2 : ℂ) * starRingEnd ℂ (omega n 1) -
                (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1) =
                v + (t1 : ℂ) * (omega n 1 * v) + ((1 - t2 : ℝ) : ℂ) * (starRingEnd ℂ (omega n 1) * v) := by
              simp only [v, mul_sub, omega_mul_conj_omega, mul_one]; push_cast; ring
            have hdot1 : (v * starRingEnd ℂ v).re = (2 * Real.sin (phi n)) ^ 2 := by
              rw [Complex.mul_conj', hv_norm]
              norm_cast
            have hdot2 : ((omega n 1 * v) * starRingEnd ℂ v).re =
                (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
              have h : (omega n 1 * v) * starRingEnd ℂ v = (v * starRingEnd ℂ v) * omega n 1 := by ring
              rw [h, Complex.mul_conj', hv_norm, ← Complex.ofReal_pow,
                Complex.re_ofReal_mul, omega_one_re]
            have hdot3 : ((starRingEnd ℂ (omega n 1) * v) * starRingEnd ℂ v).re =
                (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
              have h : (starRingEnd ℂ (omega n 1) * v) * starRingEnd ℂ v =
                  (v * starRingEnd ℂ v) * starRingEnd ℂ (omega n 1) := by ring
              rw [h, Complex.mul_conj', hv_norm, ← Complex.ofReal_pow,
                Complex.re_ofReal_mul, Complex.conj_re, omega_one_re]
            have hdot : (((((1 - t2 : ℝ) : ℂ) * (starRingEnd ℂ (omega n 1) * starRingEnd ℂ (omega n 1)) +
                (t2 : ℂ) * starRingEnd ℂ (omega n 1) -
                (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1))) * starRingEnd ℂ v).re =
                (2 * Real.sin (phi n)) ^ 2 * (1 + (t1 + (1 - t2)) * Real.cos (theta n)) := by
              rw [hdiff]
              simp only [add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul]
              rw [hdot1]
              have h2' : (omega n 1 * (v * starRingEnd ℂ v)).re =
                  (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
                simpa [mul_assoc] using hdot2
              have h3' : (starRingEnd ℂ (omega n 1) * (v * starRingEnd ℂ v)).re =
                  (2 * Real.sin (phi n)) ^ 2 * Real.cos (theta n) := by
                simpa [mul_assoc] using hdot3
              rw [h2', h3']
              ring
            have hle : (((((1 - t2 : ℝ) : ℂ) * (starRingEnd ℂ (omega n 1) * starRingEnd ℂ (omega n 1)) +
                (t2 : ℂ) * starRingEnd ℂ (omega n 1) -
                (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1))) * starRingEnd ℂ v).re ≤
                (2 * Real.sin (phi n)) ^ 2 := by
              calc _ ≤ ‖((1 - t2 : ℝ) : ℂ) * (starRingEnd ℂ (omega n 1) * starRingEnd ℂ (omega n 1)) +
                      (t2 : ℂ) * starRingEnd ℂ (omega n 1) -
                      (((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1)‖ * ‖v‖ :=
                    real_mul_conj_le_norm_mul
                _ = (2 * Real.sin (phi n)) ^ 2 := by rw [hYZ, hv_norm]; ring
            rw [hdot] at hle
            have hpos : 0 < (2 * Real.sin (phi n)) ^ 2 := by positivity
            have ht1_t2_cos : 1 + (t1 + (1 - t2)) * Real.cos (theta n) ≤ 1 := by nlinarith
            have ht1_t2 : t1 + (1 - t2) ≤ 0 := by nlinarith
            have ht1_eq : t1 = 0 := by linarith
            have ht2_eq : t2 = 1 := by linarith
            subst ht1_eq; subst ht2_eq
            refine ⟨⟨0, by omega⟩, Or.inr ⟨⟨0, by norm_num, by norm_num, ?_⟩,
              ⟨0, by norm_num, by norm_num, ?_⟩⟩⟩
            · have hmPrev : (⟨(0 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
                  ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ := by
                ext; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
              have hmNext : nextIdx n ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = ⟨0, by omega⟩ := by
                simp only [nextIdx, hn0, ↓reduceDIte]; ext
                simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
              have hVLast : vertex n 0 1 ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ =
                  starRingEnd ℂ (omega n 1) := by
                have h1 : (nextIdx n ⟨n - 2, by omega⟩).val = n - 1 := by
                  simp only [nextIdx, hn0, ↓reduceDIte]
                  rw [Nat.mod_eq_of_lt (by omega)]
                  omega
                have h2 : (⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin n) =
                    nextIdx n ⟨n - 2, by omega⟩ := Fin.ext h1.symm
                rw [h2, hV_n1]
              rw [hmPrev, hmNext, hV0, hVLast, hV_n1]
              push_cast; ring
            · rw [hV0, hV1]
          · -- 3 ≤ k.val ≤ n - 3, so 6 ≤ n
            exfalso
            have hk3 : 3 ≤ k.val := by omega
            have hkn3 : k.val ≤ n - 3 := by omega
            have hn6 : 6 ≤ n := by omega
            let Y0 : Plane := ((1 - t1 : ℝ) : ℂ) * 1 + (t1 : ℂ) * omega n 1
            have hY0_norm : (Real.cos (phi n)) ^ 2 ≤ ‖Y0‖ ^ 2 := by
              apply norm_sq_onSide_zero hn
              exact ⟨t1, ht10, ht11, by rw [hV0, hV1]⟩
            rcases hZ with ⟨t2, ht20, ht21, rfl⟩
            let Z0 : Plane := ((1 - t2 : ℝ) : ℂ) * vertex n 0 1 k +
                (t2 : ℂ) * vertex n 0 1 (nextIdx n k)
            have hZ0_norm : (Real.cos (phi n)) ^ 2 ≤ ‖Z0‖ ^ 2 :=
              norm_sq_onSide hn ⟨t2, ht20, ht21, rfl⟩
            have hVk : vertex n 0 1 k = omega n k.val := vertex_zero_one n k
            have hVk_next : vertex n 0 1 (nextIdx n k) = omega n (k.val + 1) := by
              rw [vertex_nextIdx hn0, hVk, ← omega_add, add_comm]
            have hconj1 : starRingEnd ℂ (omega n 1) * omega n k.val = omega n (k.val - 1) := by
              apply mul_left_cancel₀ (show omega n 1 ≠ 0 from by
                intro h; have := omega_norm (n := n) 1; rw [h, norm_zero] at this; norm_num at this)
              rw [← mul_assoc, omega_mul_conj_omega, one_mul, ← omega_add,
                show 1 + (k.val - 1) = k.val by omega]
            have hconj1' : starRingEnd ℂ (omega n 1) * omega n (k.val + 1) = omega n k.val := by
              apply mul_left_cancel₀ (show omega n 1 ≠ 0 from by
                intro h; have := omega_norm (n := n) 1; rw [h, norm_zero] at this; norm_num at this)
              rw [← mul_assoc, omega_mul_conj_omega, one_mul, ← omega_add, add_comm 1 k.val]
            have hZY_re : (Z0 * starRingEnd ℂ Y0).re =
                (1 - t1) * (1 - t2) * Real.cos ((k.val : ℝ) * theta n) +
                (1 - t1) * t2 * Real.cos (((k.val + 1 : ℕ) : ℝ) * theta n) +
                t1 * (1 - t2) * Real.cos (((k.val - 1 : ℕ) : ℝ) * theta n) +
                t1 * t2 * Real.cos ((k.val : ℝ) * theta n) := by
              have hexp : Z0 * starRingEnd ℂ Y0 =
                  ((1 - t1) * (1 - t2) : ℝ) * omega n k.val +
                  ((1 - t1) * t2 : ℝ) * omega n (k.val + 1) +
                  (t1 * (1 - t2) : ℝ) * omega n (k.val - 1) +
                  (t1 * t2 : ℝ) * omega n k.val := by
                simp only [Z0, Y0, hVk, hVk_next, map_add, map_mul, Complex.conj_ofReal, map_one]
                push_cast
                calc (((1 : ℂ) - ↑t2) * omega n ↑k + ↑t2 * omega n (↑k + 1)) *
                      ((1 - ↑t1) * 1 + ↑t1 * (starRingEnd ℂ) (omega n 1))
                    = ↑((1 - t1) * (1 - t2)) * omega n ↑k + ↑((1 - t1) * t2) * omega n (↑k + 1) +
                      ↑(t1 * (1 - t2)) * ((starRingEnd ℂ) (omega n 1) * omega n ↑k) +
                      ↑(t1 * t2) * ((starRingEnd ℂ) (omega n 1) * omega n (↑k + 1)) := by
                      push_cast; ring
                  _ = _ := by rw [hconj1, hconj1']; push_cast; ring
              rw [hexp]
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, omega_re]
              simp only [theta, mul_div_assoc, mul_assoc]
              ring_nf
            have hc1 : Real.cos ((k.val : ℝ) * theta n) ≤ Real.cos (2 * theta n) :=
              cos_mul_theta_le_cos_two_theta hn6 (by omega) (by omega)
            have hc2 : Real.cos (((k.val + 1 : ℕ) : ℝ) * theta n) ≤ Real.cos (2 * theta n) :=
              cos_mul_theta_le_cos_two_theta hn6 (by omega) (by omega)
            have hc3 : Real.cos (((k.val - 1 : ℕ) : ℝ) * theta n) ≤ Real.cos (2 * theta n) :=
              cos_mul_theta_le_cos_two_theta hn6 (by omega) (by omega)
            have hZY_le : (Z0 * starRingEnd ℂ Y0).re ≤ Real.cos (2 * theta n) := by
              rw [hZY_re]
              have h11 : 0 ≤ (1 - t1) * (1 - t2) := mul_nonneg (by linarith) (by linarith)
              have h12 : 0 ≤ (1 - t1) * t2 := mul_nonneg (by linarith) ht20
              have h21 : 0 ≤ t1 * (1 - t2) := mul_nonneg ht10 (by linarith)
              have h22 : 0 ≤ t1 * t2 := mul_nonneg ht10 ht20
              nlinarith
            have hnorm_sq : ‖Z0 - Y0‖ ^ 2 = ‖Z0‖ ^ 2 + ‖Y0‖ ^ 2 - 2 * (Z0 * starRingEnd ℂ Y0).re := by
              rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
                Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
              simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
              ring
            have hdiff_gt : (2 * Real.sin (phi n)) ^ 2 <
                2 * (Real.cos (phi n)) ^ 2 - 2 * Real.cos (2 * theta n) := by
              have hcos2phi : 2 * (Real.cos (phi n)) ^ 2 = 1 + Real.cos (theta n) := by
                rw [theta_eq_two_phi, Real.cos_two_mul]; ring
              have hsin2phi : (2 * Real.sin (phi n)) ^ 2 = 2 - 2 * Real.cos (theta n) := by
                rw [theta_eq_two_phi, Real.cos_two_mul']
                nlinarith [Real.sin_sq_add_cos_sq (phi n)]
              have hcos2theta : Real.cos (2 * theta n) = 2 * (Real.cos (theta n)) ^ 2 - 1 := by
                rw [Real.cos_two_mul]
              have hct_pos : 0 < Real.cos (theta n) := cos_theta_pos hn
              have hct_lt : Real.cos (theta n) < 1 := by
                have h1 : Real.cos (theta n) = 1 - 2 * (Real.sin (phi n)) ^ 2 := by
                  rw [theta_eq_two_phi, Real.cos_two_mul']
                  nlinarith [Real.sin_sq_add_cos_sq (phi n)]
                nlinarith [sq_pos_of_pos hsin_pos]
              nlinarith
            have hYZ_sq : ‖Z0 - Y0‖ ^ 2 = (2 * Real.sin (phi n)) ^ 2 := by
              have hZ0_eq : Z0 = ((1 - t2 : ℝ) : ℂ) * vertex n 0 1 k +
                  (t2 : ℂ) * vertex n 0 1 (nextIdx n k) := rfl
              have hY0_eq : Y0 = ((1 - t1 : ℝ) : ℂ) * vertex n 0 1 ⟨0, by omega⟩ +
                  (t1 : ℂ) * vertex n 0 1 (nextIdx n ⟨0, by omega⟩) := by
                simp only [Y0, hV0, hV1]
              rw [hZ0_eq, hY0_eq, hYZ]
            nlinarith

private lemma boundary_pair_adjacent {n : ℕ} (hn : 5 ≤ n) {Y Z : Plane}
    (hY : onBoundary n 0 1 Y) (hZ : onBoundary n 0 1 Z)
    (hYZ : ‖Z - Y‖ = 2 * Real.sin (phi n)) :
    ∃ m : Fin n,
      (onSide n ⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ Y ∧ onSide n m Z) ∨
      (onSide n ⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ Z ∧ onSide n m Y) := by
  have hn0 : n ≠ 0 := by omega
  rcases hY with ⟨j, tj, htj0, htj1, hYj⟩
  rcases hZ with ⟨k, tk, htk0, htk1, hZk⟩
  let r : ℕ := n - j.val
  have hjr : (j.val + r) % n = 0 := by
    have hj := j.isLt
    have hsum : j.val + r = n := by simp only [r]; omega
    rw [hsum, Nat.mod_self]
  let Y' : Plane := omega n r * Y
  let Z' : Plane := omega n r * Z
  have hY' : onSide n ⟨0, by omega⟩ Y' := by
    have h0 : (⟨0, by omega⟩ : Fin n) = ⟨(j.val + r) % n, Nat.mod_lt _ (by omega)⟩ := by
      ext; exact hjr.symm
    rw [h0]
    exact (onSide_omega_mul hn0 r j Y).mpr ⟨tj, htj0, htj1, hYj⟩
  let k' : Fin n := ⟨(k.val + r) % n, Nat.mod_lt _ (by omega)⟩
  have hZ' : onSide n k' Z' := (onSide_omega_mul hn0 r k Z).mpr ⟨tk, htk0, htk1, hZk⟩
  have hYZ' : ‖Z' - Y'‖ = 2 * Real.sin (phi n) := by
    have h : Z' - Y' = omega n r * (Z - Y) := by simp only [Z', Y']; ring
    rw [h, norm_mul, omega_norm, one_mul, hYZ]
  rcases boundary_pair_adjacent_zero hn hY' hZ' hYZ' with ⟨m', hm'⟩
  let m : Fin n := ⟨(m'.val + j.val) % n, Nat.mod_lt _ (by omega)⟩
  refine ⟨m, ?_⟩
  have hm_shift : (m.val + r) % n = m'.val := by
    simp only [m, r]
    have hm'lt := m'.isLt
    have hjlt := j.isLt
    rw [Nat.mod_add_mod, show m'.val + j.val + (n - j.val) = m'.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hm'lt]
  have hmPrev_shift : ((⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val + r) % n =
      (m'.val + (n - 1)) % n := by
    simp only [m, r]
    have hjlt := j.isLt
    rw [Nat.mod_add_mod]
    calc ((m'.val + j.val) % n + (n - 1) + (n - j.val)) % n
        = ((m'.val + j.val) % n + ((n - 1) + (n - j.val))) % n := by ring_nf
      _ = (m'.val + j.val + ((n - 1) + (n - j.val))) % n := Nat.mod_add_mod _ _ _
      _ = (m'.val + (n - 1) + n) % n := by congr 1; omega
      _ = (m'.val + (n - 1)) % n := Nat.add_mod_right _ _
  have hm_eq : (⟨(m.val + r) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = m' := Fin.ext hm_shift
  have hmPrev_eq : (⟨((⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val + r) % n,
      Nat.mod_lt _ (by omega)⟩ : Fin n) =
      ⟨(m'.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmPrev_shift
  rcases hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    constructor
    · rw [← onSide_omega_mul hn0 r, hmPrev_eq]; exact h1
    · rw [← onSide_omega_mul hn0 r, hm_eq]; exact h2
  · right
    constructor
    · rw [← onSide_omega_mul hn0 r, hmPrev_eq]; exact h1
    · rw [← onSide_omega_mul hn0 r, hm_eq]; exact h2

private lemma locus_subset_answerSet_aligned {n : ℕ} (hn : 5 ≤ n) {X Y Z : Plane}
    (hY : onSide n ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ Y)
    (hZ : onSide n ⟨0, by omega⟩ Z)
    (hX : insidePolygon n 0 1 X)
    (hXY : ‖Y - X‖ = 1) (hXZ : ‖Z - X‖ = 1)
    (hYZ : ‖Z - Y‖ = 2 * Real.sin (phi n)) :
    ∃ s : ℝ, 1 ≤ s ∧ s ≤ 1 / Real.cos (phi n) ∧ X = ((1 - s : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by omega
  have hsin_pos : 0 < Real.sin (phi n) := sin_phi_pos hn
  have hcos_pos : 0 < Real.cos (phi n) := cos_phi_pos hn
  have hcos_theta_pos : 0 < Real.cos (theta n) := cos_theta_pos hn
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hkLast_next : nextIdx n kLast = ⟨0, by omega⟩ := by
    simp only [nextIdx, hn0, ↓reduceDIte, kLast]; ext
    simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hV0 : vertex n 0 1 ⟨0, by omega⟩ = 1 := by simp [vertex_zero_one, omega_zero]
  have hV1 : vertex n 0 1 (nextIdx n ⟨0, by omega⟩) = omega n 1 := by
    rw [vertex_nextIdx hn0, hV0, mul_one]
  have hVLast : vertex n 0 1 kLast = starRingEnd ℂ (omega n 1) := by
    apply mul_left_cancel₀ (show omega n 1 ≠ 0 from by
      intro h; have := omega_norm (n := n) 1; rw [h, norm_zero] at this; norm_num at this)
    rw [omega_mul_conj_omega, ← vertex_nextIdx hn0 kLast, hkLast_next, hV0]
  rcases hY with ⟨t1, ht10, ht11, rfl⟩
  rcases hZ with ⟨t2, ht20, ht21, rfl⟩
  let a : ℝ := 1 - t1
  let b : ℝ := t2
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := ht20
  have hY_eq : ((1 - t1 : ℝ) : ℂ) * vertex n 0 1 kLast +
      (t1 : ℂ) * vertex n 0 1 (nextIdx n kLast) =
      (1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1) := by
    rw [hkLast_next, hV0, hVLast]
    simp only [a]; push_cast; ring
  have hZ_eq : ((1 - t2 : ℝ) : ℂ) * vertex n 0 1 ⟨0, by omega⟩ +
      (t2 : ℂ) * vertex n 0 1 (nextIdx n ⟨0, by omega⟩) =
      (1 - (b : ℂ)) + (b : ℂ) * omega n 1 := by
    rw [hV0, hV1]
    simp only [b]; push_cast; ring
  rw [hY_eq] at hXY hYZ
  rw [hZ_eq] at hXZ hYZ
  have homega1_ne : omega n 1 - 1 ≠ 0 := by
    intro h
    have := norm_omega_one_sub_one hn
    rw [h, norm_zero] at this
    linarith
  have hYZ' : ‖((1 - (b : ℂ)) + (b : ℂ) * omega n 1 - X) -
      ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1) - X)‖ = 2 * Real.sin (phi n) := by
    simpa [sub_sub_sub_cancel_right] using hYZ
  rcases eq_omega_mul_or_symm hn hXY hXZ hYZ' with hrot | hrot
  · -- Case 1: Z - X = omega n 1 * (Y - X)
    have hX_mul : (omega n 1 - 1) * X =
        (omega n 1 - 1) * ((1 - (a + b) : ℝ) : ℂ) := by
      have h1 : omega n 1 * ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1)) -
          ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) =
          (omega n 1 - 1) * ((1 - (a + b) : ℝ) : ℂ) := by
        calc omega n 1 * ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1)) -
              ((1 - (b : ℂ)) + (b : ℂ) * omega n 1)
            = omega n 1 * (1 - (a : ℂ)) + (a : ℂ) * (omega n 1 * starRingEnd ℂ (omega n 1)) -
              ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) := by ring
          _ = omega n 1 * (1 - (a : ℂ)) + (a : ℂ) -
              ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) := by rw [omega_mul_conj_omega, mul_one]
          _ = (omega n 1 - 1) * ((1 - (a + b) : ℝ) : ℂ) := by push_cast; ring
      calc (omega n 1 - 1) * X
          = omega n 1 * ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1)) -
              ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) := by linear_combination hrot
        _ = (omega n 1 - 1) * ((1 - (a + b) : ℝ) : ℂ) := h1
    have hX_eq : X = ((1 - (a + b) : ℝ) : ℂ) := mul_left_cancel₀ homega1_ne hX_mul
    refine ⟨a + b, ?_, ?_, hX_eq⟩
    · have hZX_eq : (1 - (b : ℂ)) + (b : ℂ) * omega n 1 - X =
          (a : ℂ) + (b : ℂ) * omega n 1 := by
        rw [hX_eq]; push_cast; ring
      have hsq : ‖(a : ℂ) + (b : ℂ) * omega n 1‖ ^ 2 = 1 := by
        rw [← hZX_eq, hXZ]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, omega_one_re, omega_one_im, zero_mul, sub_zero,
        add_zero, zero_add] at hsq
      have hsc := Real.sin_sq_add_cos_sq (theta n)
      have hab_eq : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (theta n) = 1 := by nlinarith
      have h1_eq : (a + b) ^ 2 - 2 * a * b * (1 - Real.cos (theta n)) = 1 := by linarith
      have hcos_le : Real.cos (theta n) ≤ 1 := Real.cos_le_one _
      have hab_sq : 1 ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg ha0 hb0]
      nlinarith
    · have hZX_eq : (1 - (b : ℂ)) + (b : ℂ) * omega n 1 - X =
          (a : ℂ) + (b : ℂ) * omega n 1 := by
        rw [hX_eq]; push_cast; ring
      have hsq : ‖(a : ℂ) + (b : ℂ) * omega n 1‖ ^ 2 = 1 := by
        rw [← hZX_eq, hXZ]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, omega_one_re, omega_one_im, zero_mul, sub_zero,
        add_zero, zero_add] at hsq
      have hsc := Real.sin_sq_add_cos_sq (theta n)
      have hab_eq : a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (theta n) = 1 := by nlinarith
      have h1c : 1 - Real.cos (theta n) ≥ 0 := by linarith [Real.cos_le_one (theta n)]
      have h4ab : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have h1pc : 1 + Real.cos (theta n) = 2 * (Real.cos (phi n)) ^ 2 := by
        rw [theta_eq_two_phi, Real.cos_two_mul]; ring
      have hle : (a + b) ^ 2 * (Real.cos (phi n)) ^ 2 ≤ 1 := by
        have h1 : (a + b) ^ 2 - 2 * a * b * (1 - Real.cos (theta n)) = 1 := by linarith
        nlinarith
      have hprod : (a + b) * Real.cos (phi n) ≤ 1 := by
        have h0 : 0 ≤ (a + b) * Real.cos (phi n) := mul_nonneg (by linarith) hcos_pos.le
        nlinarith
      exact (le_div_iff₀ hcos_pos).mpr hprod
  · -- Case 2: Y - X = omega n 1 * (Z - X) -> contradiction with insidePolygon
    exfalso
    have hX_mul : (omega n 1 - 1) * X =
        (omega n 1 - 1) * (1 + (a : ℂ) * starRingEnd ℂ (omega n 1) + (b : ℂ) * omega n 1) := by
      have h1 : omega n 1 * ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) -
          ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1)) =
          (omega n 1 - 1) * (1 + (a : ℂ) * starRingEnd ℂ (omega n 1) + (b : ℂ) * omega n 1) := by
        calc omega n 1 * ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) -
              ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1))
            = omega n 1 * (1 - (b : ℂ)) + (b : ℂ) * omega n 1 ^ 2 - (1 - (a : ℂ)) -
              (a : ℂ) * starRingEnd ℂ (omega n 1) := by ring
          _ = omega n 1 * (1 - (b : ℂ)) + (b : ℂ) * omega n 1 ^ 2 - (1 - (a : ℂ)) -
              (a : ℂ) * starRingEnd ℂ (omega n 1) +
              (a : ℂ) * (omega n 1 * starRingEnd ℂ (omega n 1) - 1) := by
            rw [omega_mul_conj_omega, sub_self, mul_zero, add_zero]
          _ = (omega n 1 - 1) * (1 + (a : ℂ) * starRingEnd ℂ (omega n 1) + (b : ℂ) * omega n 1) := by
            ring
      calc (omega n 1 - 1) * X
          = omega n 1 * ((1 - (b : ℂ)) + (b : ℂ) * omega n 1) -
              ((1 - (a : ℂ)) + (a : ℂ) * starRingEnd ℂ (omega n 1)) := by linear_combination hrot
        _ = (omega n 1 - 1) * (1 + (a : ℂ) * starRingEnd ℂ (omega n 1) + (b : ℂ) * omega n 1) := h1
    have hX_eq : X = 1 + (a : ℂ) * starRingEnd ℂ (omega n 1) + (b : ℂ) * omega n 1 :=
      mul_left_cancel₀ homega1_ne hX_mul
    have hX_re : X.re = 1 + (a + b) * Real.cos (theta n) := by
      rw [hX_eq]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, omega_one_re, zero_mul, sub_zero]
      ring
    have hX_lt : X.re < 1 := insidePolygon_re_lt_one hn hX
    nlinarith

private lemma locus_subset_answerSet {n : ℕ} (hn : 5 ≤ n) :
    locus n 0 1 ⊆ answerSet n 0 1 := by
  have hn0 : n ≠ 0 := by omega
  intro X ⟨Y, Z, hY, hZ, hX, hXY, hXZ, hYZ⟩
  have hYZ' : ‖Z - Y‖ = 2 * Real.sin (phi n) := by
    simpa [distance, sideLength, phi] using hYZ
  rcases boundary_pair_adjacent hn hY hZ hYZ' with ⟨m, hm⟩
  let r : ℕ := n - m.val
  let X' : Plane := omega n r * X
  let Y' : Plane := omega n r * Y
  let Z' : Plane := omega n r * Z
  have hmr : (m.val + r) % n = 0 := by
    have hm_lt := m.isLt
    have hsum : m.val + r = n := by simp only [r]; omega
    rw [hsum, Nat.mod_self]
  have hmPrev_r : ((⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val + r) % n = n - 1 := by
    simp only [r]
    have hm_lt := m.isLt
    rw [Nat.mod_add_mod, show m.val + (n - 1) + (n - m.val) = (n - 1) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  have hm_eq : (⟨(m.val + r) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
    Fin.ext hmr
  have hmPrev_eq : (⟨((⟨(m.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n).val + r) % n,
      Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :=
    Fin.ext hmPrev_r
  have hX' : insidePolygon n 0 1 X' := (insidePolygon_omega_mul hn0 r X).mpr hX
  have hXY' : ‖Y' - X'‖ = 1 := by
    simpa [distance, Y', X'] using (distance_omega_mul n r X Y).trans hXY
  have hXZ' : ‖Z' - X'‖ = 1 := by
    simpa [distance, Z', X'] using (distance_omega_mul n r X Z).trans hXZ
  have hYZ'' : ‖Z' - Y'‖ = 2 * Real.sin (phi n) := by
    simpa [distance, Z', Y'] using (distance_omega_mul n r Y Z).trans hYZ'
  have hX'_aligned : ∃ s : ℝ, 1 ≤ s ∧ s ≤ 1 / Real.cos (phi n) ∧ X' = ((1 - s : ℝ) : ℂ) := by
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hY'' : onSide n ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ Y' := by
        rw [← hmPrev_eq]; exact (onSide_omega_mul hn0 r _ Y).mpr h1
      have hZ'' : onSide n ⟨0, by omega⟩ Z' := by
        rw [← hm_eq]; exact (onSide_omega_mul hn0 r _ Z).mpr h2
      exact locus_subset_answerSet_aligned hn hY'' hZ'' hX' hXY' hXZ' hYZ''
    · have hZ'' : onSide n ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ Z' := by
        rw [← hmPrev_eq]; exact (onSide_omega_mul hn0 r _ Z).mpr h1
      have hY'' : onSide n ⟨0, by omega⟩ Y' := by
        rw [← hm_eq]; exact (onSide_omega_mul hn0 r _ Y).mpr h2
      have hZY'' : ‖Y' - Z'‖ = 2 * Real.sin (phi n) := by
        rw [norm_sub_rev]; exact hYZ''
      exact locus_subset_answerSet_aligned hn hZ'' hY'' hX' hXZ' hXY' hZY''
  rcases hX'_aligned with ⟨s, hs1, hs2, hX'_eq⟩
  have hcos_pos : 0 < Real.cos (phi n) := cos_phi_pos hn
  have hsec_gt : 0 < 1 / Real.cos (phi n) - 1 := by
    have hcos_lt : Real.cos (phi n) < 1 := by
      have hsc := Real.sin_sq_add_cos_sq (phi n)
      have hsin_pos : 0 < Real.sin (phi n) := sin_phi_pos hn
      nlinarith [Real.cos_le_one (phi n)]
    rw [sub_pos, one_lt_div hcos_pos]
    exact hcos_lt
  let t : ℝ := (s - 1) / (1 / Real.cos (phi n) - 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hsec_gt.le
  have ht1 : t ≤ 1 := (div_le_one hsec_gt).mpr (by linarith)
  refine ⟨m, t, ht0, ht1, ?_⟩
  have hm_mul : omega n m.val * omega n r = 1 := by
    rw [← omega_add, show m.val + r = n by simp only [r]; omega, omega_n hn0]
  calc X = omega n m.val * X' := by
        simp only [X', ← mul_assoc, hm_mul, one_mul]
    _ = omega n m.val * ((1 - s : ℝ) : ℂ) := by rw [hX'_eq]
    _ = 0 + (t : ℂ) * (farPoint n 0 1 m - 0) := by
        rw [zero_add, sub_zero, farPoint_zero_one]
        have hts : t * (1 / Real.cos (phi n) - 1) = s - 1 := by
          simp only [t]
          exact div_mul_cancel₀ _ hsec_gt.ne'
        have h1s : (1 - s : ℝ) = -(t * (1 / Real.cos (phi n) - 1)) := by linarith
        rw [h1s]
        push_cast
        ring

/-- Complete verified proof of IMO 1986 Problem 4. -/
public theorem imo_1986_p4 : statement := by
  intro n hn O R hR
  apply eq_of_zero_one O hR
  exact Set.Subset.antisymm (locus_subset_answerSet hn) (answerSet_subset_locus hn)

end Imo1986P4
