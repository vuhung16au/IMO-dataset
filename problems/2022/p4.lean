/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO2022/P4.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO2022P4` -> `Imo2022P4`; `public theorem main`
-> `public theorem imo_2022_p4`; this provenance header added.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace Imo2022P4

/-- Points of the Euclidean plane, in coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `X, Y, Z` are in counterclockwise order (strictly). -/
@[expose] public def orient (X Y Z : Plane) : Prop :=
  0 < cross (Y - X) (Z - X)

/-- The five points `A, B, C, D, E` form the vertices of a strictly convex
pentagon in counterclockwise order. For each directed edge, the other three
vertices lie strictly on its left. -/
@[expose] public def ccwConvex (A B C D E : Plane) : Prop :=
  orient A B C ∧ orient A B D ∧ orient A B E ∧
  orient B C D ∧ orient B C E ∧ orient B C A ∧
  orient C D E ∧ orient C D A ∧ orient C D B ∧
  orient D E A ∧ orient D E B ∧ orient D E C ∧
  orient E A B ∧ orient E A C ∧ orient E A D

/-- `ABCDE` is a strictly convex pentagon, in one of the two cyclic
orientations. -/
@[expose] public def convexPentagon (A B C D E : Plane) : Prop :=
  ccwConvex A B C D E ∨ ccwConvex A E D C B

/-- Strict inside condition for a counterclockwise convex pentagon: a point
lies strictly on the left of every directed edge. -/
@[expose] public def insideCCW (T A B C D E : Plane) : Prop :=
  orient A B T ∧ orient B C T ∧ orient C D T ∧
  orient D E T ∧ orient E A T

/-- `T` lies strictly inside the convex pentagon `ABCDE`. -/
@[expose] public def strictlyInsidePentagon (T A B C D E : Plane) : Prop :=
  (ccwConvex A B C D E ∧ insideCCW T A B C D E) ∨
  (ccwConvex A E D C B ∧ insideCCW T A E D C B)

/-- `Z` lies on the line through `X` and `Y`. -/
@[expose] public def onLine (X Y Z : Plane) : Prop :=
  ∃ t : ℝ, Z = X + t • (Y - X)

/-- `Y` lies strictly between `X` and `Z` on their line. -/
@[expose] public def strictBetween (X Y Z : Plane) : Prop :=
  X ≠ Z ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Y = (1 - t) • X + t • Z

/-- The unoriented angle at `P` between `PQ` and `PR`, i.e. the angle written
`∠QPR` in the official notation. -/
@[expose] public noncomputable def angleAt (P Q R : Plane) : ℝ :=
  InnerProductGeometry.angle (Q - P) (R - P)

/-- The four points `P, S, Q, R` lie on a common circle. -/
@[expose] public noncomputable def concyclic (P S Q R : Plane) : Prop :=
  ∃ O : Plane,
    dist O P = dist O S ∧ dist O S = dist O Q ∧ dist O Q = dist O R

/-- Complete statement of IMO 2022 Problem 4.

The geometry is encoded in the Euclidean plane `ℝ²`. A convex pentagon is
encoded by strict leftness of every other vertex with respect to each
directed edge, in one of the two cyclic orientations. Strict interior is
encoded by strict leftness with respect to all five edges. The hypotheses
`BC = DE`, `TB = TD`, `TC = TE` are distance equalities, and
`∠ABT = ∠TEA` is the equality of the two unoriented angles. The line
incidences define `P, Q, R, S`; the order conditions are encoded by strict
betweenness `P, B, A, Q` and `R, E, A, S`. The conclusion is that
`P, S, Q, R` are equidistant from a single point. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D E T P Q R S : Plane,
    convexPentagon A B C D E →
    dist B C = dist D E →
    strictlyInsidePentagon T A B C D E →
    dist T B = dist T D →
    dist T C = dist T E →
    angleAt B A T = angleAt E T A →
    onLine A B P →
    onLine C D P →
    onLine A B Q →
    onLine C T Q →
    onLine A E R →
    onLine C D R →
    onLine A E S →
    onLine D T S →
    (strictBetween P B A ∧ strictBetween B A Q) →
    (strictBetween R E A ∧ strictBetween E A S) →
    concyclic P S Q R

/-! ### Reflection symmetry (reducing CW orientation to CCW orientation) -/

private def reflect (p : Plane) : Plane :=
  WithLp.toLp 2 ![p 0, -p 1]

private lemma reflect_apply (p : Plane) :
    (reflect p) 0 = p 0 ∧ (reflect p) 1 = -p 1 :=
  ⟨rfl, rfl⟩

private lemma reflect_sub (p q : Plane) :
    reflect (p - q) = reflect p - reflect q := by
  ext i
  fin_cases i
  · simp [reflect]
  · simp [reflect]; ring

private lemma reflect_add (p q : Plane) :
    reflect (p + q) = reflect p + reflect q := by
  ext i
  fin_cases i
  · simp [reflect]
  · simp [reflect]; ring

private lemma reflect_smul (r : ℝ) (p : Plane) :
    reflect (r • p) = r • reflect p := by
  ext i
  fin_cases i <;> simp [reflect]

private lemma reflect_involutive (p : Plane) : reflect (reflect p) = p := by
  ext i
  fin_cases i <;> simp [reflect]

private lemma dist_reflect (p q : Plane) :
    dist (reflect p) (reflect q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, ← reflect_sub, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two, reflect, Real.norm_eq_abs]
  ring

private lemma inner_reflect (p q : Plane) :
    inner ℝ (reflect p) (reflect q) = inner ℝ p q := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two, reflect]

private lemma norm_reflect (p : Plane) : ‖reflect p‖ = ‖p‖ := by
  rw [← dist_zero_right, ← dist_zero_right]
  have h0 : (0 : Plane) = reflect 0 := by
    ext i
    fin_cases i <;> simp [reflect]
  conv_lhs => rw [h0]
  exact dist_reflect p 0

private lemma angleAt_reflect (P Q R : Plane) :
    angleAt (reflect P) (reflect Q) (reflect R) = angleAt P Q R := by
  unfold angleAt
  rw [← reflect_sub, ← reflect_sub]
  apply Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    inner_reflect, norm_reflect, norm_reflect]

private lemma onLine_reflect {X Y Z : Plane} (h : onLine X Y Z) :
    onLine (reflect X) (reflect Y) (reflect Z) := by
  rcases h with ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  rw [reflect_add, reflect_smul, reflect_sub]

private lemma strictBetween_reflect {X Y Z : Plane} (h : strictBetween X Y Z) :
    strictBetween (reflect X) (reflect Y) (reflect Z) := by
  rcases h with ⟨hne, t, ht0, ht1, rfl⟩
  refine ⟨?_, t, ht0, ht1, ?_⟩
  · intro heq
    apply hne
    calc
      X = reflect (reflect X) := (reflect_involutive X).symm
      _ = reflect (reflect Z) := by rw [heq]
      _ = Z := reflect_involutive Z
  · rw [reflect_add, reflect_smul, reflect_smul]

private lemma concyclic_reflect {P S Q R : Plane}
    (h : concyclic (reflect P) (reflect S) (reflect Q) (reflect R)) :
    concyclic P S Q R := by
  rcases h with ⟨O, h1, h2, h3⟩
  refine ⟨reflect O, ?_, ?_, ?_⟩
  · calc
      dist (reflect O) P = dist (reflect (reflect O)) (reflect P) :=
        (dist_reflect _ _).symm
      _ = dist O (reflect P) := by rw [reflect_involutive]
      _ = dist O (reflect S) := h1
      _ = dist (reflect O) S := by
        rw [← dist_reflect (reflect O) S, reflect_involutive]
  · calc
      dist (reflect O) S = dist (reflect (reflect O)) (reflect S) :=
        (dist_reflect _ _).symm
      _ = dist O (reflect S) := by rw [reflect_involutive]
      _ = dist O (reflect Q) := h2
      _ = dist (reflect O) Q := by
        rw [← dist_reflect (reflect O) Q, reflect_involutive]
  · calc
      dist (reflect O) Q = dist (reflect (reflect O)) (reflect Q) :=
        (dist_reflect _ _).symm
      _ = dist O (reflect Q) := by rw [reflect_involutive]
      _ = dist O (reflect R) := h3
      _ = dist (reflect O) R := by
        rw [← dist_reflect (reflect O) R, reflect_involutive]

private lemma cross_reflect (u v : Plane) :
    cross (reflect u) (reflect v) = -cross u v := by
  simp [cross, reflect]
  ring

private lemma orient_reflect_iff (X Y Z : Plane) :
    orient (reflect X) (reflect Y) (reflect Z) ↔ orient Z Y X := by
  unfold orient
  rw [← reflect_sub, ← reflect_sub, cross_reflect]
  have h : cross (Y - Z) (X - Z) = -cross (Y - X) (Z - X) := by
    simp [cross]
    ring
  rw [h]

private lemma orient_cyc {X Y Z : Plane} (h : orient X Y Z) : orient Y Z X := by
  unfold orient at h ⊢
  have h1 : cross (Z - Y) (X - Y) = cross (Y - X) (Z - X) := by
    simp [cross]
    ring
  linarith

private lemma ccwConvex_reflect {A B C D E : Plane} (h : ccwConvex A E D C B) :
    ccwConvex (reflect A) (reflect B) (reflect C) (reflect D) (reflect E) := by
  rcases h with ⟨hAED, hAEC, hAEB, hEDC, hEDB, hEDA, hDCB, hDCA, hDCE,
    hCBA, hCBE, hCBD, hBAE, hBAD, hBAC⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [orient_reflect_iff]
  · exact hCBA
  · exact orient_cyc (orient_cyc hBAD)
  · exact orient_cyc (orient_cyc hBAE)
  · exact hDCB
  · exact orient_cyc (orient_cyc hCBE)
  · exact orient_cyc hBAC
  · exact hEDC
  · exact orient_cyc (orient_cyc hDCA)
  · exact orient_cyc hCBD
  · exact hAED
  · exact orient_cyc (orient_cyc hEDB)
  · exact orient_cyc hDCE
  · exact orient_cyc (orient_cyc hAEB)
  · exact orient_cyc (orient_cyc hAEC)
  · exact orient_cyc hEDA

private lemma insideCCW_reflect {T A B C D E : Plane} (h : insideCCW T A E D C B) :
    insideCCW (reflect T) (reflect A) (reflect B) (reflect C) (reflect D) (reflect E) := by
  rcases h with ⟨hAET, hEDT, hDCT, hCBT, hBAT⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [orient_reflect_iff]
  · exact orient_cyc (orient_cyc hBAT)
  · exact orient_cyc (orient_cyc hCBT)
  · exact orient_cyc (orient_cyc hDCT)
  · exact orient_cyc (orient_cyc hEDT)
  · exact orient_cyc (orient_cyc hAET)

/-! ### Complex-coordinate bridge -/

private def toC (p : Plane) : ℂ := ⟨p 0, p 1⟩

private def fromC (z : ℂ) : Plane := WithLp.toLp 2 ![z.re, z.im]

private lemma toC_fromC (z : ℂ) : toC (fromC z) = z := by
  apply Complex.ext <;> simp [toC, fromC]

private lemma fromC_toC (p : Plane) : fromC (toC p) = p := by
  ext i
  fin_cases i <;> simp [toC, fromC]

private lemma toC_sub (p q : Plane) : toC (p - q) = toC p - toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_add (p q : Plane) : toC (p + q) = toC p + toC q := by
  apply Complex.ext <;> simp [toC]

private lemma toC_smul (r : ℝ) (p : Plane) : toC (r • p) = (r : ℂ) * toC p := by
  apply Complex.ext <;> simp [toC]

private lemma dist_sq_eq_normSq (p q : Plane) :
    dist p q ^ 2 = (toC (p - q)).normSq := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, toC, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

private lemma cross_eq_im (u v : Plane) :
    cross u v = (starRingEnd ℂ (toC u) * toC v).im := by
  simp [cross, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma cos_angle_eq_toC (x y : Plane) :
    Real.cos (InnerProductGeometry.angle x y) =
      (starRingEnd ℂ (toC x) * toC y).re /
        (Real.sqrt (toC x).normSq * Real.sqrt (toC y).normSq) := by
  rw [InnerProductGeometry.cos_angle]
  have hx : ‖x‖ = Real.sqrt (toC x).normSq := by
    rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, toC, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hy : ‖y‖ = Real.sqrt (toC y).normSq := by
    rw [← Real.sqrt_sq (norm_nonneg y), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, toC, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
    ring_nf
  have hxy : inner ℝ x y = (starRingEnd ℂ (toC x) * toC y).re := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, toC, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hx, hy, hxy]

private lemma concyclic_of_cross_ratio {p q r s : Plane}
    (hnoncol : cross (q - p) (r - p) ≠ 0)
    (him : ((toC (p - r) * toC (q - s)) *
      starRingEnd ℂ (toC (p - q) * toC (r - s))).im = 0) :
    concyclic p s q r := by
  set u : ℂ := toC (r - p)
  set v : ℂ := toC (q - p)
  set x : ℂ := toC (s - p)
  have huv_ne : (starRingEnd ℂ u * v).im ≠ 0 := by
    rw [← cross_eq_im (r - p) (q - p)]
    intro h
    apply hnoncol
    have : cross (q - p) (r - p) = -cross (r - p) (q - p) := by
      simp [cross]
      ring
    linarith
  set D : ℝ := 2 * (starRingEnd ℂ u * v).im
  have hD : D ≠ 0 := mul_ne_zero two_ne_zero huv_ne
  set w : ℂ :=
    ((v.normSq : ℂ) * (Complex.I * u) - (u.normSq : ℂ) * (Complex.I * v)) / (D : ℂ)
  set O : Plane := fromC (toC p + w)
  have hOw : ∀ Y : Plane, toC (Y - O) = toC (Y - p) - w := by
    intro Y
    rw [toC_sub, toC_sub, toC_fromC]
    ring
  have h_sub : ∀ y : ℂ,
      (y - w).normSq - w.normSq = y.normSq - 2 * (starRingEnd ℂ w * y).re := by
    intro y
    simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h_mul_D : ∀ y : ℂ,
      D * (starRingEnd ℂ w * y).re =
        v.normSq * (starRingEnd ℂ u * y).im - u.normSq * (starRingEnd ℂ v * y).im := by
    intro y
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
    have hw : (D : ℂ) * w =
        (v.normSq : ℂ) * (Complex.I * u) - (u.normSq : ℂ) * (Complex.I * v) := by
      dsimp [w]
      field_simp [hD_c]
    have hre : D * (starRingEnd ℂ w * y).re =
        (starRingEnd ℂ ((D : ℂ) * w) * y).re := by
      rw [map_mul, Complex.conj_ofReal]
      simp [Complex.mul_re]
      ring
    rw [hre, hw]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hu : (u - w).normSq = w.normSq := by
    rw [← sub_eq_zero, h_sub u]
    apply mul_left_cancel₀ hD
    rw [mul_zero, mul_sub, mul_left_comm, h_mul_D u]
    have huu : (starRingEnd ℂ u * u).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hvu : (starRingEnd ℂ v * u).im = -(starRingEnd ℂ u * v).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [huu, hvu]
    dsimp [D]
    ring
  have hv : (v - w).normSq = w.normSq := by
    rw [← sub_eq_zero, h_sub v]
    apply mul_left_cancel₀ hD
    rw [mul_zero, mul_sub, mul_left_comm, h_mul_D v]
    have hvv : (starRingEnd ℂ v * v).im = 0 := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    rw [hvv]
    dsimp [D]
    ring
  have hx : (x - w).normSq = w.normSq := by
    rw [← sub_eq_zero, h_sub x]
    apply mul_left_cancel₀ hD
    rw [mul_zero, mul_sub, mul_left_comm, h_mul_D x]
    have hpr : toC (p - r) = -u := by rw [toC_sub]; dsimp [u]; rw [toC_sub]; ring
    have hqs : toC (q - s) = v - x := by rw [toC_sub]; dsimp [v, x]; rw [toC_sub, toC_sub]; ring
    have hpq : toC (p - q) = -v := by rw [toC_sub]; dsimp [v]; rw [toC_sub]; ring
    have hrs : toC (r - s) = u - x := by rw [toC_sub]; dsimp [u, x]; rw [toC_sub, toC_sub]; ring
    rw [hpr, hqs, hpq, hrs] at him
    have hid :
        D * x.normSq - 2 * (v.normSq * (starRingEnd ℂ u * x).im -
          u.normSq * (starRingEnd ℂ v * x).im) =
          -2 * (((-u) * (v - x)) * starRingEnd ℂ ((-v) * (u - x))).im := by
      dsimp [D]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hp_sq : dist O p ^ 2 = w.normSq := by
    rw [dist_comm, dist_sq_eq_normSq, hOw p, show p - p = 0 from sub_self p,
      show toC 0 = 0 from Complex.ext rfl rfl, zero_sub, Complex.normSq_neg]
  have hs_sq : dist O s ^ 2 = w.normSq := by
    rw [dist_comm, dist_sq_eq_normSq, hOw s]
    exact hx
  have hq_sq : dist O q ^ 2 = w.normSq := by
    rw [dist_comm, dist_sq_eq_normSq, hOw q]
    exact hv
  have hr_sq : dist O r ^ 2 = w.normSq := by
    rw [dist_comm, dist_sq_eq_normSq, hOw r]
    exact hu
  refine ⟨O, ?_, ?_, ?_⟩
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hp_sq.trans hs_sq.symm)
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hs_sq.trans hq_sq.symm)
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hq_sq.trans hr_sq.symm)

/-! ### Helper lemmas for collinearity and strict betweenness -/

private lemma strictBetween_ray_opp {X Y Z : Plane} (h : strictBetween X Y Z) :
    ∃ k : ℝ, 0 < k ∧ X - Y = k • (Y - Z) := by
  rcases h with ⟨_, t, ht0, ht1, rfl⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨t / (1 - t), div_pos ht0 h1t, ?_⟩
  ext i
  simp
  field_simp [h1t.ne']
  ring

private lemma strictBetween_ray_fwd {X Y Z : Plane} (h : strictBetween X Y Z) :
    ∃ k : ℝ, 1 < k ∧ Z - X = k • (Y - X) := by
  rcases h with ⟨_, t, ht0, ht1, rfl⟩
  refine ⟨1 / t, one_lt_one_div ht0 ht1, ?_⟩
  ext i
  simp
  field_simp [ht0.ne']
  ring

private lemma normSq_pos_of_im_ne {u v : ℂ} (h : (starRingEnd ℂ u * v).im ≠ 0) :
    0 < u.normSq ∧ 0 < v.normSq := by
  constructor
  · by_contra hle
    have h0 : u = 0 := by
      rw [← Complex.normSq_eq_zero]
      exact le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg u)
    apply h
    simp [h0]
  · by_contra hle
    have h0 : v = 0 := by
      rw [← Complex.normSq_eq_zero]
      exact le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg v)
    apply h
    simp [h0]

private lemma main_ccw
    (A B C D E T P Q R S : Plane)
    (hconv : ccwConvex A B C D E)
    (hBC : dist B C = dist D E)
    (hins : insideCCW T A B C D E)
    (hTBD : dist T B = dist T D)
    (hTCE : dist T C = dist T E)
    (hang : angleAt B A T = angleAt E T A)
    (hCDP : onLine C D P)
    (hCTQ : onLine C T Q)
    (hCDR : onLine C D R)
    (hDTS : onLine D T S)
    (hPBQ : strictBetween P B A ∧ strictBetween B A Q)
    (hRES : strictBetween R E A ∧ strictBetween E A S) :
    concyclic P S Q R := by
  set a : ℂ := toC (A - T)
  set b : ℂ := toC (B - T)
  set c : ℂ := toC (C - T)
  set d : ℂ := toC (D - T)
  set e : ℂ := toC (E - T)
  set p : ℂ := toC (P - T)
  set q : ℂ := toC (Q - T)
  set r : ℂ := toC (R - T)
  set s : ℂ := toC (S - T)
  -- Orientations from T strictly inside ABCDE
  rcases hins with ⟨hABT, hBCT, hCDT, hDET, hEAT⟩
  have him_ab : 0 < (starRingEnd ℂ a * b).im := by
    unfold orient at hABT
    have h : cross (B - A) (T - A) = (starRingEnd ℂ a * b).im := by
      simp [cross, a, b, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [hABT]
  have him_bc : 0 < (starRingEnd ℂ b * c).im := by
    unfold orient at hBCT
    have h : cross (C - B) (T - B) = (starRingEnd ℂ b * c).im := by
      simp [cross, b, c, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [hBCT]
  have him_de : 0 < (starRingEnd ℂ d * e).im := by
    unfold orient at hDET
    have h : cross (E - D) (T - D) = (starRingEnd ℂ d * e).im := by
      simp [cross, d, e, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [hDET]
  have him_ea : 0 < (starRingEnd ℂ e * a).im := by
    unfold orient at hEAT
    have h : cross (A - E) (T - E) = (starRingEnd ℂ e * a).im := by
      simp [cross, e, a, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    linarith [hEAT]
  have ha_pos : 0 < a.normSq := (normSq_pos_of_im_ne him_ab.ne').1
  have hb_pos : 0 < b.normSq := (normSq_pos_of_im_ne him_ab.ne').2
  have hc_pos : 0 < c.normSq := (normSq_pos_of_im_ne him_bc.ne').2
  have hd_pos : 0 < d.normSq := (normSq_pos_of_im_ne him_de.ne').1
  have he_pos : 0 < e.normSq := (normSq_pos_of_im_ne him_de.ne').2
  have hb_ne : b ≠ 0 := Complex.normSq_pos.mp hb_pos
  have hc_ne : c ≠ 0 := Complex.normSq_pos.mp hc_pos
  have hd_ne : d ≠ 0 := Complex.normSq_pos.mp hd_pos
  have he_ne : e ≠ 0 := Complex.normSq_pos.mp he_pos
  -- Step 1: Congruent triangles TBC and TDE give star b * c = star d * e and c / b = e / d
  have hbd_sq : b.normSq = d.normSq := by
    have h := congrArg (· ^ 2) hTBD
    rw [dist_sq_eq_normSq, dist_sq_eq_normSq] at h
    have htb : toC (T - B) = -b := by rw [toC_sub]; dsimp [b]; rw [toC_sub]; ring
    have htd : toC (T - D) = -d := by rw [toC_sub]; dsimp [d]; rw [toC_sub]; ring
    rw [htb, htd, Complex.normSq_neg, Complex.normSq_neg] at h
    exact h
  have hce_sq : c.normSq = e.normSq := by
    have h := congrArg (· ^ 2) hTCE
    rw [dist_sq_eq_normSq, dist_sq_eq_normSq] at h
    have htc : toC (T - C) = -c := by rw [toC_sub]; dsimp [c]; rw [toC_sub]; ring
    have hte : toC (T - E) = -e := by rw [toC_sub]; dsimp [e]; rw [toC_sub]; ring
    rw [htc, hte, Complex.normSq_neg, Complex.normSq_neg] at h
    exact h
  have hBCDE_sq : (c - b).normSq = (e - d).normSq := by
    have h := congrArg (· ^ 2) hBC
    rw [dist_sq_eq_normSq, dist_sq_eq_normSq] at h
    have hcb : toC (B - C) = -(c - b) := by rw [toC_sub]; dsimp [b, c]; rw [toC_sub, toC_sub]; ring
    have hed : toC (D - E) = -(e - d) := by rw [toC_sub]; dsimp [d, e]; rw [toC_sub, toC_sub]; ring
    rw [hcb, hed, Complex.normSq_neg, Complex.normSq_neg] at h
    exact h
  have hre_bc_de : (starRingEnd ℂ b * c).re = (starRingEnd ℂ d * e).re := by
    have h1 : (c - b).normSq = c.normSq + b.normSq - 2 * (starRingEnd ℂ b * c).re := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have h2 : (e - d).normSq = e.normSq + d.normSq - 2 * (starRingEnd ℂ d * e).re := by
      simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have him_bc_de : (starRingEnd ℂ b * c).im = (starRingEnd ℂ d * e).im := by
    have h1 : (starRingEnd ℂ b * c).re ^ 2 + (starRingEnd ℂ b * c).im ^ 2 = b.normSq * c.normSq := by
      calc
        (starRingEnd ℂ b * c).re ^ 2 + (starRingEnd ℂ b * c).im ^ 2
            = (starRingEnd ℂ b * c).normSq := by simp [Complex.normSq_apply]; ring
        _ = b.normSq * c.normSq := by rw [Complex.normSq_mul, Complex.normSq_conj]
    have h2 : (starRingEnd ℂ d * e).re ^ 2 + (starRingEnd ℂ d * e).im ^ 2 = d.normSq * e.normSq := by
      calc
        (starRingEnd ℂ d * e).re ^ 2 + (starRingEnd ℂ d * e).im ^ 2
            = (starRingEnd ℂ d * e).normSq := by simp [Complex.normSq_apply]; ring
        _ = d.normSq * e.normSq := by rw [Complex.normSq_mul, Complex.normSq_conj]
    have hre_sq : (starRingEnd ℂ b * c).re ^ 2 = (starRingEnd ℂ d * e).re ^ 2 := by
      rw [hre_bc_de]
    have hnorm_eq : b.normSq * c.normSq = d.normSq * e.normSq := by
      rw [hbd_sq, hce_sq]
    have hsq : (starRingEnd ℂ b * c).im ^ 2 = (starRingEnd ℂ d * e).im ^ 2 := by
      linarith
    exact (sq_eq_sq₀ him_bc.le him_de.le).mp hsq
  have hstar_bc_de : starRingEnd ℂ b * c = starRingEnd ℂ d * e :=
    Complex.ext hre_bc_de him_bc_de
  have h_cd_be : c * d = b * e := by
    have hmul : (starRingEnd ℂ b * b) * (c * d) = (starRingEnd ℂ b * b) * (b * e) := by
      calc
        (starRingEnd ℂ b * b) * (c * d) = b * d * (starRingEnd ℂ b * c) := by ring
        _ = b * d * (starRingEnd ℂ d * e) := by rw [hstar_bc_de]
        _ = (d * starRingEnd ℂ d) * (b * e) := by ring
        _ = (d.normSq : ℂ) * (b * e) := by rw [Complex.mul_conj]
        _ = (b.normSq : ℂ) * (b * e) := by rw [hbd_sq]
        _ = (b * starRingEnd ℂ b) * (b * e) := by rw [Complex.mul_conj]
        _ = (starRingEnd ℂ b * b) * (b * e) := by ring
    have hbb : starRingEnd ℂ b * b ≠ 0 := by
      rw [mul_comm, Complex.mul_conj]
      exact Complex.ofReal_ne_zero.mpr hb_pos.ne'
    exact mul_left_cancel₀ hbb hmul
  -- Step 2: Angle condition ∠ABT = ∠TEA
  have hba_pos : 0 < (b - a).normSq := by
    have h : (starRingEnd ℂ (b - a) * b).im = -(starRingEnd ℂ a * b).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    exact (normSq_pos_of_im_ne (by linarith)).1
  have hea_pos : 0 < (e - a).normSq := by
    have h : (starRingEnd ℂ e * (e - a)).im = -(starRingEnd ℂ e * a).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    exact (normSq_pos_of_im_ne (by linarith)).2
  have h_ang_ratio :
      (starRingEnd ℂ (b - a) * b).re / (Real.sqrt (b - a).normSq * Real.sqrt b.normSq) =
        (starRingEnd ℂ e * (e - a)).re / (Real.sqrt e.normSq * Real.sqrt (e - a).normSq) := by
    have hcos := congrArg Real.cos hang
    unfold angleAt at hcos
    rw [cos_angle_eq_toC, cos_angle_eq_toC] at hcos
    have h1 : toC (A - B) = -(b - a) := by
      rw [toC_sub]; dsimp [a, b]; rw [toC_sub, toC_sub]; ring
    have h2 : toC (T - B) = -b := by
      rw [toC_sub]; dsimp [b]; rw [toC_sub]; ring
    have h3 : toC (T - E) = -e := by
      rw [toC_sub]; dsimp [e]; rw [toC_sub]; ring
    have h4 : toC (A - E) = -(e - a) := by
      rw [toC_sub]; dsimp [a, e]; rw [toC_sub, toC_sub]; ring
    rw [h1, h2, h3, h4, Complex.normSq_neg, Complex.normSq_neg, Complex.normSq_neg,
      Complex.normSq_neg] at hcos
    have hre1 : (starRingEnd ℂ (-(b - a)) * (-b)).re = (starRingEnd ℂ (b - a) * b).re := by
      simp; ring
    have hre2 : (starRingEnd ℂ (-e) * (-(e - a))).re = (starRingEnd ℂ e * (e - a)).re := by
      simp; ring
    rw [hre1, hre2] at hcos
    exact hcos
  have him_ang1 : (starRingEnd ℂ (b - a) * b).im < 0 := by
    have h : (starRingEnd ℂ (b - a) * b).im = -(starRingEnd ℂ a * b).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have him_ang2 : (starRingEnd ℂ e * (e - a)).im < 0 := by
    have h : (starRingEnd ℂ e * (e - a)).im = -(starRingEnd ℂ e * a).im := by
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    linarith
  have h_ang_im_ratio :
      (starRingEnd ℂ (b - a) * b).im / (Real.sqrt (b - a).normSq * Real.sqrt b.normSq) =
        (starRingEnd ℂ e * (e - a)).im / (Real.sqrt e.normSq * Real.sqrt (e - a).normSq) := by
    set d1 := Real.sqrt (b - a).normSq * Real.sqrt b.normSq
    set d2 := Real.sqrt e.normSq * Real.sqrt (e - a).normSq
    have hd1_pos : 0 < d1 := mul_pos (Real.sqrt_pos.mpr hba_pos) (Real.sqrt_pos.mpr hb_pos)
    have hd2_pos : 0 < d2 := mul_pos (Real.sqrt_pos.mpr he_pos) (Real.sqrt_pos.mpr hea_pos)
    have hd1_sq : d1 ^ 2 = (b - a).normSq * b.normSq := by
      dsimp [d1]
      rw [mul_pow, Real.sq_sqrt hba_pos.le, Real.sq_sqrt hb_pos.le]
    have hd2_sq : d2 ^ 2 = e.normSq * (e - a).normSq := by
      dsimp [d2]
      rw [mul_pow, Real.sq_sqrt he_pos.le, Real.sq_sqrt hea_pos.le]
    have hnorm1 : (starRingEnd ℂ (b - a) * b).re ^ 2 + (starRingEnd ℂ (b - a) * b).im ^ 2 = d1 ^ 2 := by
      calc
        (starRingEnd ℂ (b - a) * b).re ^ 2 + (starRingEnd ℂ (b - a) * b).im ^ 2
            = (starRingEnd ℂ (b - a) * b).normSq := by simp [Complex.normSq_apply]; ring
        _ = (b - a).normSq * b.normSq := by rw [Complex.normSq_mul, Complex.normSq_conj]
        _ = d1 ^ 2 := hd1_sq.symm
    have hnorm2 : (starRingEnd ℂ e * (e - a)).re ^ 2 + (starRingEnd ℂ e * (e - a)).im ^ 2 = d2 ^ 2 := by
      calc
        (starRingEnd ℂ e * (e - a)).re ^ 2 + (starRingEnd ℂ e * (e - a)).im ^ 2
            = (starRingEnd ℂ e * (e - a)).normSq := by simp [Complex.normSq_apply]; ring
        _ = e.normSq * (e - a).normSq := by rw [Complex.normSq_mul, Complex.normSq_conj]
        _ = d2 ^ 2 := hd2_sq.symm
    have hsq1 : ((starRingEnd ℂ (b - a) * b).im / d1) ^ 2 =
        1 - ((starRingEnd ℂ (b - a) * b).re / d1) ^ 2 := by
      rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hd1_pos.ne')]
      congr 1
      linarith
    have hsq2 : ((starRingEnd ℂ e * (e - a)).im / d2) ^ 2 =
        1 - ((starRingEnd ℂ e * (e - a)).re / d2) ^ 2 := by
      rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hd2_pos.ne')]
      congr 1
      linarith
    have hsq : (-(starRingEnd ℂ (b - a) * b).im / d1) ^ 2 =
        (-(starRingEnd ℂ e * (e - a)).im / d2) ^ 2 := by
      rw [neg_div, neg_sq, neg_div, neg_sq, hsq1, hsq2, h_ang_ratio]
    have hpos1 : 0 ≤ -(starRingEnd ℂ (b - a) * b).im / d1 :=
      div_nonneg (neg_nonneg.mpr him_ang1.le) hd1_pos.le
    have hpos2 : 0 ≤ -(starRingEnd ℂ e * (e - a)).im / d2 :=
      div_nonneg (neg_nonneg.mpr him_ang2.le) hd2_pos.le
    have heq := (sq_eq_sq₀ hpos1 hpos2).mp hsq
    rw [neg_div, neg_div, neg_inj] at heq
    exact heq
  have h_ang_complex :
      (starRingEnd ℂ (b - a) * b) /
          ((Real.sqrt (b - a).normSq * Real.sqrt b.normSq : ℝ) : ℂ) =
        (starRingEnd ℂ e * (e - a)) /
          ((Real.sqrt e.normSq * Real.sqrt (e - a).normSq : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.div_ofReal_re, Complex.div_ofReal_re, h_ang_ratio]
    · rw [Complex.div_ofReal_im, Complex.div_ofReal_im, h_ang_im_ratio]
  -- Step 3: Betweenness parameters for P, Q, R, S
  rcases strictBetween_ray_opp hPBQ.1 with ⟨kp, hkp, hPB_vec⟩
  rcases strictBetween_ray_fwd hPBQ.2 with ⟨kq, hkq, hBQ_vec⟩
  have hkp_c : p - b = -(kp : ℂ) * (a - b) := by
    have h1 := congrArg toC hPB_vec
    rw [toC_smul] at h1
    have hp1 : toC (P - B) = p - b := by rw [toC_sub]; dsimp [p, b]; rw [toC_sub, toC_sub]; ring
    have hba1 : toC (B - A) = -(a - b) := by rw [toC_sub]; dsimp [a, b]; rw [toC_sub, toC_sub]; ring
    rw [hp1, hba1] at h1
    linear_combination h1
  have hkq_c : q - b = (kq : ℂ) * (a - b) := by
    have h1 := congrArg toC hBQ_vec
    rw [toC_smul] at h1
    have hq1 : toC (Q - B) = q - b := by rw [toC_sub]; dsimp [q, b]; rw [toC_sub, toC_sub]; ring
    have hab1 : toC (A - B) = a - b := by rw [toC_sub]; dsimp [a, b]; rw [toC_sub, toC_sub]; ring
    rw [hq1, hab1] at h1
    exact h1
  rcases strictBetween_ray_opp hRES.1 with ⟨kr, hkr, hRE_vec⟩
  rcases strictBetween_ray_fwd hRES.2 with ⟨ks, hks, hES_vec⟩
  have hkr_c : r - e = -(kr : ℂ) * (a - e) := by
    have h1 := congrArg toC hRE_vec
    rw [toC_smul] at h1
    have hr1 : toC (R - E) = r - e := by rw [toC_sub]; dsimp [r, e]; rw [toC_sub, toC_sub]; ring
    have hea1 : toC (E - A) = -(a - e) := by rw [toC_sub]; dsimp [a, e]; rw [toC_sub, toC_sub]; ring
    rw [hr1, hea1] at h1
    linear_combination h1
  have hks_c : s - e = (ks : ℂ) * (a - e) := by
    have h1 := congrArg toC hES_vec
    rw [toC_smul] at h1
    have hs1 : toC (S - E) = s - e := by rw [toC_sub]; dsimp [s, e]; rw [toC_sub, toC_sub]; ring
    have hae1 : toC (A - E) = a - e := by rw [toC_sub]; dsimp [a, e]; rw [toC_sub, toC_sub]; ring
    rw [hs1, hae1] at h1
    exact h1
  -- Step 4: Q on CT and S on DT with T between C,Q and D,S
  have hq_c : ∃ tq : ℝ, 0 < tq ∧ q = -(tq : ℂ) * c := by
    rcases hCTQ with ⟨μ, hμ⟩
    have hq_eq : q = ((1 - μ : ℝ) : ℂ) * c := by
      have h1 := congrArg (fun X => toC (X - T)) hμ
      dsimp [q] at h1 ⊢
      rw [h1, show C + μ • (T - C) - T = (1 - μ) • (C - T) by ext i; simp; ring, toC_smul]
    have him_bq : (starRingEnd ℂ b * q).im = -kq * (starRingEnd ℂ a * b).im := by
      rw [show q = b + (kq : ℂ) * (a - b) by linear_combination hkq_c]
      simp [mul_add, mul_sub, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have him_bq2 : (starRingEnd ℂ b * q).im = (1 - μ) * (starRingEnd ℂ b * c).im := by
      rw [hq_eq]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h1μ : 1 - μ < 0 := by
      have hneg : (1 - μ) * (starRingEnd ℂ b * c).im < 0 := by
        rw [← him_bq2, him_bq]
        nlinarith only [hkq, him_ab]
      nlinarith only [hneg, him_bc]
    refine ⟨-(1 - μ), neg_pos.mpr h1μ, ?_⟩
    rw [hq_eq]
    push_cast
    ring
  rcases hq_c with ⟨tq, htq, hq_tc⟩
  have hs_d : ∃ ts : ℝ, 0 < ts ∧ s = -(ts : ℂ) * d := by
    rcases hDTS with ⟨ν, hν⟩
    have hs_eq : s = ((1 - ν : ℝ) : ℂ) * d := by
      have h1 := congrArg (fun X => toC (X - T)) hν
      dsimp [s] at h1 ⊢
      rw [h1, show D + ν • (T - D) - T = (1 - ν) • (D - T) by ext i; simp; ring, toC_smul]
    have him_se : (starRingEnd ℂ s * e).im = -ks * (starRingEnd ℂ e * a).im := by
      rw [show s = e + (ks : ℂ) * (a - e) by linear_combination hks_c]
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.mul_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have him_se2 : (starRingEnd ℂ s * e).im = (1 - ν) * (starRingEnd ℂ d * e).im := by
      rw [hs_eq, map_mul, Complex.conj_ofReal]
      simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have h1ν : 1 - ν < 0 := by
      have hneg : (1 - ν) * (starRingEnd ℂ d * e).im < 0 := by
        rw [← him_se2, him_se]
        nlinarith only [hks, him_ea]
      nlinarith only [hneg, him_de]
    refine ⟨-(1 - ν), neg_pos.mpr h1ν, ?_⟩
    rw [hs_eq]
    push_cast
    ring
  rcases hs_d with ⟨ts, hts, hs_td⟩
  -- Step 5: u = q / b, v = s / e, prove v = star u
  set u : ℂ := q / b
  set v : ℂ := s / e
  have huv_real : (u * v).im = 0 := by
    have huv : u * v = ((tq * ts : ℝ) : ℂ) := by
      dsimp [u, v]
      rw [hq_tc, hs_td]
      field_simp [hb_ne, he_ne]
      rw [show (tq : ℂ) * c * (ts : ℂ) * d = (tq : ℂ) * (ts : ℂ) * (c * d) by ring, h_cd_be]
      push_cast
      ring
    rw [huv, Complex.ofReal_im]
  have h1uv_real : ((1 - u) * (1 - v)).im = 0 := by
    have h1u : 1 - u = (kq : ℂ) * ((b - a) / b) := by
      dsimp [u]
      rw [show q = b + (kq : ℂ) * (a - b) by linear_combination hkq_c]
      field_simp [hb_ne]
      ring
    have h1v : 1 - v = (ks : ℂ) * ((e - a) / e) := by
      dsimp [v]
      rw [show s = e + (ks : ℂ) * (a - e) by linear_combination hks_c]
      field_simp [he_ne]
      ring
    have hba_b : (b - a) / b = starRingEnd ℂ (starRingEnd ℂ (b - a) * b) / (b.normSq : ℂ) := by
      have hconj : starRingEnd ℂ (starRingEnd ℂ (b - a) * b) = (b - a) * starRingEnd ℂ b := by
        rw [map_mul, Complex.conj_conj]
      have hbc0 : starRingEnd ℂ b ≠ 0 := by simp [hb_ne]
      rw [hconj, ← Complex.mul_conj b]
      field_simp [hb_ne, hbc0]
    have hea_e : (e - a) / e = (starRingEnd ℂ e * (e - a)) / (e.normSq : ℂ) := by
      have hec0 : starRingEnd ℂ e ≠ 0 := by simp [he_ne]
      rw [← Complex.mul_conj e]
      field_simp [he_ne, hec0]
    set d1 : ℝ := Real.sqrt (b - a).normSq * Real.sqrt b.normSq
    set d2 : ℝ := Real.sqrt e.normSq * Real.sqrt (e - a).normSq
    have hd1_pos : 0 < d1 := mul_pos (Real.sqrt_pos.mpr hba_pos) (Real.sqrt_pos.mpr hb_pos)
    have hd2_pos : 0 < d2 := mul_pos (Real.sqrt_pos.mpr he_pos) (Real.sqrt_pos.mpr hea_pos)
    set z1 : ℂ := starRingEnd ℂ (b - a) * b
    set z2 : ℂ := starRingEnd ℂ e * (e - a)
    have hz2 : z2 = ((d2 / d1 : ℝ) : ℂ) * z1 := by
      have hd1_c : (d1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd1_pos.ne'
      have hd2_c : (d2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd2_pos.ne'
      calc
        z2 = (d2 : ℂ) * (z2 / (d2 : ℂ)) := by field_simp [hd2_c]
        _ = (d2 : ℂ) * (z1 / (d1 : ℂ)) := by rw [← h_ang_complex]
        _ = ((d2 / d1 : ℝ) : ℂ) * z1 := by push_cast; ring
    have hprod : (1 - u) * (1 - v) =
        ((kq * ks * (d2 / d1) / (b.normSq * e.normSq) : ℝ) : ℂ) * (starRingEnd ℂ z1 * z1) := by
      rw [h1u, h1v, hba_b, hea_e, hz2]
      push_cast
      ring
    rw [hprod, show starRingEnd ℂ z1 * z1 = (z1.normSq : ℂ) by rw [mul_comm, Complex.mul_conj]]
    norm_cast
  have hu_im_ne : u.im ≠ 0 := by
    have hu_eq : u = ((-(tq / b.normSq) : ℝ) : ℂ) * (starRingEnd ℂ b * c) := by
      dsimp [u]
      have hbc0 : starRingEnd ℂ b ≠ 0 := by simp [hb_ne]
      rw [hq_tc]
      push_cast
      rw [← Complex.mul_conj b]
      field_simp [hb_ne, hbc0]
    rw [hu_eq]
    have hmul := Complex.mul_im ((-(tq / b.normSq) : ℝ) : ℂ) (starRingEnd ℂ b * c)
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hmul
    rw [hmul]
    have hneg : -(tq / b.normSq) < 0 := neg_neg_of_pos (div_pos htq hb_pos)
    nlinarith only [hneg, him_bc]
  have hv_conj : v = starRingEnd ℂ u := by
    have h_sum_im : (u + v).im = 0 := by
      have h1 : (u + v).im = 0 + (u * v).im - ((1 - u) * (1 - v)).im := by
        simp [Complex.add_im, Complex.sub_im, Complex.mul_im]; ring
      rw [h1, huv_real, h1uv_real]; ring
    have h_prod_im : (u * v).im = 0 := huv_real
    apply Complex.ext
    · have hvim : v.im = -u.im := by
        simp only [Complex.add_im] at h_sum_im
        linarith
      have him0 : u.re * v.im + u.im * v.re = 0 := by
        simpa [Complex.mul_im] using h_prod_im
      rw [hvim] at him0
      have hfac : u.im * (v.re - u.re) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd h0 hu_im_ne
      · simp [Complex.conj_re]; linarith
    · simp only [Complex.add_im] at h_sum_im
      simp [Complex.conj_im]
      linarith
  -- Step 6: P, R on line CD
  have hpr_cd : ∃ γ : ℝ, p - r = (γ : ℂ) * (d - c) := by
    rcases hCDP with ⟨α, hα⟩
    rcases hCDR with ⟨β, hβ⟩
    refine ⟨α - β, ?_⟩
    have hp1 : p - c = (α : ℂ) * (d - c) := by
      have h1 := congrArg (fun X => toC (X - C)) hα
      rw [show C + α • (D - C) - C = α • (D - C) by abel, toC_smul] at h1
      dsimp [p, c, d]
      rw [← toC_sub, ← toC_sub]
      rw [show P - T - (C - T) = P - C by abel, show D - T - (C - T) = D - C by abel]
      exact h1
    have hr1 : r - c = (β : ℂ) * (d - c) := by
      have h1 := congrArg (fun X => toC (X - C)) hβ
      rw [show C + β • (D - C) - C = β • (D - C) by abel, toC_smul] at h1
      dsimp [r, c, d]
      rw [← toC_sub, ← toC_sub]
      rw [show R - T - (C - T) = R - C by abel, show D - T - (C - T) = D - C by abel]
      exact h1
    push_cast
    linear_combination hp1 - hr1
  rcases hpr_cd with ⟨γ, hpr_eq⟩
  -- Step 7: Cross-ratio of P, S, Q, R is real
  have hpq_eq : p - q = (((kq + kp) / kq : ℝ) : ℂ) * (b * (1 - u)) := by
    have h1 : p - q = -((kq + kp : ℝ) : ℂ) * (a - b) := by
      push_cast; linear_combination hkp_c - hkq_c
    have h2 : b * (1 - u) = -(kq : ℂ) * (a - b) := by
      dsimp [u]
      rw [show q = b + (kq : ℂ) * (a - b) by linear_combination hkq_c]
      field_simp [hb_ne]
      ring
    rw [h1, h2]
    have hkq_c0 : (kq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    field_simp [hkq_c0]
  have hrs_eq : r - s = (((ks + kr) / ks : ℝ) : ℂ) * (e * (1 - v)) := by
    have h1 : r - s = -((ks + kr : ℝ) : ℂ) * (a - e) := by
      push_cast; linear_combination hkr_c - hks_c
    have h2 : e * (1 - v) = -(ks : ℂ) * (a - e) := by
      dsimp [v]
      rw [show s = e + (ks : ℂ) * (a - e) by linear_combination hks_c]
      field_simp [he_ne]
      ring
    rw [h1, h2]
    have hks_c0 : (ks : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    push_cast
    field_simp [hks_c0]
  have him_cr : ((toC (P - R) * toC (Q - S)) *
      starRingEnd ℂ (toC (P - Q) * toC (R - S))).im = 0 := by
    have hPR : toC (P - R) = p - r := by rw [toC_sub]; dsimp [p, r]; rw [toC_sub, toC_sub]; ring
    have hQS : toC (Q - S) = q - s := by rw [toC_sub]; dsimp [q, s]; rw [toC_sub, toC_sub]; ring
    have hPQ : toC (P - Q) = p - q := by rw [toC_sub]; dsimp [p, q]; rw [toC_sub, toC_sub]; ring
    have hRS : toC (R - S) = r - s := by rw [toC_sub]; dsimp [r, s]; rw [toC_sub, toC_sub]; ring
    rw [hPR, hQS, hPQ, hRS, hpr_eq, hpq_eq, hrs_eq, hv_conj]
    have h1u : (1 - u) * starRingEnd ℂ (1 - u) = ((1 - u).normSq : ℂ) := Complex.mul_conj (1 - u)
    have h_inner :
        (((d - c) * (q - s)) * starRingEnd ℂ (b * e)).im = 0 := by
      have hub : u * b = -(tq : ℂ) * c := by
        dsimp [u]
        rw [hq_tc]
        field_simp [hb_ne]
      have hus : starRingEnd ℂ u * e = -(ts : ℂ) * d := by
        rw [← hv_conj]
        dsimp [v]
        rw [hs_td]
        field_simp [he_ne]
      have hqs_exp : (d - c) * (q - s) =
          (tq : ℂ) * c * c - ((tq + ts : ℝ) : ℂ) * (c * d) + (ts : ℂ) * d * d := by
        rw [hq_tc, hs_td]
        push_cast
        ring
      have h_conj_link :
          (e.normSq : ℂ) * d * starRingEnd ℂ b =
            starRingEnd ℂ ((b.normSq : ℂ) * c * starRingEnd ℂ e) := by
        rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
        calc
          (e.normSq : ℂ) * d * starRingEnd ℂ b
              = (c.normSq : ℂ) * d * starRingEnd ℂ b := by rw [hce_sq]
          _ = (c * starRingEnd ℂ c) * d * starRingEnd ℂ b := by rw [Complex.mul_conj]
          _ = d * starRingEnd ℂ c * (starRingEnd ℂ b * c) := by ring
          _ = d * starRingEnd ℂ c * (starRingEnd ℂ d * e) := by rw [hstar_bc_de]
          _ = (d * starRingEnd ℂ d) * starRingEnd ℂ c * e := by ring
          _ = (d.normSq : ℂ) * starRingEnd ℂ c * e := by rw [Complex.mul_conj]
          _ = (b.normSq : ℂ) * starRingEnd ℂ c * e := by rw [hbd_sq]
      set W : ℂ := u * ((b.normSq : ℂ) * c * starRingEnd ℂ e)
      have h_sum : ((d - c) * (q - s)) * starRingEnd ℂ (b * e) =
          -W - (((tq + ts) * (b.normSq * e.normSq) : ℝ) : ℂ) - starRingEnd ℂ W := by
        rw [hqs_exp, map_mul]
        have ht1 : ((tq : ℂ) * c * c) * (starRingEnd ℂ b * starRingEnd ℂ e) = -W := by
          dsimp [W]
          calc
            ((tq : ℂ) * c * c) * (starRingEnd ℂ b * starRingEnd ℂ e)
                = -((-(tq : ℂ) * c) * c * starRingEnd ℂ b * starRingEnd ℂ e) := by ring
            _ = -((u * b) * c * starRingEnd ℂ b * starRingEnd ℂ e) := by rw [hub]
            _ = -(u * ((b * starRingEnd ℂ b) * c * starRingEnd ℂ e)) := by ring
            _ = -(u * ((b.normSq : ℂ) * c * starRingEnd ℂ e)) := by rw [Complex.mul_conj]
        have ht2 : -(((tq + ts : ℝ) : ℂ) * (c * d)) * (starRingEnd ℂ b * starRingEnd ℂ e) =
            -(((tq + ts) * (b.normSq * e.normSq) : ℝ) : ℂ) := by
          rw [h_cd_be]
          calc
            -(((tq + ts : ℝ) : ℂ) * (b * e)) * (starRingEnd ℂ b * starRingEnd ℂ e)
                = -(((tq + ts : ℝ) : ℂ) * ((b * starRingEnd ℂ b) * (e * starRingEnd ℂ e))) := by ring
            _ = -(((tq + ts : ℝ) : ℂ) * ((b.normSq : ℂ) * (e.normSq : ℂ))) := by
              rw [Complex.mul_conj, Complex.mul_conj]
            _ = -(((tq + ts) * (b.normSq * e.normSq) : ℝ) : ℂ) := by push_cast; ring
        have ht3 : ((ts : ℂ) * d * d) * (starRingEnd ℂ b * starRingEnd ℂ e) = -starRingEnd ℂ W := by
          have hW : starRingEnd ℂ W =
              starRingEnd ℂ u * starRingEnd ℂ ((b.normSq : ℂ) * c * starRingEnd ℂ e) := by
            dsimp [W]
            rw [map_mul]
          rw [hW, ← h_conj_link]
          calc
            ((ts : ℂ) * d * d) * (starRingEnd ℂ b * starRingEnd ℂ e)
                = -((-(ts : ℂ) * d) * d * starRingEnd ℂ b * starRingEnd ℂ e) := by ring
            _ = -((starRingEnd ℂ u * e) * d * starRingEnd ℂ b * starRingEnd ℂ e) := by rw [hus]
            _ = -(starRingEnd ℂ u * ((e * starRingEnd ℂ e) * d * starRingEnd ℂ b)) := by ring
            _ = -(starRingEnd ℂ u * ((e.normSq : ℂ) * d * starRingEnd ℂ b)) := by rw [Complex.mul_conj]
        calc
          ((tq : ℂ) * c * c - ((tq + ts : ℝ) : ℂ) * (c * d) + (ts : ℂ) * d * d) *
              (starRingEnd ℂ b * starRingEnd ℂ e)
              = ((tq : ℂ) * c * c) * (starRingEnd ℂ b * starRingEnd ℂ e) +
                  (-(((tq + ts : ℝ) : ℂ) * (c * d)) * (starRingEnd ℂ b * starRingEnd ℂ e)) +
                  ((ts : ℂ) * d * d) * (starRingEnd ℂ b * starRingEnd ℂ e) := by ring
          _ = -W - (((tq + ts) * (b.normSq * e.normSq) : ℝ) : ℂ) - starRingEnd ℂ W := by
            rw [ht1, ht2, ht3]; ring
      rw [h_sum]
      simp [Complex.sub_im, Complex.neg_im, Complex.conj_im]
    set lam : ℝ := γ * ((kq + kp) / kq) * ((ks + kr) / ks) * (1 - u).normSq
    have h_outer :
        (((γ : ℂ) * (d - c)) * (q - s)) *
            starRingEnd ℂ ((((kq + kp) / kq : ℝ) : ℂ) * (b * (1 - u)) *
              ((((ks + kr) / ks : ℝ) : ℂ) * (e * (1 - starRingEnd ℂ u)))) =
          (lam : ℂ) * (((d - c) * (q - s)) * starRingEnd ℂ (b * e)) := by
      simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_conj]
      calc
        (((γ : ℂ) * (d - c)) * (q - s)) *
            ((((kq + kp) / kq : ℝ) : ℂ) * (starRingEnd ℂ b * (1 - starRingEnd ℂ u)) *
              ((((ks + kr) / ks : ℝ) : ℂ) * (starRingEnd ℂ e * (1 - u))))
            = ((γ : ℂ) * (((kq + kp) / kq : ℝ) : ℂ) * (((ks + kr) / ks : ℝ) : ℂ) *
                ((1 - u) * (1 - starRingEnd ℂ u))) *
                (((d - c) * (q - s)) * (starRingEnd ℂ b * starRingEnd ℂ e)) := by ring
        _ = (lam : ℂ) * (((d - c) * (q - s)) * (starRingEnd ℂ b * starRingEnd ℂ e)) := by
          have h1u' : (1 - u) * (1 - starRingEnd ℂ u) = ((1 - u).normSq : ℂ) := by
            rw [show (1 - starRingEnd ℂ u) = starRingEnd ℂ (1 - u) by simp, h1u]
          rw [h1u']
          dsimp [lam]
          push_cast
          ring
    rw [h_outer]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, h_inner,
      mul_zero]
  -- Step 8: Non-collinearity of P, Q, R
  have hnoncol : cross (Q - P) (R - P) ≠ 0 := by
    have hEAB : orient E A B := hconv.2.2.2.2.2.2.2.2.2.2.2.2.1
    have him_eab : 0 < (starRingEnd ℂ (a - b) * (a - e)).im := by
      unfold orient at hEAB
      have h : cross (A - E) (B - E) = (starRingEnd ℂ (a - b) * (a - e)).im := by
        simp [cross, a, b, e, toC, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      linarith
    have hqp : toC (Q - P) = ((kq + kp : ℝ) : ℂ) * (a - b) := by
      have h1 : toC (Q - P) = q - p := by rw [toC_sub]; dsimp [q, p]; rw [toC_sub, toC_sub]; ring
      rw [h1]
      push_cast
      linear_combination hkq_c - hkp_c
    have hrp : toC (R - P) = -((1 + kr : ℝ) : ℂ) * (a - e) + ((1 + kp : ℝ) : ℂ) * (a - b) := by
      have h1 : toC (R - P) = r - p := by rw [toC_sub]; dsimp [r, p]; rw [toC_sub, toC_sub]; ring
      rw [h1]
      push_cast
      linear_combination hkr_c - hkp_c
    rw [cross_eq_im, hqp, hrp]
    have him_eq : (starRingEnd ℂ (((kq + kp : ℝ) : ℂ) * (a - b)) *
        (-((1 + kr : ℝ) : ℂ) * (a - e) + ((1 + kp : ℝ) : ℂ) * (a - b))).im =
        -(kq + kp) * (1 + kr) * (starRingEnd ℂ (a - b) * (a - e)).im := by
      rw [map_mul, Complex.conj_ofReal]
      have him_self : (starRingEnd ℂ (a - b) * (a - b)).im = 0 := by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      simp [mul_add, mul_sub, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [him_eq]
    have hneg : -(kq + kp) * (1 + kr) * (starRingEnd ℂ (a - b) * (a - e)).im < 0 := by
      have h12 : 0 < (kq + kp) * (1 + kr) := mul_pos (by linarith) (by linarith)
      nlinarith only [h12, him_eab]
    exact hneg.ne
  exact concyclic_of_cross_ratio hnoncol him_cr

public theorem imo_2022_p4 : statement := by
  intro A B C D E T P Q R S hconv hBC hins hTBD hTCE hang
    hABP hCDP hABQ hCTQ hAER hCDR hAES hDTS hPBQ hRES
  rcases hins with ⟨hccw, hins'⟩ | ⟨hcw, hins'⟩
  · exact main_ccw A B C D E T P Q R S hccw hBC hins' hTBD hTCE hang
      hCDP hCTQ hCDR hDTS hPBQ hRES
  · apply concyclic_reflect
    exact main_ccw (reflect A) (reflect B) (reflect C) (reflect D) (reflect E)
      (reflect T) (reflect P) (reflect Q) (reflect R) (reflect S)
      (ccwConvex_reflect hcw)
      (by rw [dist_reflect, dist_reflect]; exact hBC)
      (insideCCW_reflect hins')
      (by rw [dist_reflect, dist_reflect]; exact hTBD)
      (by rw [dist_reflect, dist_reflect]; exact hTCE)
      (by rw [angleAt_reflect, angleAt_reflect]; exact hang)
      (onLine_reflect hCDP) (onLine_reflect hCTQ)
      (onLine_reflect hCDR) (onLine_reflect hDTS)
      ⟨strictBetween_reflect hPBQ.1, strictBetween_reflect hPBQ.2⟩
      ⟨strictBetween_reflect hRES.1, strictBetween_reflect hRES.2⟩

end Imo2022P4
