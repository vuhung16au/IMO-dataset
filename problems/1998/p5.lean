/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1998/P5.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1998P5` -> `Imo1998P5`; `public theorem main`
-> `public theorem imo_1998_p5`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

open scoped RealInnerProductSpace

namespace Imo1998P5

/-- Points of the Euclidean plane, represented in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The planar cross product of two vectors. -/
@[expose] public def cross (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- The planar dot product of two vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Non-collinearity of three points. -/
@[expose] public def noncollinear (A B C : Plane) : Prop :=
  cross (B - A) (C - A) ≠ 0

/-- The distance from `X` to the line through `P` and `Q`. -/
@[expose] public noncomputable def lineDist (P Q X : Plane) : ℝ :=
  |cross (Q - P) (X - P)| / dist P Q

/-- Strict membership of `X` in the open segment with endpoints `P` and `Q`. -/
@[expose] public def onOpenSegment (X P Q : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • P + t • Q

/-- `I` is the incenter of the non-degenerate triangle `ABC`: it lies strictly
inside the triangle and is at a positive distance from each of the three
side lines, with all three distances equal. -/
@[expose] public noncomputable def isIncenter (I A B C : Plane) : Prop :=
  noncollinear A B C ∧
    (∃ α β γ : ℝ,
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        I = α • A + β • B + γ • C) ∧
    0 < lineDist A B I ∧
    lineDist A B I = lineDist A C I ∧
    lineDist A C I = lineDist B C I

/-- `T` is the point where the incircle touches side `PQ`: `T` lies strictly
inside `PQ` and the radius `IT` is perpendicular to the side. -/
@[expose] public def isTouchPoint (T P Q I : Plane) : Prop :=
  onOpenSegment T P Q ∧ dot (I - T) (Q - P) = 0

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `Y` lies on the line through `X` parallel to `PQ`. -/
@[expose] public def onParallelThrough (X P Q Y : Plane) : Prop :=
  ∃ t : ℝ, Y = X + t • (Q - P)

/-- The non-oriented angle at `V` between the rays `VX` and `VY`, in radians.
Thus `angleAt V X Y` is the angle `∠XVY`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- Complete statement of IMO 1998 Problem 5 in the coordinate model of the
Euclidean plane.

`I` is the incenter of the non-degenerate triangle `ABC`. The incircle touch
points `K`, `L`, `M` are encoded as the points on the open sides `BC`, `CA`,
`AB` at which the radius from `I` is perpendicular to the corresponding side
(`isTouchPoint`). The line through `B` parallel to `MK` is encoded by
`onParallelThrough B M K`. The points `R` and `S` lie on the lines `LM` and
`LK`, respectively, and on that parallel line. The conclusion
`0 < angleAt I R S ∧ angleAt I R S < π/2` says that `∠RIS` is acute. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C I K L M R S : Plane,
    noncollinear A B C →
    isIncenter I A B C →
    isTouchPoint K B C I →
    isTouchPoint L C A I →
    isTouchPoint M A B I →
    onLine L M R →
    onLine L K S →
    onParallelThrough B M K R →
    onParallelThrough B M K S →
    0 < angleAt I R S ∧ angleAt I R S < Real.pi / 2

/-! ### Proof-stage auxiliary lemmas -/

private def perp (u : Plane) : Plane := WithLp.toLp 2 ![-u 1, u 0]

private lemma dot_eq_inner (u v : Plane) : dot u v = ⟪u, v⟫ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, dot]
  ring

private lemma dot_self_eq_norm_sq (u : Plane) : dot u u = ‖u‖ ^ 2 := by
  rw [dot_eq_inner]
  exact real_inner_self_eq_norm_sq u

private lemma dist_sq_dot (X Y : Plane) : dist X Y ^ 2 = dot (Y - X) (Y - X) := by
  rw [dist_eq_norm, norm_sub_rev, ← real_inner_self_eq_norm_sq, ← dot_eq_inner]

private lemma perp_dot_left (u : Plane) : dot u (perp u) = 0 := by
  simp [dot, perp]
  ring

private lemma perp_dot_right (u : Plane) : dot (perp u) u = 0 := by
  rw [dot_eq_inner, real_inner_comm, ← dot_eq_inner, perp_dot_left]

private lemma perp_dot_self (u : Plane) : dot (perp u) (perp u) = dot u u := by
  simp [dot, perp]
  ring

private lemma norm_perp (u : Plane) : ‖perp u‖ = ‖u‖ := by
  have hsq : ‖perp u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← dot_self_eq_norm_sq, ← dot_self_eq_norm_sq, perp_dot_self]
  nlinarith [norm_nonneg (perp u), norm_nonneg u]

private lemma norm_one_iff_dot_self (u : Plane) (hu : ‖u‖ = 1) : dot u u = 1 := by
  rw [dot_self_eq_norm_sq, hu]; norm_num

private lemma expand_in_basis (u w : Plane) (hu : ‖u‖ = 1) :
    w = dot w u • u + dot w (perp u) • perp u := by
  have hu2 : dot u u = 1 := norm_one_iff_dot_self u hu
  have hu2' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [dot] at hu2
    nlinarith [hu2]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [dot, perp]
    have hw := congrArg (fun x : ℝ => w 0 * x) hu2'
    nlinarith [hw]
  · simp [dot, perp]
    have hw := congrArg (fun x : ℝ => w 1 * x) hu2'
    nlinarith [hw]

private lemma dot_basis (u : Plane) (hu : ‖u‖ = 1) (a b c d : ℝ) :
    dot (a • u + b • perp u) (c • u + d • perp u) = a * c + b * d := by
  have hu2 : dot u u = 1 := norm_one_iff_dot_self u hu
  simp [dot, perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu2 ⊢
  linear_combination (a * c + b * d) * hu2

private lemma dot_basis_left (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    dot (a • u + b • perp u) u = a := by
  have h := dot_basis u hu a b 1 0
  simpa using h

private lemma dot_basis_perp (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    dot (a • u + b • perp u) (perp u) = b := by
  have h := dot_basis u hu a b 0 1
  simpa using h

private lemma norm_sq_basis (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • perp u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← dot_self_eq_norm_sq, dot_basis u hu a b a b]
  ring

private lemma cross_basis (u : Plane) (hu : ‖u‖ = 1) (a b c d : ℝ) :
    cross (a • u + b • perp u) (c • u + d • perp u) = a * d - b * c := by
  have hu2 : dot u u = 1 := norm_one_iff_dot_self u hu
  have hu2' : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    simp only [dot] at hu2
    nlinarith [hu2]
  simp [cross, perp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a * d - b * c) * hu2'

private lemma cross_smul_smul (c d : ℝ) (u v : Plane) :
    cross (c • u) (d • v) = c * d * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma dot_sq_add_cross_sq (u v : Plane) :
    dot u v ^ 2 + cross u v ^ 2 = dot u u * dot v v := by
  simp only [dot, cross]
  ring

private lemma cross_ne_zero_of_dot_zero {v i : Plane} (hv : v ≠ 0) (hi : i ≠ 0)
    (hdot : dot v i = 0) : cross v i ≠ 0 := by
  intro hc
  have hsq := dot_sq_add_cross_sq v i
  rw [hdot, hc] at hsq
  have hvpos : 0 < dot v v := by
    rw [dot_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  have hipos : 0 < dot i i := by
    rw [dot_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hi) 2
  have hprod : dot v v * dot i i = 0 := by linarith
  have hpos : 0 < dot v v * dot i i := mul_pos hvpos hipos
  linarith

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp only [dot]; ring

private lemma dot_add_left (u v w : Plane) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, PiLp.add_apply]; ring

private lemma dot_add_right (u v w : Plane) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, PiLp.add_apply]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_sub_right (u v w : Plane) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, PiLp.sub_apply]; ring

private lemma dot_smul_left (c : ℝ) (u v : Plane) : dot (c • u) v = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_right (c : ℝ) (u v : Plane) : dot u (c • v) = c * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot_neg_left (u v : Plane) : dot (-u) v = -dot u v := by
  rw [show -u = (-1 : ℝ) • u by simp, dot_smul_left]; ring

private lemma dot_neg_right (u v : Plane) : dot u (-v) = -dot u v := by
  rw [show -v = (-1 : ℝ) • v by simp, dot_smul_right]; ring

private lemma cross_add_left (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross, PiLp.add_apply]; ring

private lemma cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, PiLp.add_apply]; ring

private lemma cross_sub_left (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma cross_sub_right (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, PiLp.sub_apply]; ring

private lemma cross_smul_left (c : ℝ) (u v : Plane) : cross (c • u) v = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross_smul_right (c : ℝ) (u v : Plane) : cross u (c • v) = c * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

private lemma cross_neg_left (u v : Plane) : cross (-u) v = -cross u v := by
  rw [show -u = (-1 : ℝ) • u by simp, cross_smul_left]; ring

private lemma cross_neg_right (u v : Plane) : cross u (-v) = -cross u v := by
  rw [show -v = (-1 : ℝ) • v by simp, cross_smul_right]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]; ring

private lemma abs_cross_eq_norm_mul_of_dot_zero {u v : Plane} (h : dot u v = 0) :
    |cross u v| = ‖u‖ * ‖v‖ := by
  have hsq := dot_sq_add_cross_sq u v
  rw [h] at hsq
  rw [dot_self_eq_norm_sq, dot_self_eq_norm_sq] at hsq
  norm_num at hsq
  have h1 : |cross u v| ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [sq_abs, hsq]; ring
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp h1

private lemma lineDist_eq_dist_of_touch {T P Q I : Plane} (hT : isTouchPoint T P Q I)
    (hPQ : P ≠ Q) : lineDist P Q I = dist I T := by
  rcases hT with ⟨⟨t, ht0, ht1, hTeq⟩, hperp⟩
  have hTP : T - P = t • (Q - P) := by rw [hTeq]; module
  have hIP : I - P = (I - T) + (T - P) := by module
  have hcross : cross (Q - P) (I - P) = cross (Q - P) (I - T) := by
    rw [hIP, cross_add_right, hTP, cross_smul_right, cross_self]
    ring
  have hperp' : dot (Q - P) (I - T) = 0 := by
    rw [dot_comm]; exact hperp
  have habs := abs_cross_eq_norm_mul_of_dot_zero hperp'
  unfold lineDist
  rw [hcross, habs]
  have hdPQ : dist P Q = ‖Q - P‖ := by rw [dist_eq_norm, norm_sub_rev]
  have hdIT : dist I T = ‖I - T‖ := by rw [dist_eq_norm]
  rw [hdPQ, hdIT]
  have hPQnorm : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hPQ))
  field_simp [hPQnorm]

private lemma noncollinear_ne {A B C : Plane} (h : noncollinear A B C) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A := by
  unfold noncollinear at h
  refine ⟨?_, ?_, ?_⟩
  · intro hAB
    apply h
    rw [hAB]
    simp [cross]
  · intro hBC
    apply h
    rw [hBC, cross_self]
  · intro hCA
    apply h
    rw [hCA]
    simp [cross]

private lemma onOpenSegment_sub_left {X P Q : Plane} (h : onOpenSegment X P Q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X - P = t • (Q - P) := by
  rcases h with ⟨t, ht0, ht1, hX⟩
  refine ⟨t, ht0, ht1, ?_⟩
  rw [hX]; module

private lemma onOpenSegment_ne_left {X P Q : Plane} (h : onOpenSegment X P Q) (hPQ : P ≠ Q) :
    X ≠ P := by
  rcases onOpenSegment_sub_left h with ⟨t, ht0, ht1, hXP⟩
  intro hEq
  have h0 : t • (Q - P) = 0 := by rw [← hXP, hEq, sub_self]
  rcases smul_eq_zero.mp h0 with ht | hQP
  · exact absurd ht (ne_of_gt ht0)
  · exact hPQ (sub_eq_zero.mp hQP).symm

private lemma onOpenSegment_ne_right {X P Q : Plane} (h : onOpenSegment X P Q) (hPQ : P ≠ Q) :
    X ≠ Q := by
  rcases h with ⟨t, ht0, ht1, hX⟩
  intro hEq
  have hXQ : X - Q = (1 - t) • (P - Q) := by rw [hX]; module
  have h0 : (1 - t) • (P - Q) = 0 := by rw [← hXQ, hEq, sub_self]
  rcases smul_eq_zero.mp h0 with ht | hPQ'
  · linarith
  · exact hPQ (sub_eq_zero.mp hPQ')

private lemma touch_dot_eq_left {T P Q I : Plane} (hT : isTouchPoint T P Q I) :
    dot (I - T) (T - P) = 0 := by
  rcases hT with ⟨hseg, hperp⟩
  rcases onOpenSegment_sub_left hseg with ⟨t, ht0, ht1, hTP⟩
  rw [hTP, dot_smul_right, hperp, mul_zero]

private lemma touch_dot_eq_right {T P Q I : Plane} (hT : isTouchPoint T P Q I) :
    dot (I - T) (Q - T) = 0 := by
  rcases hT with ⟨⟨t, ht0, ht1, hTeq⟩, hperp⟩
  have hQT : Q - T = (1 - t) • (Q - P) := by rw [hTeq]; module
  rw [hQT, dot_smul_right, hperp, mul_zero]

private lemma lineDist_comm (P Q X : Plane) : lineDist P Q X = lineDist Q P X := by
  unfold lineDist
  have h1 : X - P = (X - Q) + (Q - P) := by module
  have h2 : Q - P = -(P - Q) := by module
  have hc : cross (Q - P) (X - P) = -cross (P - Q) (X - Q) := by
    rw [h1, cross_add_right, cross_self, add_zero]
    rw [h2, cross_neg_left]
  rw [hc, abs_neg, dist_comm]

private lemma norm_sub_sq_eq (x y : Plane) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * dot x y + ‖y‖ ^ 2 := by
  rw [← dot_self_eq_norm_sq, ← dot_self_eq_norm_sq, ← dot_self_eq_norm_sq]
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm y x]
  ring

private lemma cross_anticomm (u v : Plane) : cross u v = -cross v u := by
  simp only [cross]; ring

private lemma p5_poly (t c s l1 l2 : ℝ) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1)
    (hR0 : s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 + t ^ 2) - 2 * t * (1 - c) * l2 = 0) :
    ((1 - c) * l2 - s * (t - l1)) ^ 2 - 2 * (1 - c) * l2 * (l1 * s - l2 * c) = 0 := by
  have hE : s * (((1 - c) * l2 - s * (t - l1)) ^ 2 -
      2 * (1 - c) * l2 * (l1 * s - l2 * c))
      = (1 - c ^ 2) * (s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 + t ^ 2) - 2 * t * (1 - c) * l2)
        + (c ^ 2 + s ^ 2 - 1) * (2 * c * l2 * t + l1 ^ 2 * s - 2 * l1 * s * t - 2 * l2 * t + s * t ^ 2) := by
    ring
  have hsE : s * (((1 - c) * l2 - s * (t - l1)) ^ 2 -
      2 * (1 - c) * l2 * (l1 * s - l2 * c)) = 0 := by
    rw [hE, hR0, hcs]
    ring
  exact (mul_eq_zero.mp hsE).resolve_left hs

public theorem imo_1998_p5 : statement := by
  intro A B C I K L M R S hnc hI hKt hLt hMt hRline hSline hRpar hSpar
  rcases hI with ⟨_, hIinside, hIpos, hIeq1, hIeq2⟩
  have hABne : A ≠ B := (noncollinear_ne hnc).1
  have hBCne : B ≠ C := (noncollinear_ne hnc).2.1
  have hCAne : C ≠ A := (noncollinear_ne hnc).2.2
  obtain ⟨τ, hτ0, hτ1, hMeq⟩ := hMt.1
  obtain ⟨υ, hυ0, hυ1, hKeq⟩ := hKt.1
  obtain ⟨ρ, hρ0, hρ1, hLeq⟩ := hLt.1
  let m : Plane := M - B
  let k : Plane := K - B
  let i : Plane := I - B
  let l : Plane := L - B
  have hm_eq : m = (1 - τ) • (A - B) := by dsimp [m]; rw [hMeq]; module
  have hk_eq : k = υ • (C - B) := by dsimp [k]; rw [hKeq]; module
  have hl_eq : l = (1 - ρ) • (C - B) + ρ • (A - B) := by dsimp [l]; rw [hLeq]; module
  have hcross_AB : cross (A - B) (C - B) ≠ 0 := by
    intro h0
    apply hnc
    have hBA : B - A = -(A - B) := by module
    have hCA : C - A = (C - B) - (A - B) := by module
    rw [hBA, hCA, cross_neg_left, cross_sub_right, cross_self, sub_zero]
    rw [h0, neg_zero]
  have hcross_mk : cross m k ≠ 0 := by
    rw [hm_eq, hk_eq, cross_smul_smul]
    intro h0
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · linarith
      · linarith
    · exact hcross_AB h
  have hm_ne : m ≠ 0 := by
    intro h0; apply hcross_mk; rw [h0]; simp [cross]
  have hk_ne : k ≠ 0 := by
    intro h0; apply hcross_mk; rw [h0]; simp [cross]
  have hMline : lineDist A B I = dist I M := lineDist_eq_dist_of_touch hMt hABne
  have hKline : lineDist B C I = dist I K := lineDist_eq_dist_of_touch hKt hBCne
  have hLline : lineDist C A I = dist I L := lineDist_eq_dist_of_touch hLt hCAne
  have hMK : dist I M = dist I K := by
    calc dist I M = lineDist A B I := hMline.symm
      _ = lineDist A C I := hIeq1
      _ = lineDist B C I := hIeq2
      _ = dist I K := hKline
  have hML : dist I M = dist I L := by
    calc dist I M = lineDist A B I := hMline.symm
      _ = lineDist A C I := hIeq1
      _ = lineDist C A I := lineDist_comm A C I
      _ = dist I L := hLline
  have hrin_pos : 0 < dist I M := by rw [← hMline]; exact hIpos
  have hdist_IM : dist I M = ‖i - m‖ := by
    rw [dist_eq_norm]
    have h : I - M = i - m := by dsimp [i, m]; module
    rw [h]
  have hdist_IK : dist I K = ‖i - k‖ := by
    rw [dist_eq_norm]
    have h : I - K = i - k := by dsimp [i, k]; module
    rw [h]
  have hdist_IL : dist I L = ‖i - l‖ := by
    rw [dist_eq_norm]
    have h : I - L = i - l := by dsimp [i, l]; module
    rw [h]
  have hnorm_im : ‖i - m‖ = ‖i - k‖ := by
    rw [← hdist_IM, ← hdist_IK]; exact hMK
  have hnorm_il : ‖i - m‖ = ‖i - l‖ := by
    rw [← hdist_IM, ← hdist_IL]; exact hML
  have hiM_touch : dot (I - M) (B - M) = 0 := touch_dot_eq_right hMt
  have hdot_im : dot i m = dot m m := by
    have h1 : I - M = i - m := by dsimp [i, m]; module
    have h2 : B - M = -m := by dsimp [m]; module
    rw [h1, h2, dot_neg_right] at hiM_touch
    have h3 : dot (i - m) m = 0 := by linarith
    rw [dot_sub_left] at h3
    linarith
  have hiK_touch : dot (I - K) (K - B) = 0 := touch_dot_eq_left hKt
  have hdot_ik : dot i k = dot k k := by
    have h1 : I - K = i - k := by dsimp [i, k]; module
    rw [h1] at hiK_touch
    rw [dot_sub_left] at hiK_touch
    linarith
  let t : ℝ := ‖m‖
  have ht : 0 < t := by dsimp [t]; exact norm_pos_iff.mpr hm_ne
  have hnorm_im_sq : ‖i - m‖ ^ 2 = ‖i‖ ^ 2 - ‖m‖ ^ 2 := by
    rw [norm_sub_sq_eq, hdot_im, dot_self_eq_norm_sq]; ring
  have hnorm_ik_sq : ‖i - k‖ ^ 2 = ‖i‖ ^ 2 - ‖k‖ ^ 2 := by
    rw [norm_sub_sq_eq, hdot_ik, dot_self_eq_norm_sq]; ring
  have hnorm_sq_eq : ‖m‖ ^ 2 = ‖k‖ ^ 2 := by
    have hsq : ‖i - m‖ ^ 2 = ‖i - k‖ ^ 2 := by rw [hnorm_im]
    rw [hnorm_im_sq, hnorm_ik_sq] at hsq
    linarith
  have hk_norm : ‖k‖ = t := by
    have hsq : ‖k‖ ^ 2 = t ^ 2 := by
      simpa [t] using hnorm_sq_eq.symm
    exact (sq_eq_sq₀ (norm_nonneg k) (le_of_lt ht)).mp hsq
  have hi_dot_m : dot i m = t ^ 2 := by
    rw [hdot_im, dot_self_eq_norm_sq]
  have hi_dot_k : dot i k = t ^ 2 := by
    rw [hdot_ik, dot_self_eq_norm_sq, hk_norm]
  let u : Plane := (1 / t) • m
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ht)]
    have hmnorm : ‖m‖ = t := rfl
    rw [hmnorm]
    field_simp
  have hm_basis : m = t • u := by
    dsimp [u]; rw [smul_smul, mul_one_div_cancel ht.ne', one_smul]
  have hm_coords : m = t • u + (0 : ℝ) • perp u := by rw [hm_basis]; simp
  let c : ℝ := dot k u / t
  let s : ℝ := dot k (perp u) / t
  have hk_coords : k = (t * c) • u + (t * s) • perp u := by
    have hexp := expand_in_basis u k hu_norm
    have hc : t * c = dot k u := by dsimp [c]; field_simp
    have hs : t * s = dot k (perp u) := by dsimp [s]; field_simp
    rw [hc, hs]
    exact hexp
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq : ‖k‖ ^ 2 = (t * c) ^ 2 + (t * s) ^ 2 := by
      rw [hk_coords, norm_sq_basis u hu_norm]
    rw [hk_norm] at hsq
    have hsq2 : t ^ 2 = t ^ 2 * (c ^ 2 + s ^ 2) := by
      calc t ^ 2 = (t * c) ^ 2 + (t * s) ^ 2 := hsq
        _ = t ^ 2 * (c ^ 2 + s ^ 2) := by ring
    have ht2ne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
    have h1 : t ^ 2 * (c ^ 2 + s ^ 2) = t ^ 2 * 1 := by rw [mul_one]; exact hsq2.symm
    exact mul_left_cancel₀ ht2ne h1
  have hcu_perp : cross u (perp u) = 1 := by
    have h := cross_basis u hu_norm 1 0 0 1
    simpa using h
  have hcross_mk_coords : cross m k = t ^ 2 * s := by
    rw [hm_basis, hk_coords, cross_smul_left, cross_add_right,
      cross_smul_right (t * c) u u, cross_smul_right (t * s) u (perp u),
      cross_self, hcu_perp]
    ring
  have hs_ne : s ≠ 0 := by
    intro h0
    have : cross m k = 0 := by rw [hcross_mk_coords, h0, mul_zero]
    exact hcross_mk this
  have hi_dot_u : dot i u = t := by
    have h := hi_dot_m
    rw [hm_basis, dot_smul_right] at h
    have h' : t * dot i u = t * t := by rw [h]; ring
    exact mul_left_cancel₀ ht.ne' h'
  let W : ℝ := dot i (perp u)
  have hi_coords : i = t • u + W • perp u := by
    have hexp := expand_in_basis u i hu_norm
    rw [hi_dot_u] at hexp
    exact hexp
  have hik_coords : dot i k = t ^ 2 * c + W * t * s := by
    rw [hi_coords, hk_coords, dot_basis u hu_norm]
    ring
  have hWrel : s * W = t * (1 - c) := by
    have h := hi_dot_k
    rw [hik_coords] at h
    have h' : t * (s * W) = t * (t * (1 - c)) := by linear_combination h
    exact mul_left_cancel₀ ht.ne' h'
  have him_coords : i - m = W • perp u := by
    rw [hi_coords, hm_basis]; module
  have him_norm_sq : ‖i - m‖ ^ 2 = W ^ 2 := by
    rw [him_coords, norm_smul, Real.norm_eq_abs, norm_perp, hu_norm, mul_one, sq_abs]
  have hW_ne : W ≠ 0 := by
    intro hW0
    have hpos : 0 < ‖i - m‖ := by rw [← hdist_IM]; exact hrin_pos
    rw [him_coords, hW0, zero_smul, norm_zero] at hpos
    linarith
  have hi_norm_sq : ‖i‖ ^ 2 = t ^ 2 + W ^ 2 := by
    rw [hi_coords, norm_sq_basis u hu_norm]
  have hi_ne : i ≠ 0 := by
    intro h0
    have h := hi_norm_sq
    rw [h0, norm_zero] at h
    have ht2pos : 0 < t ^ 2 := pow_pos ht 2
    have hW2pos : 0 < W ^ 2 := sq_pos_of_ne_zero hW_ne
    linarith
  have hi_v : dot i (k - m) = 0 := by
    rw [dot_sub_right, hi_dot_k, hi_dot_m, sub_self]
  let l1 : ℝ := dot l u
  let l2 : ℝ := dot l (perp u)
  have hl_coords : l = l1 • u + l2 • perp u := by
    dsimp [l1, l2]
    exact expand_in_basis u l hu_norm
  have hil_coords : i - l = (t - l1) • u + (W - l2) • perp u := by
    rw [hi_coords, hl_coords]; module
  have hcircle : (l1 - t) ^ 2 + (l2 - W) ^ 2 = W ^ 2 := by
    have hsq : ‖i - l‖ ^ 2 = W ^ 2 := by
      rw [← hnorm_il]; exact him_norm_sq
    rw [hil_coords, norm_sq_basis u hu_norm] at hsq
    rw [show (l1 - t) ^ 2 + (l2 - W) ^ 2 = (t - l1) ^ 2 + (W - l2) ^ 2 by ring]
    exact hsq
  have hR0 : s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 + t ^ 2) - 2 * t * (1 - c) * l2 = 0 := by
    have h0 : (l1 - t) ^ 2 + (l2 - W) ^ 2 - W ^ 2 = 0 := by linarith [hcircle]
    have h0' : l1 ^ 2 - 2 * t * l1 + l2 ^ 2 - 2 * W * l2 + t ^ 2 = 0 := by
      ring_nf at h0 ⊢
      linarith
    calc s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 + t ^ 2) - 2 * t * (1 - c) * l2
        = s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 + t ^ 2) - 2 * (s * W) * l2 := by rw [hWrel]; ring
      _ = s * (l1 ^ 2 - 2 * t * l1 + l2 ^ 2 - 2 * W * l2 + t ^ 2) := by ring
      _ = 0 := by rw [h0']; ring
  obtain ⟨β, hRpar_eq⟩ := hRpar
  obtain ⟨α, hRline_eq⟩ := hRline
  obtain ⟨σ, hSpar_eq⟩ := hSpar
  obtain ⟨γ, hSline_eq⟩ := hSline
  let v : Plane := k - m
  have hKM : K - M = v := by dsimp [v, k, m]; module
  have hrv : R - B = β • v := by rw [hRpar_eq, hKM]; module
  have hrv_l : (R - B) - l = α • (m - l) := by
    have hML' : M - L = m - l := by dsimp [m, l]; module
    have hRL : R - L = α • (m - l) := by rw [hRline_eq, hML']; module
    rw [← hRL]; dsimp [l]; module
  have hsv : S - B = σ • v := by rw [hSpar_eq, hKM]; module
  have hsv_l : (S - B) - l = γ • (k - l) := by
    have hKL : K - L = k - l := by dsimp [k, l]; module
    have hSL : S - L = γ • (k - l) := by rw [hSline_eq, hKL]; module
    rw [← hSL]; dsimp [l]; module
  let X : ℝ := cross v (m - l)
  have hcross_lm : cross l m ≠ 0 := by
    have hlm_eq : cross l m = (1 - ρ) * (1 - τ) * cross (B - A) (C - A) := by
      rw [hl_eq, hm_eq, cross_add_left]
      rw [cross_smul_smul, cross_smul_smul, cross_self]
      rw [mul_zero, add_zero]
      rw [show cross (C - B) (A - B) = cross (B - A) (C - A) by
        simp only [cross, PiLp.sub_apply]; ring]
    rw [hlm_eq]
    have h1 : (1 - ρ) ≠ 0 := by linarith
    have h2 : (1 - τ) ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) hnc
  have hX_ne : X ≠ 0 := by
    intro hX0
    have hX0' : cross v (m - l) = 0 := hX0
    have hrv_cross : cross (R - B) (m - l) = 0 := by
      rw [hrv, cross_smul_left, hX0', mul_zero]
    have hrvl_cross : cross ((R - B) - l) (m - l) = 0 := by
      rw [hrv_l, cross_smul_left, cross_self, mul_zero]
    have hl_cross0 : cross l (m - l) = 0 := by
      have hsplit : l = (R - B) - ((R - B) - l) := by module
      conv_lhs => arg 1; rw [hsplit]
      rw [cross_sub_left, hrv_cross, hrvl_cross, sub_zero]
    have hlm0 : cross l m = 0 := by
      rw [cross_sub_right, cross_self, sub_zero] at hl_cross0
      exact hl_cross0
    exact hcross_lm hlm0
  have hβX : β * X = cross l m := by
    have h1 : cross ((R - B) - l) (m - l) = 0 := by
      rw [hrv_l, cross_smul_left, cross_self, mul_zero]
    have h2 : cross (β • v - l) (m - l) = 0 := by
      have hEq : β • v - l = (R - B) - l := by rw [hrv]
      rwa [hEq]
    rw [cross_sub_left, cross_smul_left] at h2
    have hlsub : cross l (m - l) = cross l m := by
      rw [cross_sub_right, cross_self, sub_zero]
    rw [hlsub] at h2
    have hXdef : cross v (m - l) = X := rfl
    rw [hXdef] at h2
    linarith
  have hσX : σ * X = cross l k := by
    have h1 : cross ((S - B) - l) (k - l) = 0 := by
      rw [hsv_l, cross_smul_left, cross_self, mul_zero]
    have h2 : cross (σ • v - l) (k - l) = 0 := by
      have hEq : σ • v - l = (S - B) - l := by rw [hsv]
      rwa [hEq]
    rw [cross_sub_left, cross_smul_left] at h2
    have hXk : cross v (k - l) = X := by
      have hkl : k - l = v + (m - l) := by dsimp [v]; module
      rw [hkl, cross_add_right, cross_self, zero_add]
    have hlk : cross l (k - l) = cross l k := by
      rw [cross_sub_right, cross_self, sub_zero]
    rw [hXk, hlk] at h2
    linarith
  have hv_coords : v = (t * (c - 1)) • u + (t * s) • perp u := by
    dsimp [v]; rw [hk_coords, hm_basis]; module
  have hm_l_coords : m - l = (t - l1) • u + (-l2) • perp u := by
    rw [hm_basis, hl_coords]; module
  have hcross_lm_eq : cross l m = -t * l2 := by
    rw [hl_coords, hm_coords, cross_basis u hu_norm l1 l2 t 0]
    ring
  have hcross_lk_eq : cross l k = t * (l1 * s - l2 * c) := by
    rw [hl_coords, hk_coords, cross_basis u hu_norm l1 l2 (t * c) (t * s)]
    ring
  have hv_dot : dot v v = 2 * t ^ 2 * (1 - c) := by
    rw [hv_coords, dot_basis u hu_norm]
    have hcs' : (c - 1) ^ 2 + s ^ 2 = 2 * (1 - c) := by
      have h1 : (c - 1) ^ 2 + s ^ 2 = (c ^ 2 + s ^ 2) + 1 - 2 * c := by ring
      rw [h1, hcs]; ring
    calc (t * (c - 1)) * (t * (c - 1)) + (t * s) * (t * s)
        = t ^ 2 * ((c - 1) ^ 2 + s ^ 2) := by ring
      _ = t ^ 2 * (2 * (1 - c)) := by rw [hcs']
      _ = 2 * t ^ 2 * (1 - c) := by ring
  have hX_coord : X = t * ((1 - c) * l2 - s * (t - l1)) := by
    dsimp [X]
    rw [hv_coords, hm_l_coords,
      cross_basis u hu_norm (t * (c - 1)) (t * s) (t - l1) (-l2)]
    ring
  have hkeyvec : cross l m * cross l k * dot v v + t ^ 2 * X ^ 2 = 0 := by
    have hE : ((1 - c) * l2 - s * (t - l1)) ^ 2 -
        2 * (1 - c) * l2 * (l1 * s - l2 * c) = 0 :=
      p5_poly t c s l1 l2 hs_ne hcs hR0
    rw [hcross_lm_eq, hcross_lk_eq, hv_dot, hX_coord]
    have hfac : (-t * l2) * (t * (l1 * s - l2 * c)) * (2 * t ^ 2 * (1 - c)) +
        t ^ 2 * (t * ((1 - c) * l2 - s * (t - l1))) ^ 2
        = t ^ 4 * (((1 - c) * l2 - s * (t - l1)) ^ 2 -
            2 * (1 - c) * l2 * (l1 * s - l2 * c)) := by ring
    rw [hfac, hE, mul_zero]
  have hrv_dot_sv : dot (R - B) (S - B) = β * σ * dot v v := by
    rw [hrv, hsv, dot_smul_left, dot_smul_right]; ring
  have hrv_sv_eq : dot (R - B) (S - B) = -t ^ 2 := by
    have hβσ : β * σ * X ^ 2 = cross l m * cross l k := by
      calc β * σ * X ^ 2 = (β * X) * (σ * X) := by ring
        _ = cross l m * cross l k := by rw [hβX, hσX]
    have hX2_mul : X ^ 2 * dot (R - B) (S - B) = -t ^ 2 * X ^ 2 := by
      rw [hrv_dot_sv]
      calc X ^ 2 * (β * σ * dot v v) = (β * σ * X ^ 2) * dot v v := by ring
        _ = cross l m * cross l k * dot v v := by rw [hβσ]
        _ = -t ^ 2 * X ^ 2 := by linarith [hkeyvec]
    have hX2_ne : X ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
    have hEq : X ^ 2 * dot (R - B) (S - B) = X ^ 2 * (-t ^ 2) := by
      rw [hX2_mul]; ring
    exact mul_left_cancel₀ hX2_ne hEq
  have hi_rv : dot i (R - B) = 0 := by rw [hrv, dot_smul_right, hi_v, mul_zero]
  have hi_sv : dot i (S - B) = 0 := by rw [hsv, dot_smul_right, hi_v, mul_zero]
  have hR_sub_I : R - I = (R - B) - i := by dsimp [i]; module
  have hS_sub_I : S - I = (S - B) - i := by dsimp [i]; module
  have hi_i : dot i i = t ^ 2 + W ^ 2 := by rw [dot_self_eq_norm_sq, hi_norm_sq]
  have hinner_pos : 0 < dot (R - I) (S - I) := by
    rw [hR_sub_I, hS_sub_I]
    have hcalc : dot ((R - B) - i) ((S - B) - i) = W ^ 2 := by
      have h1 : dot ((R - B) - i) ((S - B) - i) =
          dot (R - B) ((S - B) - i) - dot i ((S - B) - i) :=
        dot_sub_left (R - B) i ((S - B) - i)
      have h2 : dot (R - B) ((S - B) - i) =
          dot (R - B) (S - B) - dot (R - B) i :=
        dot_sub_right (R - B) (S - B) i
      have h3 : dot i ((S - B) - i) = dot i (S - B) - dot i i :=
        dot_sub_right i (S - B) i
      rw [h1, h2, h3, hrv_sv_eq, dot_comm (R - B) i, hi_rv, hi_sv, hi_i]
      ring
    rw [hcalc]
    exact sq_pos_of_ne_zero hW_ne
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hcross_mk
    have hkm : k = m := by dsimp [v] at hv0; exact sub_eq_zero.mp hv0
    rw [hkm, cross_self]
  have hv_dot_pos : 0 < dot v v := by
    rw [dot_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr hv_ne) 2
  have hβσ_neg : β * σ < 0 := by
    have h1 : β * σ * dot v v = -t ^ 2 := by
      rw [← hrv_dot_sv]; exact hrv_sv_eq
    by_contra hge
    have hge' : 0 ≤ β * σ := le_of_not_gt hge
    have hprod : 0 ≤ (β * σ) * dot v v := mul_nonneg hge' (le_of_lt hv_dot_pos)
    have ht2pos : 0 < t ^ 2 := pow_pos ht 2
    linarith
  have hσβ_ne : σ - β ≠ 0 := by
    intro h0
    have hEq : σ = β := by linarith
    rw [hEq] at hβσ_neg
    have : 0 ≤ β * β := mul_self_nonneg β
    linarith
  have hci_ne : cross v i ≠ 0 :=
    cross_ne_zero_of_dot_zero hv_ne hi_ne (by rw [dot_comm]; exact hi_v)
  have hcross_RS : cross (R - I) (S - I) = (σ - β) * cross v i := by
    rw [hR_sub_I, hS_sub_I, hrv, hsv]
    have h1 : cross (β • v - i) (σ • v - i) =
        cross (β • v) (σ • v - i) - cross i (σ • v - i) :=
      cross_sub_left (β • v) i (σ • v - i)
    have h2 : cross (β • v) (σ • v - i) =
        cross (β • v) (σ • v) - cross (β • v) i :=
      cross_sub_right (β • v) (σ • v) i
    have h3 : cross i (σ • v - i) = cross i (σ • v) - cross i i :=
      cross_sub_right i (σ • v) i
    have h4 : cross (β • v) (σ • v) = 0 := by
      rw [cross_smul_left, cross_smul_right, cross_self, mul_zero, mul_zero]
    have h5 : cross (β • v) i = β * cross v i := by rw [cross_smul_left]
    have h6 : cross i (σ • v) = σ * cross i v := by rw [cross_smul_right]
    have h7 : cross i i = 0 := cross_self i
    have h8 : cross i v = -cross v i := cross_anticomm i v
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  have hcross_RS_ne : cross (R - I) (S - I) ≠ 0 := by
    rw [hcross_RS]
    exact mul_ne_zero hσβ_ne hci_ne
  have hinner_pos' : 0 < ⟪R - I, S - I⟫ := by
    rw [← dot_eq_inner]; exact hinner_pos
  have hangle_lt : angleAt I R S < Real.pi / 2 := by
    unfold angleAt
    by_contra hle
    have hle' : Real.pi / 2 ≤ InnerProductGeometry.angle (R - I) (S - I) := le_of_not_gt hle
    have hnonpos : ⟪R - I, S - I⟫ ≤ 0 :=
      (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle).mpr hle'
    linarith
  have hangle_ne0 : angleAt I R S ≠ 0 := by
    intro h0
    unfold angleAt at h0
    rcases (InnerProductGeometry.angle_eq_zero_iff).mp h0 with ⟨_, r, hr, hy⟩
    have hzero : cross (R - I) (S - I) = 0 := by
      rw [hy, cross_smul_right, cross_self, mul_zero]
    exact hcross_RS_ne hzero
  have hangle_pos : 0 < angleAt I R S :=
    lt_of_le_of_ne (InnerProductGeometry.angle_nonneg (R - I) (S - I)) (Ne.symm hangle_ne0)
  exact ⟨hangle_pos, hangle_lt⟩

end Imo1998P5
