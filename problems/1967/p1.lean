/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1967/P1.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1967P1` -> `Imo1967P1`; `public theorem main`
-> `public theorem imo_1967_p1`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

namespace Imo1967P1

/-- Points of the Euclidean plane, in Cartesian coordinates. -/
public abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coordinate dot product of two planar vectors. -/
@[expose] public def dot (u v : Plane) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt A B D` is `∠BAD`, `angleAt A D B` is `∠DAB`
(the angle at `A`), and `angleAt B A D` is `∠ABD`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The triangle `XYZ` is acute-angled: the dot products at all three vertices
are positive, so each of the three angles is strictly between `0` and `π/2`. -/
@[expose] public def acuteTriangle (X Y Z : Plane) : Prop :=
  0 < dot (Y - X) (Z - X) ∧
    0 < dot (X - Y) (Z - Y) ∧
      0 < dot (X - Z) (Y - Z)

/-- `X` lies in the parallelogram with consecutive vertices `A`, `B`, `D` and
`C = B + D - A`: `X = A + s • (B - A) + t • (D - A)` with `0 ≤ s, t ≤ 1`. -/
@[expose] public def inParallelogram (A B D X : Plane) : Prop :=
  ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    X = A + s • (B - A) + t • (D - A)

/-- The four closed disks of radius `1` with centres `A`, `B`, `C`, `D` cover
the parallelogram `ABCD`: every point of the parallelogram is at distance at
most `1` from at least one of the four centres. -/
@[expose] public noncomputable def covered (A B C D : Plane) : Prop :=
  ∀ X : Plane, inParallelogram A B D X →
    dist X A ≤ 1 ∨ dist X B ≤ 1 ∨ dist X C ≤ 1 ∨ dist X D ≤ 1

/-- Complete statement of IMO 1967 Problem 1.

`ABCD` is a parallelogram with `C = B + D - A` and side lengths `AB = a`,
`AD = 1`; the angle `∠BAD` equals `α`, and the triangle `ABD` is acute. The
four circles of radius `1` centred at `A`, `B`, `C`, `D` cover the
parallelogram if and only if `a ≤ cos α + √3 sin α`. Angles are measured in
radians. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C D : Plane, ∀ a α : ℝ,
    C = B + D - A →
    0 < a →
    dist A B = a →
    dist A D = 1 →
    angleAt A B D = α →
    acuteTriangle A B D →
    (covered A B C D ↔ a ≤ Real.cos α + Real.sqrt 3 * Real.sin α)

/-! ### Proof-stage auxiliary lemmas -/

open scoped RealInnerProductSpace

private lemma inner_eq_dot (u v : Plane) : ⟪u,v⟫ = dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, dotProduct, Fin.sum_univ_two]
  ring

private lemma dist_sq_dot (X Y : Plane) : dist X Y ^ 2 = dot (X-Y) (X-Y) := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
  simp [dot, Fin.sum_univ_two]
  ring

private lemma dot_sub_self (u v : Plane) :
    dot (u-v) (u-v) = dot u u+dot v v-2*dot u v := by
  simp [dot]
  ring

/-- Weighted mean of squared distances from an affine combination of the
three vertices differs from the corresponding weighted mean from `O` by
exactly the squared distance from that affine combination to `O`. -/
private lemma barycentricSq (A B D O X : Plane) (s t : ℝ)
    (hX : X = A+s • (B-A)+t • (D-A)) :
    (1-s-t)*dist X A^2+s*dist X B^2+t*dist X D^2+dist X O^2 =
    (1-s-t)*dist O A^2+s*dist O B^2+t*dist O D^2 := by
  subst X
  simp only [dist_sq_dot, dot, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Three disks of radius at most one centered at the triangle's vertices
cover the triangle whenever the vertices share such a circumradius. -/
private lemma coverTriangle (A B D O X : Plane) (R s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t ≤ 1)
    (hX : X = A+s • (B-A)+t • (D-A))
    (hOA : dist O A^2 = R) (hOB : dist O B^2 = R) (hOD : dist O D^2 = R)
    (hR : R ≤ 1) : dist X A ≤ 1 ∨ dist X B ≤ 1 ∨ dist X D ≤ 1 := by
  by_contra! hbad
  obtain ⟨hA,hB,hD⟩ := hbad
  have hA' : 1 < dist X A^2 := by simpa using (sq_lt_sq₀ zero_le_one dist_nonneg).2 hA
  have hB' : 1 < dist X B^2 := by simpa using (sq_lt_sq₀ zero_le_one dist_nonneg).2 hB
  have hD' : 1 < dist X D^2 := by simpa using (sq_lt_sq₀ zero_le_one dist_nonneg).2 hD
  have hwa := mul_nonneg (show 0 ≤ 1-s-t by linarith) (sub_nonneg.mpr hA'.le)
  have hwb := mul_nonneg hs (sub_nonneg.mpr hB'.le)
  have hwd := mul_nonneg ht (sub_nonneg.mpr hD'.le)
  have hstrict : 0 < (1-s-t)*(dist X A^2-1)+s*(dist X B^2-1)+t*(dist X D^2-1) := by
    by_cases hsp : 0 < s
    · have h := mul_pos hsp (sub_pos.mpr hB')
      linarith only [hwa,hwd,h]
    · by_cases htp : 0 < t
      · have h := mul_pos htp (sub_pos.mpr hD')
        linarith only [hwa,hwb,h]
      · have hs0 : s=0 := by linarith
        have ht0 : t=0 := by linarith
        rw [hs0,ht0]
        linarith
  have he := barycentricSq A B D O X s t hX
  rw [hOA,hOB,hOD] at he
  nlinarith only [he,hstrict,hR,sq_nonneg (dist X O)]

public theorem imo_1967_p1 : statement := by
  intro A B C D a α hC ha hAB hAD hα hAcute
  let u := B-A
  let v := D-A
  let b := a^2
  let d := dot u v
  have hb : 0 < b := by positivity
  have hu : dot u u = b := by
    change dot (B-A) (B-A) = a^2
    rw [← dist_sq_dot,dist_comm B A,hAB]
  have hv : dot v v = 1 := by
    change dot (D-A) (D-A) = 1
    rw [← dist_sq_dot,dist_comm D A,hAD]
    norm_num
  obtain ⟨hd, hAcB, hAcD⟩ := hAcute
  have hd0 : 0 < d := hd
  have hdB : d < b := by
    have he : dot (A-B) (D-B) = dot u u-dot u v := by
      simp [u,v,dot]
      ring
    rw [he,hu] at hAcB
    exact sub_pos.mp hAcB
  have hdD : d < 1 := by
    have he : dot (A-D) (B-D) = dot v v-dot u v := by
      simp [u,v,dot]
      ring
    rw [he,hv] at hAcD
    exact sub_pos.mp hAcD
  let g := b-d^2
  have hg : 0 < g := by
    have h := mul_pos hd0 (sub_pos.mpr hdD)
    dsimp [g]
    nlinarith only [h,hdB]
  -- Circumcenter in the affine coordinates of the parallelogram.
  let p := (b-d)/(2*g)
  let q := b*(1-d)/(2*g)
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hp_mul : 2*g*p = b-d := by
    dsimp [p]
    field_simp
  have hq_mul : 2*g*q = b*(1-d) := by
    dsimp [q]
    field_simp
  have hpq1 : p*b+q*d = b/2 := by
    dsimp [p,q]
    field_simp
    dsimp [g]
    ring
  have hpq2 : p*d+q = 1/2 := by
    dsimp [p,q]
    field_simp
    dsimp [g]
    ring
  have hsum : p+q < 1 := by
    have he : 2*g*(1-p-q) = d*(1+b-2*d) := by
      dsimp [g] at hp_mul hq_mul ⊢
      linear_combination -hp_mul-hq_mul
    have hh : 0 < d*(1+b-2*d) := mul_pos hd0 (by linarith)
    have h := pos_of_mul_pos_right (he ▸ hh) (show 0 ≤ 2*g by positivity)
    linarith
  let o := p • u+q • v
  let O := A+o
  let R := dot o o
  have hoU : dot o u = b/2 := by
    calc
      dot o u = p*dot u u+q*dot u v := by simp [o,dot,PiLp.smul_apply]; ring
      _ = b/2 := by rw [hu]; exact hpq1
  have hoV : dot o v = 1/2 := by
    calc
      dot o v = p*dot u v+q*dot v v := by simp [o,dot,PiLp.smul_apply]; ring
      _ = 1/2 := by rw [hv,mul_one]; exact hpq2
  have hR : R = p*b/2+q/2 := by
    calc
      R = p*dot o u+q*dot o v := by simp [R,o,dot,PiLp.smul_apply]; ring
      _ = _ := by rw [hoU,hoV]; ring
  have hRm : 4*g*R = b*(b+1-2*d) := by
    rw [hR]
    linear_combination b*hp_mul+hq_mul
  have hOA : dist O A^2 = R := by
    rw [dist_sq_dot]
    have he : O-A = o := by simp [O]
    rw [he]
  have hOB : dist O B^2 = R := by
    rw [dist_sq_dot]
    have he : O-B = o-u := by
      ext i
      simp [O,u]
      ring
    rw [he,dot_sub_self,hoU,hu]
    change R+b-2*(b/2)=R
    ring
  have hOD : dist O D^2 = R := by
    rw [dist_sq_dot]
    have he : O-D = o-v := by
      ext i
      simp [O,v]
      ring
    rw [he,dot_sub_self,hoV,hv]
    change R+1-2*(1/2)=R
    ring
  have hOC : dist O C^2 = R+2*d := by
    rw [dist_sq_dot]
    have he : O-C = o-u-v := by
      ext i
      simp [O,u,v,hC]
      ring
    rw [he]
    have he' : dot (o-u-v) (o-u-v) = dot o o+dot u u+dot v v+
        2*dot u v-2*dot o u-2*dot o v := by simp [dot]; ring
    rw [he',hu,hv,hoU,hoV]
    change R+b+1+2*d-2*(b/2)-2*(1/2)=R+2*d
    ring
  have cover_iff : covered A B C D ↔ R ≤ 1 := by
    constructor
    · intro hc
      have hO : inParallelogram A B D O :=
        ⟨p,q,hp.le,by linarith,hq.le,by linarith,by simp [O,o,u,v,add_assoc]⟩
      rcases hc O hO with hh | hh | hh | hh
      · have hh' : dist O A^2 ≤ 1 := by simpa using (sq_le_sq₀ dist_nonneg zero_le_one).2 hh
        linarith only [hOA,hh']
      · have hh' : dist O B^2 ≤ 1 := by simpa using (sq_le_sq₀ dist_nonneg zero_le_one).2 hh
        linarith only [hOB,hh']
      · have hh' : dist O C^2 ≤ 1 := by simpa using (sq_le_sq₀ dist_nonneg zero_le_one).2 hh
        linarith only [hOC,hh',hd0]
      · have hh' : dist O D^2 ≤ 1 := by simpa using (sq_le_sq₀ dist_nonneg zero_le_one).2 hh
        linarith only [hOD,hh']
    · intro hRle X hX
      obtain ⟨s,t,hs0,hs1,ht0,ht1,hX⟩ := hX
      by_cases hst : s+t ≤ 1
      · rcases coverTriangle A B D O X R s t hs0 ht0 hst hX hOA hOB hOD hRle with h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr h))
      · let Y := B+D-X
        have hY : Y = A+(1-s) • (B-A)+(1-t) • (D-A) := by
          ext i
          simp [Y,hX,PiLp.smul_apply]
          ring
        have hYA : dist Y A = dist X C := by
          apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
          rw [dist_sq_dot,dist_sq_dot]
          simp [Y,hC,dot]
          ring
        have hYB : dist Y B = dist X D := by
          apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
          rw [dist_sq_dot,dist_sq_dot]
          simp [Y,dot]
          ring
        have hYD : dist Y D = dist X B := by
          apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
          rw [dist_sq_dot,dist_sq_dot]
          simp [Y,dot]
          ring
        rcases coverTriangle A B D O Y R (1-s) (1-t) (by linarith) (by linarith)
          (by linarith) hY hOA hOB hOD hRle with h|h|h
        · exact Or.inr (Or.inr (Or.inl (hYA ▸ h)))
        · exact Or.inr (Or.inr (Or.inr (hYB ▸ h)))
        · exact Or.inr (Or.inl (hYD ▸ h))
  -- Convert the squared circumradius criterion to the stated trigonometric bound.
  have huN : ‖u‖ = a := by change ‖B-A‖=a; rw [← dist_eq_norm,dist_comm B A,hAB]
  have hvN : ‖v‖ = 1 := by change ‖D-A‖=1; rw [← dist_eq_norm,dist_comm D A,hAD]
  have hcos : Real.cos α = d/a := by
    rw [← hα]
    change Real.cos (InnerProductGeometry.angle u v) = d/a
    rw [InnerProductGeometry.cos_angle,inner_eq_dot,huN,hvN,mul_one]
  have hacos : a*Real.cos α=d := by rw [hcos]; field_simp
  have hcos2 : b*(Real.cos α)^2=d^2 := by
    calc
      b*(Real.cos α)^2=(a*Real.cos α)^2 := by dsimp [b]; ring
      _ = d^2 := by rw [hacos]
  have hsin0 : 0 ≤ Real.sin α := by
    rw [← hα,angleAt]
    exact InnerProductGeometry.sin_angle_nonneg _ _
  have hidentity := Real.sin_sq_add_cos_sq α
  have hgSin : g = b*(Real.sin α)^2 := by
    calc
      g = b-b*(Real.cos α)^2 := by dsimp [g]; rw [hcos2]
      _ = _ := by linear_combination -b*hidentity
  have hsin2 : 0 < (Real.sin α)^2 := pos_of_mul_pos_right (hgSin ▸ hg) hb.le
  have hsin : 0 < Real.sin α := lt_of_le_of_ne hsin0 (sq_pos_iff.mp hsin2).symm
  have hRadiusMul : 4*(Real.sin α)^2*R = b+1-2*d := by
    apply mul_left_cancel₀ hb.ne'
    calc
      b*(4*(Real.sin α)^2*R) = 4*g*R := by rw [hgSin]; ring
      _ = _ := hRm
  have hRiff : R ≤ 1 ↔ b+1-2*d ≤ 4*(Real.sin α)^2 := by
    have hh : 0 < 4*(Real.sin α)^2 := by positivity
    constructor
    · intro h
      rw [← hRadiusMul]
      simpa using mul_le_mul_of_nonneg_left h hh.le
    · intro h
      rw [← hRadiusMul] at h
      exact le_of_mul_le_mul_left (by simpa using h) hh
  have hDiff : 0 ≤ a-Real.cos α := by
    have he : a*(a-Real.cos α)=b-d := by dsimp [b]; nlinarith only [hacos]
    have hh := pos_of_mul_pos_right (he ▸ sub_pos.mpr hdB) ha.le
    exact hh.le
  have hs3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hPoly : b+1-2*d-4*(Real.sin α)^2 =
      (a-Real.cos α)^2-(Real.sqrt 3*Real.sin α)^2 := by
    rw [mul_pow,hs3]
    dsimp [b]
    nlinarith only [hacos,hidentity]
  rw [cover_iff,hRiff]
  calc
    b+1-2*d ≤ 4*(Real.sin α)^2 ↔
        (a-Real.cos α)^2 ≤ (Real.sqrt 3*Real.sin α)^2 := by
      constructor <;> intro hh <;> linarith only [hh,hPoly]
    _ ↔ a-Real.cos α ≤ Real.sqrt 3*Real.sin α := sq_le_sq₀ hDiff (by positivity)
    _ ↔ a ≤ Real.cos α+Real.sqrt 3*Real.sin α := by constructor <;> intro hh <;> linarith

end Imo1967P1
