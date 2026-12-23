/-
Ported from vuhung16au/fpt-deekseek (IMO-Collections),
`maths/IMO-Collections/lean4/IMO1987/P2.lean`, commit f20261750f660e80531de75f211f588a4eba8547.
IMO-Collections is the dataset author's private companion formalization
project; used here with the author's permission under the dataset's
Apache-2.0 license.

Local edits: namespace `IMO1987P2` -> `Imo1987P2`; `public theorem main`
-> `public theorem imo_1987_p2`; this provenance header added.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Module

namespace Imo1987P2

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

/-- `X` lies on the line through `P` and `Q`. -/
@[expose] public def onLine (P Q X : Plane) : Prop :=
  ∃ t : ℝ, X = P + t • (Q - P)

/-- `X` lies strictly inside the segment with endpoints `P` and `Q`. -/
@[expose] public def onOpenSegment (X P Q : Plane) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ X = (1 - t) • P + t • Q

/-- The non-oriented angle `∠XVY`, in radians, with the vertex `V` as the
first argument. Thus `angleAt A B L` is `∠BAL` and `angleAt A L C` is
`∠LAC`. -/
@[expose] public noncomputable def angleAt (V X Y : Plane) : ℝ :=
  InnerProductGeometry.angle (X - V) (Y - V)

/-- The triangle `ABC` is acute-angled and non-degenerate: all three
dot products at the vertices are positive, and the points are not collinear. -/
@[expose] public def acuteTriangle (A B C : Plane) : Prop :=
  noncollinear A B C ∧
    0 < dot (B - A) (C - A) ∧
      0 < dot (A - B) (C - B) ∧
        0 < dot (A - C) (B - C)

/-- `O` is the circumcentre of the non-degenerate triangle `ABC`: it is
equidistant from `A`, `B`, and `C`. -/
@[expose] public noncomputable def isCircumcenter (O A B C : Plane) : Prop :=
  noncollinear A B C ∧
    dist O A = dist O B ∧ dist O B = dist O C

/-- `N` lies on the ray from `A` through `L`, strictly beyond `L`. -/
@[expose] public def onRayBeyond (A L N : Plane) : Prop :=
  ∃ t : ℝ, 1 < t ∧ N = A + t • (L - A)

/-- `K` is the foot of the perpendicular from `L` to the line `AB`. -/
@[expose] public def isFoot (K L A B : Plane) : Prop :=
  onLine A B K ∧ dot (L - K) (B - A) = 0

/-- The (non-oriented) area of the triangle `PQR`. -/
@[expose] public noncomputable def areaTriangle (P Q R : Plane) : ℝ :=
  |cross (Q - P) (R - P)| / 2

/-- The (non-oriented) area of the quadrilateral `AKNM`, with vertices in the
order `A, K, N, M`, computed by the shoelace formula along the diagonal `AN`. -/
@[expose] public noncomputable def areaQuadrilateral (A K N M : Plane) : ℝ :=
  |cross (K - A) (N - A) + cross (N - A) (M - A)| / 2

/-- Complete statement of IMO 1987 Problem 2.

`ABC` is an acute triangle with circumcentre `O`. The interior bisector of
`∠BAC` meets `BC` at `L` and meets the circumcircle again at `N`; thus `L`
is strictly inside `BC`, `angleAt A B L = angleAt A L C` (the two halves of
`∠BAC`), and `N` lies on the ray from `A` through `L` beyond `L` at the
circumradius from `O`. The points `K` and `M` are the feet of the
perpendiculars from `L` to `AB` and `AC`. The conclusion is that the areas of
quadrilateral `AKNM` and triangle `ABC` are equal. -/
@[expose] public noncomputable def statement : Prop :=
  ∀ A B C O L K M N : Plane,
    acuteTriangle A B C →
    isCircumcenter O A B C →
    onOpenSegment L B C →
    angleAt A B L = angleAt A L C →
    onRayBeyond A L N →
    dist N O = dist O A →
    isFoot K L A B →
    isFoot M L A C →
    areaQuadrilateral A K N M = areaTriangle A B C

end Imo1987P2

open scoped RealInnerProductSpace

namespace Imo1987P2

private lemma dot_comm (u v : Plane) : dot u v = dot v u := by
  simp [dot]; ring

private lemma norm_sq_eq_dot (u : Plane) : ‖u‖ ^ 2 = dot u u := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [dot, sq]

private lemma inner_eq_dot (u v : Plane) : inner ℝ u v = dot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dot, dotProduct, Fin.sum_univ_two]
  ring

private lemma cross_decomp (e u v : Plane) :
    dot e e * cross u v = dot e u * cross e v - cross e u * dot e v := by
  simp [dot, cross]; ring

private lemma dot_decomp (e u v : Plane) :
    dot e e * dot u v = dot e u * dot e v + cross e u * cross e v := by
  simp [dot, cross]; ring

private lemma lagrange_cross (u v : Plane) :
    dot u u * dot v v - dot u v * dot u v = (cross u v) ^ 2 := by
  simp [dot, cross]; ring

private lemma sin_angle_mul_norm (u v : Plane) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = |cross u v| := by
  have h := InnerProductGeometry.sin_angle_mul_norm_mul_norm u v
  rw [inner_eq_dot, inner_eq_dot, inner_eq_dot] at h
  rw [lagrange_cross u v, Real.sqrt_sq_eq_abs] at h
  exact h

private lemma cos_angle_mul_norm (u v : Plane) :
    Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = dot u v := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
  rwa [inner_eq_dot] at h

private lemma dist_sq_eq_dot (x y : Plane) : dist x y ^ 2 = dot (x - y) (x - y) := by
  rw [dist_eq_norm, norm_sq_eq_dot]

private lemma dot_lin_right (u v w : Plane) (r s : ℝ) :
    dot u (r • v + s • w) = r * dot u v + s * dot u w := by
  simp [dot]; ring

private lemma cross_lin_right (u v w : Plane) (r s : ℝ) :
    cross u (r • v + s • w) = r * cross u v + s * cross u w := by
  simp [cross]; ring

private lemma dot_lin_left (u v w : Plane) (r s : ℝ) :
    dot (r • u + s • v) w = r * dot u w + s * dot v w := by
  simp [dot]; ring

private lemma cross_lin_left (u v w : Plane) (r s : ℝ) :
    cross (r • u + s • v) w = r * cross u w + s * cross v w := by
  simp [cross]; ring

private lemma angle_relations {e b c : Plane} {t : ℝ}
    (he : e ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ht0 : 0 < t) (ht1 : t < 1) (he_decomp : e = (1 - t) • b + t • c)
    (hbcpos : 0 < dot b c)
    (hbc_cross : cross b c ≠ 0)
    (hang : InnerProductGeometry.angle b e = InnerProductGeometry.angle e c) :
    dot e b / ‖b‖ = dot e c / ‖c‖ ∧
      cross e b / ‖b‖ = - cross e c / ‖c‖ ∧
      dot e e = 2 * (dot e b / ‖b‖) * ‖b‖ * ‖c‖ / (‖b‖ + ‖c‖) ∧
      0 < dot e b / ‖b‖ ∧ cross e b / ‖b‖ ≠ 0 := by
  have hsb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hse_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have hsb_ne : ‖b‖ ≠ 0 := ne_of_gt hsb_pos
  have hsc_ne : ‖c‖ ≠ 0 := ne_of_gt hsc_pos
  have hse_ne : ‖e‖ ≠ 0 := ne_of_gt hse_pos
  have hEb_eq : dot e b = (1 - t) * (‖b‖ ^ 2) + t * dot b c := by
    rw [dot_comm e b, he_decomp, dot_lin_right, ← norm_sq_eq_dot]
  have hEc_eq : dot e c = (1 - t) * dot b c + t * (‖c‖ ^ 2) := by
    rw [dot_comm e c, he_decomp, dot_lin_right, ← norm_sq_eq_dot, dot_comm c b]
  have hEb_pos : 0 < dot e b := by
    rw [hEb_eq]
    have hsb2 : 0 < ‖b‖ ^ 2 := pow_pos hsb_pos 2
    nlinarith
  have hEc_pos : 0 < dot e c := by
    rw [hEc_eq]
    have hsc2 : 0 < ‖c‖ ^ 2 := pow_pos hsc_pos 2
    nlinarith
  have hNb_eq : cross e b = -t * cross b c := by
    rw [he_decomp, cross_lin_left]
    simp [cross]
    ring
  have hNc_eq : cross e c = (1 - t) * cross b c := by
    rw [he_decomp, cross_lin_left]
    have hcc : cross c c = 0 := by simp [cross]; ring
    rw [hcc]
    ring
  have hNb_ne : cross e b ≠ 0 := by
    rw [hNb_eq]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt ht0)) hbc_cross
  -- cosine equality
  have hcos_eq : Real.cos (InnerProductGeometry.angle b e) =
      Real.cos (InnerProductGeometry.angle e c) := by rw [hang]
  have hEb_cos : dot e b = Real.cos (InnerProductGeometry.angle b e) * (‖b‖ * ‖e‖) := by
    rw [dot_comm e b, ← cos_angle_mul_norm b e]
  have hEc_cos : dot e c = Real.cos (InnerProductGeometry.angle e c) * (‖e‖ * ‖c‖) :=
    (cos_angle_mul_norm e c).symm
  have hρ : dot e b / ‖b‖ = dot e c / ‖c‖ := by
    rw [hEb_cos, hEc_cos, hcos_eq]
    field_simp [hsb_ne, hsc_ne]
  -- sine equality
  have hsin_eq : Real.sin (InnerProductGeometry.angle b e) =
      Real.sin (InnerProductGeometry.angle e c) := by rw [hang]
  have hNb_abs : |cross e b| =
      Real.sin (InnerProductGeometry.angle b e) * (‖b‖ * ‖e‖) := by
    have h1 : |cross b e| = Real.sin (InnerProductGeometry.angle b e) * (‖b‖ * ‖e‖) := by
      rw [← sin_angle_mul_norm b e]
    have h2 : cross b e = -cross e b := by simp [cross]; ring
    rw [← abs_neg (cross e b), ← h2]
    exact h1
  have hNc_abs : |cross e c| =
      Real.sin (InnerProductGeometry.angle e c) * (‖e‖ * ‖c‖) :=
    (sin_angle_mul_norm e c).symm
  have hratio_abs : |cross e b| / ‖b‖ = |cross e c| / ‖c‖ := by
    rw [hNb_abs, hNc_abs, hsin_eq]
    field_simp [hsb_ne, hsc_ne]
  -- linear relation from e = (1-t)b + t c
  have hNe : (1 - t) * cross e b + t * cross e c = 0 := by
    rw [hNb_eq, hNc_eq]
    ring
  have hnc_rel : cross e c = -((1 - t) / t) * cross e b := by
    have h1 : t * cross e c = -((1 - t) * cross e b) := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0
    calc cross e c = (t * cross e c) / t := by field_simp [htne]
      _ = (-((1 - t) * cross e b)) / t := by rw [h1]
      _ = -((1 - t) / t) * cross e b := by ring
  have hnc_abs : |cross e c| = ((1 - t) / t) * |cross e b| := by
    rw [hnc_rel, abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) ht0)]
  have ht_rel : t * ‖c‖ = (1 - t) * ‖b‖ := by
    have h := hratio_abs
    rw [hnc_abs] at h
    have hnb_abs_pos : 0 < |cross e b| := abs_pos.mpr hNb_ne
    have htpos : 0 < t := ht0
    have h1mt : 0 < 1 - t := by linarith
    field_simp [hsb_ne, hsc_ne, ne_of_gt htpos] at h
    nlinarith [h, hnb_abs_pos]
  have ht_formula : t = ‖b‖ / (‖b‖ + ‖c‖) := by
    have hsum_pos : 0 < ‖b‖ + ‖c‖ := by linarith
    field_simp [ne_of_gt hsum_pos]
    linarith [ht_rel]
  have hρb : dot e b = (dot e b / ‖b‖) * ‖b‖ := by
    field_simp [hsb_ne]
  have hρc : dot e c = (dot e b / ‖b‖) * ‖c‖ := by
    rw [hρ]
    field_simp [hsc_ne]
  have hEe_eq : dot e e = (1 - t) * dot e b + t * dot e c := by
    have h := congrArg (fun x : Plane => dot e x) he_decomp
    rw [h, dot_lin_right]
  have hEe_formula : dot e e = 2 * (dot e b / ‖b‖) * ‖b‖ * ‖c‖ / (‖b‖ + ‖c‖) := by
    rw [hEe_eq, hρb, hρc, ht_formula]
    have hsum_ne : ‖b‖ + ‖c‖ ≠ 0 := by linarith
    field_simp [hsum_ne]
    ring
  have hρ_pos : 0 < dot e b / ‖b‖ := div_pos hEb_pos hsb_pos
  have hσ_ne : cross e b / ‖b‖ ≠ 0 := div_ne_zero hNb_ne hsb_ne
  have hratio_t : (1 - t) / t = ‖c‖ / ‖b‖ := by
    have htne : t ≠ 0 := ne_of_gt ht0
    field_simp [htne, hsb_ne]
    linarith [ht_rel]
  have hσ : cross e b / ‖b‖ = - cross e c / ‖c‖ := by
    rw [hnc_rel, hratio_t]
    field_simp [hsb_ne, hsc_ne]
  exact ⟨hρ, hσ, hEe_formula, hρ_pos, hσ_ne⟩

private lemma dot_self_pos {u : Plane} (hu : u ≠ 0) : 0 < dot u u := by
  rw [← norm_sq_eq_dot]
  exact pow_pos (norm_pos_iff.mpr hu) 2

private lemma cross_comm_neg (u v : Plane) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma dot_sub_left (u v w : Plane) : dot (u - v) w = dot u w - dot v w := by
  simp [dot]; ring

private lemma dot_smul_left (r : ℝ) (u v : Plane) : dot (r • u) v = r * dot u v := by
  simp [dot]; ring

private lemma cross_smul_left (r : ℝ) (u v : Plane) : cross (r • u) v = r * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (r : ℝ) (u v : Plane) : cross u (r • v) = r * cross u v := by
  simp [cross]; ring

set_option maxHeartbeats 1000000 in
private lemma key {b c e o k m n : Plane} {t : ℝ}
    (hbc_nc : cross b c ≠ 0) (hbc_pos : 0 < dot b c)
    (ht0 : 0 < t) (ht1 : t < 1) (he_decomp : e = (1 - t) • b + t • c)
    (hang : InnerProductGeometry.angle b e = InnerProductGeometry.angle e c)
    (hNray : ∃ τ : ℝ, 1 < τ ∧ n = τ • e)
    (hNcirc : ‖n - o‖ = ‖o‖)
    (hO : 2 * dot o b = dot b b ∧ 2 * dot o c = dot c c)
    (hk_line : ∃ lam : ℝ, k = lam • b)
    (hk_perp : dot (e - k) b = 0)
    (hm_line : ∃ mu : ℝ, m = mu • c)
    (hm_perp : dot (e - m) c = 0) :
    |cross k n + cross n m| / 2 = |cross b c| / 2 := by
  have hb : b ≠ 0 := by
    intro h
    apply hbc_nc
    rw [h]
    simp [cross]
  have hc : c ≠ 0 := by
    intro h
    apply hbc_nc
    rw [h]
    simp [cross]
  have hsb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hsc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsb_ne : ‖b‖ ≠ 0 := ne_of_gt hsb_pos
  have hsc_ne : ‖c‖ ≠ 0 := ne_of_gt hsc_pos
  have he : e ≠ 0 := by
    intro he0
    have h : cross ((1 - t) • b + t • c) b = 0 := by
      rw [← he_decomp, he0]
      simp [cross]
    rw [cross_lin_left] at h
    have hbb : cross b b = 0 := by simp [cross]; ring
    have hcb : cross c b = -cross b c := by simp [cross]; ring
    rw [hbb, hcb] at h
    have h2 : t * cross b c = 0 := by linarith
    exact hbc_nc ((mul_eq_zero.mp h2).resolve_left (ne_of_gt ht0))
  have hs2pos : 0 < dot e e := dot_self_pos he
  obtain ⟨hρ_eq, hσ_eq, hEe_formula, hρ_pos, hσ_ne⟩ :=
    angle_relations (e := e) (b := b) (c := c) (t := t) he hb hc ht0 ht1
      he_decomp hbc_pos hbc_nc hang
  set ρ : ℝ := dot e b / ‖b‖ with hρdef
  set σ : ℝ := cross e b / ‖b‖ with hσdef
  have hρpos : 0 < ρ := by rw [hρdef]; exact hρ_pos
  have hρne : ρ ≠ 0 := ne_of_gt hρpos
  have hσne : σ ≠ 0 := by rw [hσdef]; exact hσ_ne
  have hEb : dot e b = ρ * ‖b‖ := by
    rw [hρdef]; field_simp [hsb_ne]
  have hEc : dot e c = ρ * ‖c‖ := by
    have hdiv : dot e c / ‖c‖ = ρ := hρ_eq.symm
    rw [← hdiv]; field_simp [hsc_ne]
  have hNb : cross e b = σ * ‖b‖ := by
    rw [hσdef]; field_simp [hsb_ne]
  have hNc : cross e c = -σ * ‖c‖ := by
    have h := hσ_eq
    have hmul : σ * ‖c‖ = -cross e c := by
      rw [h]
      field_simp [hsc_ne]
    linarith
  have hEe : dot e e = 2 * ρ * ‖b‖ * ‖c‖ / (‖b‖ + ‖c‖) := hEe_formula
  -- foot formulas
  obtain ⟨lam, hk_eq⟩ := hk_line
  have hlam : lam = ρ / ‖b‖ := by
    have hb2 : dot b b = ‖b‖ ^ 2 := (norm_sq_eq_dot b).symm
    have hperp := hk_perp
    rw [hk_eq, dot_sub_left, dot_smul_left] at hperp
    rw [hEb, hb2] at hperp
    have h1 : lam * ‖b‖ ^ 2 = ρ * ‖b‖ := by linarith
    rw [eq_div_iff hsb_ne]
    nlinarith [h1, hsb_pos]
  have hk : k = (ρ / ‖b‖) • b := by rw [hk_eq, hlam]
  obtain ⟨mu, hm_eq⟩ := hm_line
  have hmu : mu = ρ / ‖c‖ := by
    have hc2 : dot c c = ‖c‖ ^ 2 := (norm_sq_eq_dot c).symm
    have hperp := hm_perp
    rw [hm_eq, dot_sub_left, dot_smul_left] at hperp
    rw [hEc, hc2] at hperp
    have h1 : mu * ‖c‖ ^ 2 = ρ * ‖c‖ := by linarith
    rw [eq_div_iff hsc_ne]
    nlinarith [h1, hsc_pos]
  have hm : m = (ρ / ‖c‖) • c := by rw [hm_eq, hmu]
  -- circumcentre relations
  have hEq1 : 2 * (ρ * dot e o + σ * cross e o) = dot e e * ‖b‖ := by
    have h := hO.1
    have hde := dot_decomp e o b
    have hdotb : dot b b = ‖b‖ ^ 2 := (norm_sq_eq_dot b).symm
    have h1 : 2 * (dot e o * dot e b + cross e o * cross e b) = dot e e * dot b b := by
      rw [← hde, ← h]
      ring
    rw [hEb, hNb, hdotb] at h1
    have hdiv := congrArg (fun x : ℝ => x / ‖b‖) h1
    field_simp [hsb_ne] at hdiv
    ring_nf at hdiv ⊢
    exact hdiv
  have hEq2 : 2 * (ρ * dot e o - σ * cross e o) = dot e e * ‖c‖ := by
    have h := hO.2
    have hde := dot_decomp e o c
    have hdotc : dot c c = ‖c‖ ^ 2 := (norm_sq_eq_dot c).symm
    have h1 : 2 * (dot e o * dot e c + cross e o * cross e c) = dot e e * dot c c := by
      rw [← hde, ← h]
      ring
    rw [hEc, hNc, hdotc] at h1
    have hdiv := congrArg (fun x : ℝ => x / ‖c‖) h1
    field_simp [hsc_ne] at hdiv
    ring_nf at hdiv ⊢
    exact hdiv
  have hEo : 4 * ρ * dot e o = dot e e * (‖b‖ + ‖c‖) := by linarith
  have hEo_formula : dot e o = dot e e * (‖b‖ + ‖c‖) / (4 * ρ) := by
    rw [eq_div_iff (by positivity : 4 * ρ ≠ 0)]
    linarith
  -- ray point on the circumcircle
  obtain ⟨τ, hτ1, hn⟩ := hNray
  have hτne : τ ≠ 0 := by linarith
  have hτrel : τ * dot e e = 2 * dot e o := by
    have hsq : dot (n - o) (n - o) = dot o o := by
      have h := congrArg (fun r : ℝ => r ^ 2) hNcirc
      rw [norm_sq_eq_dot, norm_sq_eq_dot] at h
      simpa using h
    have hexp : dot (n - o) (n - o) = dot n n - 2 * dot n o + dot o o := by
      simp [dot]; ring
    rw [hexp] at hsq
    have hnn : dot n n = τ ^ 2 * dot e e := by
      rw [hn]; simp [dot]; ring
    have hno : dot n o = τ * dot e o := by
      rw [hn]; simp [dot]; ring
    rw [hnn, hno] at hsq
    have hsq2 : τ ^ 2 * dot e e - 2 * τ * dot e o = 0 := by linarith
    have hfac : τ * (τ * dot e e - 2 * dot e o) = 0 := by nlinarith
    have := (mul_eq_zero.mp hfac).resolve_left hτne
    linarith
  have hτ_formula : τ = (‖b‖ + ‖c‖) / (2 * ρ) := by
    have h1 : τ * dot e e = dot e e * ((‖b‖ + ‖c‖) / (2 * ρ)) := by
      rw [hτrel, hEo_formula]
      field_simp [hρne]
      ring
    have h2 : dot e e * τ = dot e e * ((‖b‖ + ‖c‖) / (2 * ρ)) := by
      rw [mul_comm (dot e e) τ]
      exact h1
    exact mul_left_cancel₀ (ne_of_gt hs2pos) h2
  have hτ_sc : τ = ‖b‖ * ‖c‖ / dot e e := by
    rw [hτ_formula, hEe]
    have hsum_ne : ‖b‖ + ‖c‖ ≠ 0 := by linarith
    field_simp [hρne, hsum_ne, hsb_ne, hsc_ne]
  -- cross products
  have hcke : cross b e = -σ * ‖b‖ := by
    rw [cross_comm_neg b e, hNb]
    ring
  have hckn : cross k n = -ρ * σ * τ := by
    rw [hk, hn, cross_smul_left, cross_smul_right, hcke]
    field_simp [hsb_ne]
  have hcnm : cross n m = -ρ * σ * τ := by
    rw [hn, hm, cross_smul_left, cross_smul_right, hNc]
    field_simp [hsc_ne]
  have hcbc : cross b c = -2 * ρ * σ * ‖b‖ * ‖c‖ / dot e e := by
    have h := cross_decomp e b c
    rw [hEb, hEc, hNb, hNc] at h
    rw [eq_div_iff (ne_of_gt hs2pos)]
    nlinarith [h]
  have hsum : cross k n + cross n m = -2 * ρ * σ * τ := by
    rw [hckn, hcnm]
    ring
  rw [hsum, hcbc, hτ_sc]
  have harg : -2 * ρ * σ * (‖b‖ * ‖c‖ / dot e e) =
      -2 * ρ * σ * ‖b‖ * ‖c‖ / dot e e := by ring
  rw [harg]


public theorem imo_1987_p2 : statement := by
  intro A B C O L K M N hAcute hCirc hLseg hAng hRay hNcirc hKfoot hMfoot
  have hbc_nc : cross (B - A) (C - A) ≠ 0 := hAcute.1
  have hbc_pos : 0 < dot (B - A) (C - A) := hAcute.2.1
  obtain ⟨t, ht0, ht1, hLdef⟩ := hLseg
  have he_decomp : L - A = (1 - t) • (B - A) + t • (C - A) := by
    rw [hLdef]
    module
  have hang : InnerProductGeometry.angle (B - A) (L - A) =
      InnerProductGeometry.angle (L - A) (C - A) := hAng
  have hNray' : ∃ τ : ℝ, 1 < τ ∧ N - A = τ • (L - A) := by
    obtain ⟨τ, hτ1, hNdef⟩ := hRay
    exact ⟨τ, hτ1, by rw [hNdef]; abel⟩
  have hNcirc' : ‖(N - A) - (O - A)‖ = ‖O - A‖ := by
    have h := hNcirc
    rw [dist_eq_norm, dist_eq_norm] at h
    have h1 : N - O = (N - A) - (O - A) := by abel
    rwa [h1] at h
  have hOb : 2 * dot (O - A) (B - A) = dot (B - A) (B - A) := by
    have h := hCirc.2.1
    rw [dist_eq_norm, dist_eq_norm] at h
    have h1 : O - B = (O - A) - (B - A) := by abel
    rw [h1] at h
    have hsq : dot (O - A) (O - A) =
        dot ((O - A) - (B - A)) ((O - A) - (B - A)) := by
      have h2 := congrArg (fun r : ℝ => r ^ 2) h
      rw [norm_sq_eq_dot, norm_sq_eq_dot] at h2
      exact h2
    have hexp : dot ((O - A) - (B - A)) ((O - A) - (B - A)) =
        dot (O - A) (O - A) - 2 * dot (O - A) (B - A) + dot (B - A) (B - A) := by
      simp [dot]; ring
    rw [hexp] at hsq
    linarith
  have hOc : 2 * dot (O - A) (C - A) = dot (C - A) (C - A) := by
    have h := hCirc.2.2
    rw [dist_eq_norm, dist_eq_norm] at h
    have h1 : O - B = (O - A) - (B - A) := by abel
    have h2 : O - C = (O - A) - (C - A) := by abel
    rw [h1, h2] at h
    have hsq : dot ((O - A) - (B - A)) ((O - A) - (B - A)) =
        dot ((O - A) - (C - A)) ((O - A) - (C - A)) := by
      have h2' := congrArg (fun r : ℝ => r ^ 2) h
      rw [norm_sq_eq_dot, norm_sq_eq_dot] at h2'
      exact h2'
    have hexp1 : dot ((O - A) - (B - A)) ((O - A) - (B - A)) =
        dot (O - A) (O - A) - 2 * dot (O - A) (B - A) + dot (B - A) (B - A) := by
      simp [dot]; ring
    have hexp2 : dot ((O - A) - (C - A)) ((O - A) - (C - A)) =
        dot (O - A) (O - A) - 2 * dot (O - A) (C - A) + dot (C - A) (C - A) := by
      simp [dot]; ring
    rw [hexp1, hexp2] at hsq
    linarith [hOb]
  have hk_line : ∃ lam : ℝ, K - A = lam • (B - A) := by
    obtain ⟨lam, hKdef⟩ := hKfoot.1
    exact ⟨lam, by rw [hKdef]; abel⟩
  have hk_perp : dot ((L - A) - (K - A)) (B - A) = 0 := by
    have h := hKfoot.2
    have h1 : L - K = (L - A) - (K - A) := by abel
    rwa [h1] at h
  have hm_line : ∃ mu : ℝ, M - A = mu • (C - A) := by
    obtain ⟨mu, hMdef⟩ := hMfoot.1
    exact ⟨mu, by rw [hMdef]; abel⟩
  have hm_perp : dot ((L - A) - (M - A)) (C - A) = 0 := by
    have h := hMfoot.2
    have h1 : L - M = (L - A) - (M - A) := by abel
    rwa [h1] at h
  have hkey := key (b := B - A) (c := C - A) (e := L - A) (o := O - A)
    (k := K - A) (m := M - A) (n := N - A) (t := t)
    hbc_nc hbc_pos ht0 ht1 he_decomp hang hNray' hNcirc' ⟨hOb, hOc⟩
    hk_line hk_perp hm_line hm_perp
  simpa [areaQuadrilateral, areaTriangle] using hkey

end Imo1987P2
