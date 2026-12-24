import Mathlib

open Filter Set
open scoped Pointwise Topology

namespace Erdos245

/--
Erdős Problem 245, 2-version (variant `erdos_245.variants.two` of Formal Conjectures).
Let A ⊆ ℕ be infinite with |A ∩ [1,N]| = o(N). Then
limsup_N |(A+A) ∩ [1,N]| / |A ∩ [1,N]| ≥ 2.
-/
theorem erdos_245_variants_two (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard := by
  sorry

end Erdos245
