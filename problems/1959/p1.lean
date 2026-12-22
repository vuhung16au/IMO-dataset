/-
Copyright (c) 2020 Kevin Lacker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Lacker
-/

/-
Ported to the IMO-dataset from dwrensha/compfiles `Compfiles/Imo1959P1.lean`
at commit 9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0 (Apache-2.0).
Local edits: ProblemExtraction commands (`problem_file`, `problem`, `determine`, `snip`)
were converted to standard Lean (`theorem`, `abbrev`); theorem identifiers were normalized
where upstream had typos.  The mathematical content is otherwise unchanged.
Upstream proof source: https://github.com/leanprover-community/mathlib4/blob/master/Archive/Imo/Imo1959Q1.lean
-/

module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section


/-!
# International Mathematical Olympiad 1959, Problem 1.

Prove that the fraction `(21n+4)/(14n+3)` is irreducible for every
natural number `n`.
-/

namespace Imo1959P1


lemma calculation
    (n k : ℕ)
    (h1 : k ∣ 21 * n + 4)
    (h2 : k ∣ 14 * n + 3) :
    k ∣ 1 := by
  have h3 : k ∣ 2 * (21 * n + 4) := h1.mul_left 2
  have h4 : k ∣ 3 * (14 * n + 3) := h2.mul_left 3
  have h5 : 3 * (14 * n + 3) = 2 * (21 * n + 4) + 1 := by ring
  exact (Nat.dvd_add_right h3).mp (h5 ▸ h4)


/-
Since Lean doesn't have a concept of "irreducible fractions" per se,
we just formalize this as saying the numerator and denominator are
relatively prime.
-/
theorem imo1959_p1 : ∀ n : ℕ, Nat.Coprime (21 * n + 4) (14 * n + 3) :=
fun n => Nat.coprime_of_dvd' <| λ k _ h1 h2 => calculation n k h1 h2


end Imo1959P1
