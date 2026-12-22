/-
Copyright (c) 2024 David Renshaw. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Renshaw
-/

/-
Ported to the IMO-dataset from dwrensha/compfiles `Compfiles/Imo1984P2.lean`
at commit 9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0 (Apache-2.0).
Local edits: ProblemExtraction commands (`problem_file`, `problem`, `determine`, `snip`)
were converted to standard Lean (`theorem`, `abbrev`); theorem identifiers were normalized
where upstream had typos.  The mathematical content is otherwise unchanged.
-/

module

public import Mathlib.Tactic


@[expose] public section


/-!
# International Mathematical Olympiad 1984, Problem 2

Find a pair of positive integers a and b such that

 (i) ab(a + b) is not divisible by 7.
 (ii) (a + b)⁷ - a⁷ - b⁷ is divisible by 7⁷.
-/

namespace Imo1984P2

abbrev a : ℤ := 18
abbrev b : ℤ := 1

theorem imo1984_p2 :
    (0 < a) ∧ (0 < b) ∧
    (¬ 7 ∣ a * b * (a + b)) ∧
    7^7 ∣ (a + b)^7 - a^7 - b^7 := by
  decide


end Imo1984P2
