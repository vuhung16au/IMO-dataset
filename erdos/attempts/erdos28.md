# Erdős 28 — attempt notes (2026-12-24)

Problem: https://www.erdosproblems.com/28  ($500)
**Outcome: not solved.** The Erdős–Turán conjecture on additive bases is open.

## Statement

If $A \subseteq \mathbb{N}$ and $A+A$ contains all but finitely many integers, then
$\limsup_n 1_A * 1_A(n) = \infty$.
FC: `FormalConjectures/ErdosProblems/28.lean`, `erdos_28 (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
limsup (fun n => (sumRep A n : ℕ∞)) atTop = ⊤`.

## State of the art (Dec 2026)

- Dirac (1951): $r_A(n)$ cannot be eventually constant. (parity argument)
- Erdős (1956): basis with $r_A(n)=\Theta(\log n)$.
- Grekos–Haddad–Helou–Pihko (2003): $\limsup r_A(n) \ge 6$;
  Borwein–Choi–Chu (2006): $\sup r_A(n) \ge 8$ (exhaustive tree search,
  $|E(7)| \approx 1.27\times10^{12}$ nodes; 65 G4s for a month). Still the record.
- Li–Zhang (Acta Arith. 225, 2026): density refinements, conditional criterion;
  FC issue #8287 proposes adding them.
- Tao (forum, 5 Apr 2026): a counterexample to #28 gives an example to #749 for
  every $\epsilon$; so at least one of #28/#749 is true.
- ProofAtlas has a large non-peer-reviewed "v12 packet-split" research packet,
  all routes still open.

## What I did

Formalised **Dirac's theorem** (PR #11731):
`erdos_28.variants.eventually_constant`: `(A + A)ᶜ.Finite → ¬ ∃ c, ∀ᶠ n, sumRep A n = c`.

Proof in `ZMod 2[[X]]`: let f = Σ_{a∈A} X^a. Then f² = Σ r_A(n) X^n and by Frobenius
(char 2) f² = expand₂ f has only even powers. If r_A=c eventually, odd n force c even;
then all coefficients of f vanish eventually, so A is finite and A+A is not cofinite.

Formalised lemmas: indicatorPS, frobenius_zmod2, indicatorPS_sq,
coeff_indicatorPS_sq_odd, coeff_indicatorPS, coeff_indicatorPS_sq_two_mul,
coeff_indicatorPS_sq_eq_sumRep. `lake build` passes, axioms standard.

This is a small known partial result — **not** progress to unboundedness. The gap:
Dirac only rules out "eventually constant"; Borwein–Choi–Chu need a trillion-node
computer search for "≤7"; nothing suggests a route to unboundedness.
