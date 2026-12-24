# Erdős 159 — attempt notes (2026-12-24)

Problem: https://www.erdosproblems.com/159  ($100) — Ramsey numbers R(C_4, K_n).

**Outcome: not solved.** Open.

## Statement

∃ c>0, C>0: R(C4, K_n) ≤ C n^{2−c}.
FC: `FormalConjectures/ErdosProblems/159.lean`, `erdos_159` (research open).

## State (Dec 2026)

- Record bounds: n^{3/2}/(log n)^{3/2} ≪ R(C4, K_n) ≪ n²/(log n)².
  Upper: Szemerédi (cited in EFRS78 [Er78]); lower: Spencer [Sp77].
- Equivalent form: any C4-free graph on N vertices has independence number
  ≥ N^{1/2+δ} for some δ>0. Known α ≳ √N log N; constructions give α ≤ N^{2/3+o(1)}.
- erdosproblemaday has 4 partial #159 submissions (Dec 2026): R(C4,K11) ≤ 42
  conditional on Lange–Livinsky–Radziszowski + ex(40,C4)=127 (Kawane, Dec 6-7);
  small lower-bound graphs (Volokitin, Dec 10); a Lean equivalence girth≥5
  form (Ivaj, Dec 22). None solves the exponent question.
- Checked: no 2026 arXiv/Hexagon claim on R(C4,K_n); Bradač 2605.28793 improves
  r(s,k) for cliques (not this); OpenAI's cycle–clique theorem
  (R(C_m,K_n)=(m−1)(n−1)+1 for m≥n) is a different regime (m≥n, not fixed 4).
- Caveat: page last edited Mar 2026; no "recent developments" section.

## What I did

Added the two known bounds as FC variants (PR #11755):
`erdos_159.variants.upper_bound`, `erdos_159.variants.lower_bound`, plus
the [EFRS78] reference. `sorry` proofs, `research solved` category.
No proof attempt of n^{2−c} itself: the known approach (Szemerédi: C4-free ⇒
α ≳ N log d/d, d=√N ⇒ α ≳ √N log N) only gives the log² saving it came from;
a power saving needs a new independence-number bound for C4-free graphs.
