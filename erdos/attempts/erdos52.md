# Erdős 52 — attempt notes (2026-12-24)

Problem: https://www.erdosproblems.com/52  ($250), Erdős–Szemerédi sum-product conjecture:
for every ε>0, max(|A+A|, |AA|) ≫_ε |A|^{2−ε} for finite A ⊂ ℤ.

**Outcome: already solved (Dec 2026), not by me.** Two independent Lean 4 proofs exist:

1. **Alpöge–Anonymous–Claude, project-03** (Dec 12 2026; verified by A. Sutherland at
   https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html):
   `ErdosSzemeredi.Statement` = `ExplicitConstantsForm.ThreeSets ∧ ManyTerms`, a stronger
   quantitative statement over number fields (with tower constants); solution module
   `Statements.ErdosSzemerediProved`, 3736 modules / 501,576 lines; Sutherland reports all
   checks pass (some con-leche/con-ron step-limits on this target resolve in newer builds).
2. **jxzd123452/erdos-52-lean** → PALOMAR-2026-12-18-000108 (built on OpenAI Lean modules).
   FC PR #11595 (open) changes `erdos_52` to `research solved` with a formal_proof link.

Also: hexagon:2612.03037v1 (16 Dec 2026, Orton Thorpe, AI-generated) is a human-readable
exposition of the Alpöge proof (not independent mathematics).

Reliability notes: conjecture is false for A ⊂ ℝ (Bloom–Sawin–Schildkraut–Zhelezov) and
for small subsets of F_p; the integer statement is the one claimed proved here.

What I did: confirmed 52.lean unchanged since the bridge commit (dafc97c4 == main 5f2098d
by diff); the `8crsk/alpoge-fc-bridges` bridge `Erdos52EndToEnd.lean` has
`FC.Erdos52.erdos_52_statement` verbatim and derives it from Alpöge's Statement; added a
statement-side LGTM/verification comment to PR #11595. No new PR (status fix already in flight).
