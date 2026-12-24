# Erdős 701 — Chvátal's conjecture — status (2026-12-24)

**Already solved (not by me).**

Problem: for a hereditary family F of subsets of a finite nonempty X, some x∈X has
|F'| ≤ |{A∈F : x∈A}| for every intersecting F' ⊆ F.
FC: `FormalConjectures/ErdosProblems/701.lean`, `erdos_701` — `category research solved`
with `formal_proof using lean4 at PALOMAR-2026-09-17-000004`.

Proof: **Chang, Liu, Liu**, *A proof of Chvátal's conjecture via a sharp correlation
inequality*, arXiv:2609.19123 (16 Sep 2026). They prove a sharp correlation inequality
for increasing Boolean functions; for antipodal g this gives
Cov(f,g) ≥ (1/4) min_i Inf_i[f], the FK3 correlation formulation of Chvátal's conjecture.
FC updated in PR #8588 (merged 2026-11-28); reference [CLL26] is in the file.

Other proofs/partials: Chvátal (1974) for the injective-down-set ("strongly hereditary")
version; Sterboul (1974); Frankl–Kupavskii (2023) covering number 2; Borg (2011) weighted.
A second Lean proof by dawncx0825 (issue #11056, PR #11191, open) is pending Palomar review;
statement and solved status unchanged.

Checked: FC main already has research solved + formal_proof; PR #8588 merged; the paper
abstract confirms the conjecture.
