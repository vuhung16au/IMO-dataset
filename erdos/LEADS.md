# External Lean proof leads for the last 8 targets

After the `plby/lean-proofs` check only 8 "true targets" were left:
108, 985, 293, 857, 212, 96, 216, 143.  A web search (2026-12-24) found
external Lean-formalisation leads for most of them.  **These leads are NOT
yet in the queue data** — they are unverified pointers (different repos,
different Lean/Mathlib versions, statement matching not checked, no build
replayed).  Treat them as "check before trying to prove".

| # | lead | what it claims / caveat |
| ---: | --- | --- |
| 108 | [JENW1N/complete-math-solutions `accepted/erdos108.lean`](https://github.com/JENW1N/complete-math-solutions/blob/main/accepted/erdos108.lean) | counterexample via arc graphs; `verification/erdos108.json` nearby |
| 985 | [77ig/erdos-985-finite-half](https://github.com/77ig/erdos-985-finite-half) | **finite half only**: 3 ≤ p ≤ 10000, Lean 4.35.0, pure-Init; the GRH part is not covered |
| 857 | [lluiseriksson/jsp-000710-weak-sunflower](https://github.com/lluiseriksson/jsp-000710-weak-sunflower) | clean-room Lean 4.31.0 formalization (Bucić–He–Lee 2026) |
| 212 | [dawncx0825/jsp-000196-erdos-212-lean](https://github.com/dawncx0825/jsp-000196-erdos-212-lean) | `erdos_212_neg`, Lean 4.34.1, 2026-12-13; uses `strong_bombieri_lang` from OAI's Lean library; [erdosproblems.ai note](https://erdosproblems.ai/wiki/library/distance_problems/an_2026_lean_proof_negative_answer_erdos_212) |
| 96 | [lkruer/erdos-96-97-proof](https://github.com/lkruer/erdos-96-97-proof) | "This project claims a formalised proof…"; also the [conjectures.io paper](https://conjectures.io/papers/erdos96.pdf) says accompanied by a Lean proof |
| 216 | [Theodore-Liu/erdos-216-lean](https://github.com/Theodore-Liu/erdos-216-lean), [cooldma/Math `Erdos216-horton`](https://github.com/cooldma/Math/tree/main/Erdos216-horton) | Horton part (`g(n)` does not exist for n ≥ 7); also `g(6)=30` has an ITP 2024 formalisation (EmptyHexagonLean) |
| 143 | [mapice/erdos-143-candidate-disproof](https://github.com/mapice/erdos-143-candidate-disproof) | a formalised **negative answer to the first question** (from erdosproblems.com/143's "recent developments") |
| 293 | no lead found | FC has no `erdos_293` theorem (statement work first) |

What this means: the "8 remaining" is an upper bound produced by the
DB + FC + plby checks; after these leads the queue may be **empty**.
Before any proof attempt, verify the lead: (i) does the repo actually
contain a theorem with the FC statement (not a variant) and no `sorry`?
(ii) does it build at its pinned toolchain? (iii) does it use any extra
axioms? (iv) is it already in FC/Palomar or plby?

If a lead is valid, the next action is not a proof but a **link PR**:

- FC: `@[formal_proof using lean4 at "<url>"]` + flip the category to
  `research solved` if it is still `research open` (96, 212 are mismatched),
- community DB: set `formal_status.state = Lean` (see its CONTRIBUTING),
- or just record it in `erdos/data/external_proofs.json` if the upstream
  link policy (Palomar) is not met.
