# Erdős Problems / Formal Conjectures — working plan

Status: **in progress** (saved 2026-12-24, after the IMO + Putnam Lean 4 work)
Owner: vuhung16au
Snapshot date of all counts: **2026-12-24**

This is the plan that was agreed in chat on 2026-12-24. It is the spec for the
`erdos/` track in this repository: a reproducible queue of Erdős problems that
are settled in the literature but have **no machine-checked Lean proof**, built
from the community database and the Google DeepMind Formal Conjectures (FC)
statement repository.

## The move

You have 1,221 Erdős problems, and the community database already tracks their
status. Do not formalize blindly — build a **join table** first:

```
state (proved / disproved / solved)  ×  has Lean proof?  ×  has FC statement?
```

as in `data/queue.json`.

Snapshot (2026-12-24) — 1,221 problems:

| state | count |
| --- | ---: |
| open | 486 |
| proved (Lean) | 268 |
| disproved (Lean) | 117 |
| open (Lean) | 82 |
| proved | 72 |
| solved (Lean) | 72 |
| solved | 32 |
| disproved | 28 |
| falsifiable / verifiable / not disprovable / decidable | 26 / 9 / 9 / 7 |
| not provable / independent | 4 / 4 |
| falsifiable (Lean) / not provable (Lean) / decidable (Lean) | 3 / 1 / 1 |

**The queue is 132 problems settled in the literature with no Lean proof:**
`proved` 72 + `solved` 32 + `disproved` 28.

- 71 of the 132 already have an FC statement (priority A — proof work only).
- 61 do not (priority B — formal statement work first).

Note: **#1–#100 is not the batch.** Within #1–#100 only 21 are
proved-without-Lean, and many are wide open. Queue by *state*, not by number.

## Step-by-step

### 1. Clone + build (day one)

```bash
git clone https://github.com/google-deepmind/formal-conjectures
lake exe cache get && lake build
```

- FC is on `leanprover/lean4:v4.36.0` (TauCeti + mathlib v4.36.0); this repo is
  on v4.37.1. Do **not** mix the two `lakefile`s: build FC in its own checkout.
- Pin the mathlib rev in a note. Record the FC commit for the snapshot.

### 2. Write the queue builder (`scripts/erdos_queue.py`)

For each id join:

- **state**: community DB `status.state`; the split fields
  `informal_status.state` and `formal_status.state` are authoritative
  (formal_status ∈ {Lean, unformalized});
- **FC statement**: `FormalConjectures/ErdosProblems/{id}.lean` — does the main
  theorem exist, which `@[category]` values does it carry
  (`research open` / `research solved` / `API` / `test` / `textbook`), how many
  `sorry`s, how long is the statement, any `formal_proof` attribute;
- **page**: topic tags, OEIS, prize, forum activity.

Queue fields (see schema in `data/queue.json`):

- `target`: informal state settled (proved/disproved/solved) **and**
  `formal_status == unformalized`;
- `priority`: `A` (FC statement exists) / `B` (needs statement);
- `score`: transparent triage score (lower = better; see below).

A `shortlist.md` is generated from the queue: top 20 scored + the first batch
of 5 hand-checked.

### 3. Triage to a first batch of 5

Rules, in order:

1. Start from the 132 "settled but no Lean proof" targets, prefer the 71 with
   an FC statement (priority A).
2. Prefer number theory / combinatorics / graph theory. Avoid analytic number
   theory first: #4 (large prime gaps) is a paper-length argument, #67 (Erdős
   discrepancy) has a heavy computational component.
3. Keep the informal proof ≤ ~1 page and mathlib-adjacent vocabulary
   (`Nat`, `Finset`, `Set`, `Asymptotics`).
4. Re-read the FC statement against the source before proving: quantifiers,
   finite/infinite variants, "eventually" (`∀ᶠ`), whether FC split it into
   several theorems.
5. Sanity candidates in that spirit: #294 and #304 (unit fractions), #245,
   #179 — check the page before committing.

Scoring (all heuristics, documented in the script): no prize; single main
theorem; `formalized == yes`; short main statement; preferred topics. Lower
score = better candidate.

### 4. The per-problem loop

1. Rewrite the paper proof in prose (`erdos/proofs/{id}/solution.tex`) with a
   dependency list — the IMO-style solution file.
2. `p.lean`: copy the FC statement, leave `sorry`, then prove incrementally.
   Keep helper lemmas local (e.g. in the same file) until proven.
3. `lake build`; then `#print axioms` — must show only `propext`,
   `Classical.choice`, `Quot.sound`. No `sorry`, no `axiom`, no
   `native_decide` surprises.
4. On success flip `@[category research open]` → `research solved` and add
   `@[formal_proof using lean4 at "<url>"]` (see FC's contribute guide).
   FC now also asks for a [Palomar](https://palomar-registry.org/) entry for a
   `formal_proof` link.
5. PR: one problem per PR, "Prove Erdős #N". Sign the Google CLA once, comment
   on the issue first.

### 5. Deliverables per batch of 10

- coverage table (`queue.json` → `coverage.md`): 132 targets, done count,
  median proof lines;
- `erdos/` dataset: 1,221 rows with state, FC link, your Lean proof link;
- a "how we picked" note (scoring rubric), reusable for other conjecture lists.

## Traps (read before the first PR)

- `open (Lean)` means **someone proved it in Lean but no human has signed
  off** — do not count it as a target.
- "proved" in the DB is a *literature state claim*, not a theorem statement.
  Always read the FC statement for fidelity. Statement-fix PRs
  ("misformalisations") are welcome and make a good warm-up.
- `solved` often means "the answer was determined" — the FC statement is
  usually a `question value` with a `…answer` definition, slightly more
  plumbing.
- FC `@[category research solved]` means **solved in the literature**, not
  that a Lean proof exists: the `sorry` may still be there. "formally solved"
  for FC's checker = solved category **and** a `formal_proof` attribute.
- Base your "no Lean proof" call on the DB `formal_status == unformalized`
  field (not on the joined `status` string, and not on FC's category alone).

## First-week target

Queue built, 5 ids chosen, 1 `sorry` replaced, 1 upstream PR. That is the
"we formalized Erdős #N" headline; repeat.

## Implementation status (this repository)

- [x] plan saved to `erdos/PLAN.md`
- [x] snapshots fetched (community DB + FC statements) — `scripts/erdos_fetch.py`
- [x] queue builder — `scripts/erdos_queue.py` → `data/queue.json`
- [x] external-proof check (`plby/lean-proofs`) — see "Update 2026-12-24"
- [x] shortlist — `erdos/shortlist.md`, first batch of 5 (revised)
- [ ] Lean proof for a first target — see `erdos/proofs/`
- [ ] upstream PR

## Update 2026-12-24 — external-proof check changed the queue

After building the queue (132 settled, 51 batch A), we checked a third source:
[`plby/lean-proofs`](https://github.com/plby/lean-proofs) —
`src/latest/ErdosProblems/Erdos{N}.lean`, a Lean 4.33 proof collection that the
community DB's `formal_status` does not reflect.

- It covers **104 of the 132** (43 of the 51 batch A + all **61** batch B), with
  no real `sorry` after comment-stripping and no `axiom` in the top-level files.
- After also removing the 20 FC `formal_proof` links, only **8 true targets**
  remain: **108, 985, 293, 857, 212, 96, 216, 143**.
- So `batch B` is now empty and the first shortlist (69, 1024, 245, 402, 108,
  plus 587, 941, 79, …) moved to `external-lean-proof`. The new first batch of
  five is **108, 985, 857, 96, 212**; 293 is statement-work (FC has no
  `erdos_293` theorem), 216 has 7 variants, 143 is a $500 prize problem.
- Caveats: a plby file is a proof *candidate* — statement match and a fresh
  build were not checked here. The check is only as good as the source list.
- Data: `erdos/data/external_proofs.json`; column `external_proof` in
  `queue.json`; classification `external-lean-proof` in `queue.md`.

This is exactly the "traps" problem the plan warned about: the DB's
`formal_status` is a snapshot, not the truth. The queue must be refreshed.
