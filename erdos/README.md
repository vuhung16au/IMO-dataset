# Erdős Problems — from contest proofs to research conjectures

A second track next to the IMO dataset: a reproducible queue of **Erdős problems
that are settled in the literature but have no machine-checked Lean proof**, built
from the [community database](https://github.com/teorth/erdosproblems) and the
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
Lean 4 statement repository.

The plan is in [`PLAN.md`](PLAN.md); the triaged first batch of five in
[`shortlist.md`](shortlist.md); the full generated table in [`queue.md`](queue.md).

## Snapshot (2026-12-24)

| | |
| ---: | :--- |
| Erdős problems in the DB | **1,221** |
| Formal Conjectures Erdős statements | **1,110** |
| settled in the literature | 132 |
| → formal_proof link exists (DB status stale) | 20 |
| → **external Lean proof** in plby/lean-proofs | **104** |
| → **true targets** (no known Lean proof) | **8** |
| DB says `formal_status = Lean` | 544 |

The queue definition (kept deliberately explicit, see `queue.md`):

```
target  = informal_state ∈ {proved, disproved, solved}
          and formal_state == unformalized
          and no FC formal_proof link
          and no external Lean proof candidate
```

An **external Lean proof** = a file `src/latest/ErdosProblems/Erdos{N}.lean` in
[plby/lean-proofs](https://github.com/plby/lean-proofs) with no real `sorry`
(comment-stripped) and no added `axiom`. The community DB's `formal_status`
does not know about this repo: **104 of the 132** "settled, unformalized"
problems are covered by it (43 of the 51 FC-statement-ready ones and all 61
without an FC statement). Statement match and a fresh build are *not* checked —
they are proof **candidates**, not verified results. After this check only
**8** targets remain: 108, 985, 293, 857, 212, 96, 216, 143.

Note: FC's `@[category research solved]` means **solved in the literature**, not
that a Lean proof exists. The `sorry` is usually still there. Conversely, 20
problems the DB still calls `unformalized` carry an FC `formal_proof using …`
link — those are DB-status follow-ups, not proving targets.

## Files

```
erdos/
  PLAN.md          plan that was agreed in chat (spec for this track)
  shortlist.md     first batch of 5 + runner-ups (manual triage, 2026-12-24)
  LEADS.md         external Lean proof leads for the last 8 (web search, unverified)
  ACTIONS.md       what was sent upstream (PRs, verification comments), 2026-12-24
  plby_sweep.md    #3998 sweep: 104 candidates, 43 FC-statement triage verdicts
  queue.md         generated: state table, classification, ranked batch A
  data/queue.json  1,221 rows: state, FC facts, classification, score
  data/erdosproblems_snapshot.json     teorth/erdosproblems snapshot (raw fields)
  data/formal_conjectures_index.json   per-problem FC statement index
  data/external_proofs.json            plby/lean-proofs index (has_sorry flag)
  data/sources.json                    commits + fetch date
  proofs/          per-target proof attempts (see proofs/README.md)
scripts/
  erdos_fetch.py   clone/refresh upstreams → erdos/data/*.json
  erdos_queue.py   join + classify + score → data/queue.json, queue.md
```

## Reproduce

```bash
# 1. refresh the two upstream shallow clones under .cache/upstream/ and write
#    the JSON snapshots (needs PyYAML; on macOS use /usr/bin/python3)
/usr/bin/python3 scripts/erdos_fetch.py

# 2. join, classify, score; write erdos/data/queue.json and erdos/queue.md
/usr/bin/python3 scripts/erdos_queue.py

# 3. consistency check (exits non-zero if queue.md is stale)
/usr/bin/python3 scripts/erdos_queue.py --check
```

Snapshots are committed, so steps 2–3 work offline.  Upstream commits for this
snapshot are in `data/sources.json`.

## How the score works

`queue.json` → `score` is a **screening heuristic only** (lower = look earlier),
computed by `score_target()` in `scripts/erdos_queue.py`: no prize
(+6); statement length buckets (+0–4); more than 2 theorems (+1–3); file length
(+0–3); `research open` flags (+2/+3); topic preference (number theory,
combinatorics, graph theory −1; analysis, geometry, probability, set theory
+1).  It only orders the manual triage; the five in `shortlist.md` were
hand-checked.

## Status (2026-12-24)

- **PR #11707** sent for Erdős 212 (negation + `research solved` + `formal_proof`
  link): <https://github.com/google-deepmind/formal-conjectures/pull/11707>.
  `check-changes` passes; `cla/google` fails until the account signs Google's CLA.
- **#96**: PR #8219 already exists; independent verification comment added.
- **#108**: lead valid at its pin, but needs an API port to current main.
- See [`ACTIONS.md`](ACTIONS.md) and [`LEADS.md`](LEADS.md).

## Next

See `shortlist.md`: after the external-proof check the first batch of five =
**108, 985, 857, 96, 212** (the other true targets: 293 needs its statement
written, 216 has 7 variants, 143 is a $500 prize problem with an open part).
Attempts are recorded under `proofs/<number>/`.

## Sources and attribution

- Status/prize/tags/OEIS: [`teorth/erdosproblems`](https://github.com/teorth/erdosproblems)
  (Apache-2.0), file `data/problems.yaml`, commit in `data/sources.json`.
- Lean statements: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
  (Apache-2.0), `FormalConjectures/ErdosProblems/{N}.lean`.
- External Lean proof candidates: [`plby/lean-proofs`](https://github.com/plby/lean-proofs)
  (Apache-2.0), `src/latest/ErdosProblems/Erdos{N}.lean` (Lean 4.33).
- Problem pages: <https://www.erdosproblems.com/{N}>.

Both snapshots are derivative works under Apache-2.0; see those repositories
for their NOTICE/AUTHORS files.
