# Actions (2026-12-24)

Log of what was actually sent upstream after the lead verification.

## #212 — PR sent: <https://github.com/google-deepmind/formal-conjectures/pull/11707>

- Lead verified: [`dawncx0825/jsp-000196-erdos-212-lean`](https://github.com/dawncx0825/jsp-000196-erdos-212-lean)
  @ `fb16a5c`, theorem `JSP196.erdos_212_neg` in `JSP196/Main.lean:17-19`.
  It is the literal negation of the FC statement
  `∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast`.
- Source scan (`JSP196/`, `Audit/`): no `sorry`, no added `axiom`. It imports
  `OAI.NumberTheory.Vojta.strong_bombieri_lang` from openai/math @ `0a7d702…`
  (a proved theorem there; the deep input).
- FC edit (one file, `FormalConjectures/ErdosProblems/212.lean`): negate the
  statement, `research open` → `research solved`, `formal_proof using lean4 at`
  the lead's pinned URL, docstring updated; Palomar linter disabled with the
  #8219 precedent. Fixes issue #10812.
- `lake env lean FormalConjectures/ErdosProblems/212.lean` (Lean 4.36.0):
  exit 0, only the expected `declaration uses 'sorry'` warning.
- CI: `check-changes` **pass**. `cla/google` **pass** after the user signed
  the CLA (2026-12-24). The rescan form at cla.developers.google.com is behind
  reCAPTCHA, so a programmatic POST gives 400; a PR comment and a close/reopen
  did not re-run the check; an **empty commit** (`b12ff22`, "chore: trigger CLA
  re-check after signing") pushed to the branch did — the check then passed.
- Local branch: `.cache/upstream/formal-conjectures` `fix/erdos-212-status`
  (commits `9808762` + empty `b12ff22`), pushed to the fork
  `vuhung16au/formal-conjectures`.
- State after CLA: OPEN, `mergeable`, `reviewDecision: REVIEW_REQUIRED`
  (needs maintainer review / workflow-approval for the rest of CI).

## #96 — verified, existing PR: <https://github.com/google-deepmind/formal-conjectures/pull/8219>

- PR #8219 (maugomez77) already does the negation + `formal_proof` link, so no
  duplicate PR was sent.
- Independent checks added as a comment: the lead repo
  [`lkruer/erdos-96-97-proof`](https://github.com/lkruer/erdos-96-97-proof)
  has a **successful** `Verify Lean proof` workflow on the pinned commit
  `90fd28e` (run 36377665350); `Proof.erdos_96_false` has exactly the needed
  type, with the FC definitions copied into `Erdos9697Complete.lean:36-66`;
  its axiom audit allows only `propext, Classical.choice, Quot.sound`.
- PR state: APPROVED, waiting for maintainers to approve the CI workflow run.

## #108 — PR sent: <https://github.com/google-deepmind/formal-conjectures/pull/11716>

- PR #11716: added a `formal_proof using lean4 at` link to
  `JENW1N/complete-math-solutions` `accepted/erdos108.lean#L1845` (pinned
  `caa0b07`), docstring updated, Palomar linter disabled (#8219 precedent).
  `check-changes` **pass**, `cla/google` **pass** (the signed CLA now carries
  over), state OPEN / REVIEW_REQUIRED.
- Port done locally: `.cache/upstream/leads/erdos108-current-check/Erdos108Current.lean`
  now **compiles against current FC (Lean 4.36.0)** with only
  `[propext, Classical.choice, Quot.sound]`. Fixes made:
  - `Finset.prod_le_prod` → `Finset.prod_le_prod₀` (2 sites; the 4.36
    ordered-ring refactor makes `MulLeftMono ℝ` no longer synthesise)
  - rewrote 3 `calc` blocks as explicit `have` chains to kill `whnf` timeouts
    (`finiteProb_card_ge_le`, `model_badColor_probability_le`,
    `model_fixed_size_density_probability_le`)
  - `modelLaterWeight_nonneg`: explicit `by_cases` + `modelDensity_nonneg I j`
  - membership projection `h.2.2` via `simp only [A, Set.mem_setOf_eq] at h`
  - `set_option maxHeartbeats 1000000` at the top (needed by the heavier
    proofs; kept).
  (`Erdos108Current.bak`/`.bak2` are the pre-fix snapshots; all under
  .cache, not tracked. Lead repo has no LICENSE field, so the port is not
  copied into this repo.)
- The PR body mentions the port exists; can be sent as a follow-up if
  maintainers want it in-repo.

## #108 — original lead details (before the PR)

- Lead [`JENW1N/complete-math-solutions`](https://github.com/JENW1N/complete-math-solutions)
  `accepted/erdos108.lean:1845`: `target : ¬ (fcTypeOfName% "Erdos108.erdos_108")`
  via `counterexample_family` (`:1798`).
- A pinned build of the lead was reproduced: Lean 4.33.1, mathlib
  `0df444a…`, 8896 jobs, `#print axioms Bounty.target = [propext,
  Classical.choice, Quot.sound]`.
- **Not drop-in**: compiling against current FC (Lean 4.36.0) fails with ~8
  API-drift errors (`Finset.prod_le_prod`, deprecated `girth_le_length`,
  several whnf timeouts). The contradiction is trivial — current FC already
  has `¬ P`; the lead's `target` is `¬ (True ↔ P)` — so the port is: restate
  `counterexample_family`'s conclusion as `¬P`, then `exact target
  (iff_true_intro hP)`.
- Needs a port PR. Next candidate after the #212 CLA.

## Other leads

- #857 — lead `lluiseriksson/jsp-000710-weak-sunflower` (Lean 4.31.
  clean-room): unverified.
- #216 — `Theodore-Liu/erdos-216-lean`, `cooldma/Math/Erdos216-horton`:
  unverified.
- #143 — `mapice/erdos-143-candidate-disproof`: unverified.
- #985 — only the finite half (`77ig/erdos-985-finite-half`): partial.
- #293 — no lead; FC has no `erdos_293` theorem (statement work first).

## 108 port follow-up — decided NOT to open a second PR (2026-12-24)

- Commented on #11716 with the port verification result.
- Decisions: FC CONTRIBUTING says longer in-repo proofs (>25–50 lines) are not
  to be included and should be hosted externally; the lead repo has no LICENSE
  so the ported code is not republished. `formal_proof` link already covers
  the proof; the port is recorded in `.cache` only.
- Path: .cache/upstream/leads/erdos108-current-check/Erdos108Current.lean
