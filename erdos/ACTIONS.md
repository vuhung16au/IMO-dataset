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

## 2026-12-24 — remaining leads verified; PRs #11716, #11717, #11718, #11719

All three remaining leads verified by subagents (statement match, build,
axioms). PRs sent, both checks green (check-changes, cla/google) on all.

| # | PR | lead (commit) | verdict | what was linked |
| ---: | --- | --- | --- | --- |
| 216 | [#11717](https://github.com/google-deepmind/formal-conjectures/pull/11717) | Theodore-Liu/erdos-216-lean `28cf8dd` | VALID: main `erdos_216` + `variants.horton` + `variants.g4`; NOT g5/g6 | Solution.lean L19, L22, L25 |
| 143 | [#11718](https://github.com/google-deepmind/formal-conjectures/pull/11718) | mapice/erdos-143-candidate-disproof `a3af684` | VALID for the negation of `parts.ii` only | `Erdos143/RealConclusion.lean#L55` (`realConclusion_proved`) |
| 857 | [#11719](https://github.com/google-deepmind/formal-conjectures/pull/11719) | lluiseriksson/jsp-000710-weak-sunflower `dfbe9239` | VALID: `WeakSunflower.erdos_857`, namespace `rfl` bridge only | `Sunflower/Transfer.lean#L778` |

Details:

- **216**: lead on the same Lean 4.36.0/mathlib v4.36.0; 18266 jobs, 56 s;
  `#print axioms` standard for all three; composite check `type_of% @Erdos216.erdos_216 :=
  @Erdos216.Horton.erdos_216_proof` passes. lead `Defs.lean:42,48` = FC's
  definitions. g5/g6_exists/g6 are not formalised by the lead (no links).
  cooldma/Math Erdos216-horton is PARTIAL (its own `GeneralPosition`
  definition, not FC's `cardSet`).
- **143**: lead pinned Lean 4.24.0, mathlib f897ebcf; build 3339 jobs with
  warningAsError; 319 audit roots; `#print axioms` standard. `realConclusion_proved`
  gives ∃A ⊆ [2,∞) rational with the separation property and ¬Summable (ENNReal sum = ⊤).
  Its `Original` pred differs from `WellSeparatedSet`; a bridge
  (`.cache/upstream/leads/erdos143-verify/Bridge.lean`) derives
  `¬ ∀ A, WellSeparatedSet A → Summable …`. PR restates `parts.ii` as the
  negation and flips `research open` → `research solved`; fixes issue #10577.
  `parts.i`/`parts.iii` untouched.
- **857**: lead pinned Lean 4.31.0 / mathlib v4.31.0; `lake build Sunflower.Audit`
  2270 jobs, 0 warnings; 9 audit lines standard axioms; no sorry/axiom. Same
  definition bodies but in namespace `WeakSunflower`; a bridge compiles
  `Erdos857Check.m n k = WeakSunflower.m n k := rfl` and transfers
  `WeakSunflower.erdos_857`. `variants.asymptotic` (open) untouched.

Now five open PRs from this session (all with signed CLA):
11707 (212), 11716 (108), 11717 (216), 11718 (143), 11719 (857).

## 2026-12-24 (evening) — "quick win" follow-up: #11401 → redirected to #239

- **#11401 (833)**: already covered by open PR #11356 (Palomar entry
  PALOMAR-2026-12-22-000163 → TWildberger/erdos-833-hypergraph-degree, pinned
  934f05d). No separate PR; commented on #11401.
- **#10846 (1126)**: stale — `Erdos1126.erdos_1126` is already fully proved
  in-repo (no sorry; axioms = standard) and `research solved`. A
  `formal_proof using formal_conjectures` self-link is rejected by FC's
  `conditional_formal_proof` linter (a `formal_proof`-annotated statement must
  be exactly `by sorry` in-repo). Commented on the issue; reverted the edit.
- **Redirect**: #5125 (Erdős 239 status mismatch) — clean plby link.
  PR **#11723**: adds `formal_proof using lean4 at` → plby/lean-proofs
  Erdos239.lean#L1617 (commit 8822f7d), docstring note, Palomar linter
  disabled on the declaration. Statement text identical to FC's; plby file has
  no sorry. `lake build FormalConjectures.ErdosProblems.«239»` success.
  check-changes + cla/google pass, review required.
- Candidate scan of the 23 unlinked status issues: PRs already in flight for
  833 (#11356), 800 (#11071), 716 (#9138), 433 (#8383), 623 (#8764), 321
  (#11074), 1207 (#9968). 659 & 694 are conditional proofs (not clean links).
  1126/1193 already proved in-repo. Remaining clean: 239 (used), 144, 994,
  405 (plby formulation differs — classification of solutions), 1177/906
  repo-solved but DB open (not our repo), 37, 8.

## 2026-12-24 late — #3998 plby sweep triage + #6918

- Added `scripts/erdos_plby_sweep.py` → `erdos/plby_sweep.md`,
  `erdos/data/plby_sweep.json`, `erdos/data/plby_sweep_verdicts.json`.
- 104 `external-lean-proof`: 43 have an FC statement (triaged), 61 have no FC
  statement (statement work first).
- Verdicts over the 43: **33 equiv-bridge**, **8 different**, **1 link-sent**
  (69, PR #11724), **1 blocked** (245). No other definitional-equality (rfl)
  matches after the check; a few near ones (587 variants.nguyen_vu,
  1140 after ¬¬Finite) need a rewrite/`simp` bridge.
- **PR #11724 (69)**: rfl-identical (`ω` = `ArithmeticFunction.cardDistinctFactors`);
  `formal_proof using lean4` → plby Erdos69.lean#L48, commit 8822f7d; category
  is `textbook`, so no Palomar opt-out needed. Build passes.
- 245 blocked: rfl-identical but its plby proof closure imports AINTLIB
  HasseWeil with sorrys (as in the merged #6068's "not linked on purpose").
- **PR #11725 (#6918, OpenQuantumProblems/13)**: set
  `mutuallyUnbiasedBases_dim6.answer := 3`, `research open` → `research solved`
  (question value), docstring remark updated to cite OAI26b + the independent
  re-implementations in the issue thread; no formal_proof (not Lean-formalised).
  `lake build` passes.

## 2026-12-24 late (2) — plby sweep: 4 more links in PR #11726

- **#11726**: formal_proof links + checked bridges for
  `erdos_1140` (`not_erdos_1140`, Good = Erdos1140Prop, simp),
  `erdos_587.variants.nguyen_vu` (nthRoot_of_nonneg rewrite),
  `erdos_591` (`erdos_591_counterexample.1`, ω^(ω^2) abbreviation), and
  `erdos_908` (`erdos_908_measurable`; predicate bodies unfold, needs
  `open MeasureTheory`).  All four bridges checked in FC context;
  `lake build` passes; Palomar linter disabled per declaration.
- Sweep verdicts now: link-sent 5 (69 via #11724 + 1140,587,591,908 via #11726),
  equiv-bridge 29, different 8, blocked 1 (245).

## 2026-12-24 late (3) — #6448 / #4927 known-solutions sweep

- #4927 is CLOSED.
- #6448: 14 unchecked items. Against current main (5f2098d): **11 already
  `research solved`** (stale checkboxes: TxGraffiti 2, 906, Kourovka 20.76,
  Bugeaud 10.6, 700 parts.ii, 872 prime_question, 1063 better_upper, 289,
  105 sub_four, 263 parts.ii, 270 variants.linear). **3 items / 4 declarations
  still open, all already claimed by open PRs**: 160 better_upper+better_lower
  (#8284 approved, #9325), Green 44 (#8125), 269 variants.rational (#8501,
  #6522). Commented on #6448; `viewerCanUpdate:false` so checkboxes not edited.
- Bonus: #6591 "open statements with known solutions 3" is also open (23
  unchecked); a crude check says ~10 of its files still contain a
  `research open` declaration. Next sweep candidate.

## 2026-12-24 late (4) — #6918 follow-up

- PR #11725 still open, no reviews/comments; #7550 (docstring-only, keeps open)
  also still open.
- Posted a decision-prompt comment on #6918 pointing at the two competing PRs
  (#11725 = accept computer-assisted answer → research solved; #7550 = keep
  open). Asked maintainers to pick a direction.

## 2026-12-24 late (5) — #6918: new independent proof cited

- Found Cárdenes Wuttig–Tindall, arXiv:2611.06917 (4 Nov 2026): topology of
  order-6 complex Hadamard matrices classifies all MUB triples ⇒ no four MUBs,
  independent proof of μ(6)=3.  Partial Lean formalisation:
  OIerYangJZ/mub6-triples-lean (triple classification under H1–H3 +
  NoQuartetThroughFourierFamily, not unconditional → no formal_proof attr).
- PR #11725 updated (commit 8672999): added [CW26], [Ya26] refs + remark;
  commented on PR and on #6918.  Build passes.

## 2026-12-24 late (6) — #151/#104: OpenAI Dec-2026 Lean proofs → PR #11728

- Found: openai/math commit 0a7d702 (Dec 2026) Lean-proves Schanuel +
  transcendence statements; A. Sutherland verification
  https://math.mit.edu/~drew/schanuel/ (2026-12-19) says challenge statements
  match FC at dafc97c4 and all checks pass.  Bridges page derives 29 more FC
  declarations (13 Transcendental, 6 Irrational, 8 ClassicalABC, 1 OddZeta,
  1 FourExponentials) + piTower_transcendental (not in FC).
- **PR #11728** (branch fix/wikipedia-transcendence-openai-2026-12): marks 5
  FC decls research solved + formal_proof links (openai/math 0a7d702):
  schanuel_conjecture (Schanuel.lean#L12), algebraicIndependent_e_pi
  (EulerPi.lean#18), exp_exp_transcendental (Powers.lean#21),
  four_exponentials_conjecture (#31), two_pow_three_pow_transcendental (#37).
  lake build 4 modules passes; check-changes + CLA pass.
- Comments on #151 and #104 with the verification links and the 29-bridge
  follow-up.

## 2026-12-24 late (7) — #4896/#4923 misformalization audit sweep

- Verified both audit issues against main 5f2098d; posted status comments.
- #4923: fixed by #5794 (409 parts.iii), #5023/#6072 (A211417), #5233 (A111291),
  #5231/#6513 (A109074); 539 has open PR #7457 (adds quantitative bound only).
  Still present: self-answer `question value` items 33,329,348,422,539,789 —
  per CONTRIBUTING these trivial answers are explicitly out of scope.
- #4896: every body item fixed (incl. 357 by #8500 on Dec 15); #4258 and #4660
  merged; still-open blockers #4866 (needs DiscreteTopology Λ) and #3588
  (190.lean no longer has the 3-term HasRainbowAP issue).

## 2026-12-24 late (8) — Erdos 142 "white whale" attempt

- Did NOT solve the asymptotic formula (open, $10k).
- Numerical probe from OEIS A003002: c(N)=(log(N/r3))^2/logN rises 0.46->0.69 up to
  N=211 (Behrend-lower constant needs 2.153); log-log fit gives exponent ~1.16.
  Notes: erdos/attempts/erdos142.md.
- Proved+formalised boundary case -> **PR #11729** (branch feat/erdos-142-boundary-values):
  `erdos_142.variants.boundary`: for k>=3, N<2k-1, r k N = if N<k then N else N-1.
  Helpers ap_d_eq_one, isAPOfLengthFree_Icc_of_lt, isAPOfLengthFree_empty,
  isAPOfLength_Icc_self.  lake build passes; check-changes+CLA pass.

## 2026-12-24 late (9) — Erdos 28 attempt

- Did NOT solve the Erdos–Turan additive-basis conjecture (open, $500).
- **PR #11731**: formalised Dirac (1951) `erdos_28.variants.eventually_constant`
  — (A+A) cofinite ⇒ sumRep A is not eventually constant — via ZMod 2[[X]]
  Frobenius parity.  New lemmas indicatorPS, frobenius_zmod2, indicatorPS_sq,
  coeff_indicatorPS_sq_odd, coeff_indicatorPS, coeff_indicatorPS_sq_two_mul,
  coeff_indicatorPS_sq_eq_sumRep.  lake build passes; check-changes+CLA pass.
- Notes: erdos/attempts/erdos28.md.

## 2026-12-24 late (10) — Erdos 52 already solved

- Found #52 solved Dec 2026: Alpöge–Anonymous–Claude project-03 Lean proof
  (`ErdosSzemeredi.Statement`, Sutherland-verified) + jxzd123452 Palomar proof.
  FC PR #11595 (open) marks erdos_52 research solved.
- Verified statement side (52.lean unchanged dafc97c4..5f2098d; 8crsk/alpoge-fc-bridges
  `Erdos52EndToEnd.lean` drops-in the same statement) and commented on #11595.
- Notes: erdos/attempts/erdos52.md. No new PR.

## 2026-12-24 late (11) — Erdos 159 attempt

- Not solved (open, $100). Record: n^{3/2}/(log n)^{3/2} ≪ R(C4,Kn) ≪ n²/(log n)².
- **PR #11755**: added erdos_159.variants.upper_bound (Szemerédi; EFRS78) and
  .lower_bound (Spencer 1977) as research solved variants, + [EFRS78] reference.
  lake build passes; check-changes+CLA pass.
- Notes: erdos/attempts/erdos159.md.

## 2026-12-24 late (12) — Erdos 701 (Chvatal) already solved

- Solved by Chang–Liu–Liu, arXiv:2609.19123 (16 Sep 2026); FC already
  research solved via PR #8588 (merged 2026-11-28, Palomar-2026-09-17-000004).
- A second Lean proof (dawncx0825) is pending: issue #11056, PR #11191.
- Notes: erdos/attempts/erdos701.md. No new PR.
