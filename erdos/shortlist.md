# First batch — 5 Erdős targets (re-triaged 2026-12-24)

Source: `erdos/data/queue.json` (snapshot 2026-12-24), built by
`scripts/erdos_queue.py`. Selection rules are in [PLAN.md](PLAN.md) §3.

> **Read [LEADS.md](LEADS.md) first.** A web search after this shortlist was
> written found external Lean-formalisation leads for 7 of these 8 targets too.
> If those leads check out, the queue is empty — verify before proving.

## The queue changed: an external-proof check was added

First pass (DB + FC only): 132 "settled, no Lean proof" → **51 batch A**
(FC statement exists) + 61 batch B (no FC statement).

Then we checked a third source: **[plby/lean-proofs](https://github.com/plby/lean-proofs)**
(Lean 4.33 proofs of Erdős problems, `src/latest/ErdosProblems/Erdos{N}.lean`).
It covers **104 of the 132** targets — 43 batch A + all 61 batch B — with **no
real `sorry`** (after comment stripping) and no added `axiom`.

```
132 settled, DB says unformalized
 -20 FC formal_proof link       (DB stale)
-104 plby/lean-proofs candidate (DB stale)
=  8 true targets              (all batch A)
```

The 8: **108, 985, 293, 857, 212, 96, 216, 143**.

Caveats: (a) `plby` proofs are candidates — statement match and a fresh build
were not checked here; (b) the DB's `formal_status` field is stale for all 104 +
20; (c) the check is only as good as the source list (other external repos may
exist); (d) 20 targets were removed on 2026-12-24 by this check, so the queue
is a snapshot, not a verdict.

**The five below are from the 8 true targets.** 293 is not among them: its FC
file (110 lines) contains only definitions and test lemmas — there is no
`erdos_293` theorem yet, so it is **statement work first**. 216 (7 theorems,
several variants, geometry) and 143 (a $500 prize problem with an open
sub-part) are held back.

---

## 1. Erdős #108 — chromatic number vs. girth (disproved)

- **Statement (FC, `erdos_108`):**
  `¬ ∀ r ≥ 4, ∀ k ≥ 2, ∃ f, ∀ G (chromaticNumber G ≥ f), ∃ H ≤ G, girth H ≥ r ∧ chromaticNumber H ≥ k`.
  The answer is **no for r ≥ 5**; r = 4 was proved by Rödl (1977).
- **Literature:** question of Erdős–Hajnal; the negative answer for r ≥ 5 has a
  2026 exposition by Nguyen–Walczak; f(5,3) = ∞.
- **FC file:** `FormalConjectures/ErdosProblems/108.lean` — 52 lines, 1 theorem,
  `@[category research solved]`; no prize.
- **Why chosen:** top of the remaining screening ranking; a single disproved
  theorem; recent exposition; graph API (SimpleGraph, girth, chromaticNumber)
  already in mathlib.
- **Watch:** quantification over `SimpleGraph V` and `Subgraph`; the 2026
  construction is probabilistic/combinatorial, not obviously short.
- **First Lean step:** read the exposition; check whether the counterexample
  for r = 5 is explicit/finite before starting.

## 2. Erdős #985 — a prime primitive root below p

- **Statement (FC, `erdos_985`):**
  `∀ p, p.Prime → p ≠ 2 → ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p − 1`.
  Also `erdos_985.variants.two_three_five_primitive_root` (Heath-Brown).
- **Literature:** MTT16 under GRH + finite check for p ≤ 2791; the generalised
  Riemann hypothesis is now proved (2026), making MTT16 unconditional.
- **FC file:** `FormalConjectures/ErdosProblems/985.lean` — 65 lines, 2 theorems,
  `@[category research solved]`; no prize.
- **Why chosen:** clean number-theory statement in `ZMod p`, `orderOf`,
  `Nat.Prime` — all mathlib API; shares ground with the primitive-root variant.
- **Watch:** this is an analytic number-theory theorem (GRH for Dirichlet
  L-functions + computation); the statement is far easier than the proof.
- **First Lean step:** check `orderOf`/`ZMod` API; formalise the finite check
  only as an API lemma if interesting.

## 3. Erdős #857 — sunflower bound (Bucić–He–Lee)

- **Statement (FC, `erdos_857`):**
  `∀ k ≥ 3, ∃ c > 0, ∀ᶠ n, (m n k : ℝ) ≤ (2 − c) ^ n`, where `m n k` is the
  minimal sunflower-forcing family size on `Fin n` (defined in the FC file).
  Variant `erdos_857.variants.asymptotic` is `research open`.
- **Literature:** Bucić, He, Lee (2026): `m(n,k) ≪ (2 − 1/(16k³))^n` for k ≥ 3.
- **FC file:** `FormalConjectures/ErdosProblems/857.lean` — 74 lines, 2 theorems.
- **Why chosen:** combinatorics; the sunflower forcing size `m` is defined in
  the FC file itself (`Set (Fin n)` families; `IsSunflower`), so the statement
  is self-contained; a concrete exponential bound (not an asymptotic equality).
- **Watch:** the proof is a recent research argument (sunflower method);
  `sInf` over `ℕ` + `Finset.ncard` coercions; the open asymptotic variant
  must not be touched.
- **First Lean step:** inspect the definitions and `IsSunflower` API; try the
  trivial `m n k ≤ 2^n` (all families) to get the statement shape.

## 4. Erdős #96 — convex-polygon unit distances (disproved)

- **Statement (FC, `erdos_96`):**
  `(fun n ↦ (maxConvexUnitDistances n : ℝ)) =O[atTop] fun n ↦ (n : ℝ)`
  — the conjecture is **false**: there are convex n-gons with ≫ n log log n
  unit-distance pairs (formalised disproof claimed on the problem page).
- **Literature:** DB says `disproved` (2026); **FC still says
  `@[category research open]`** — a status mismatch to fix together with the
  proof.
- **FC file:** `FormalConjectures/ErdosProblems/96.lean` — 70 lines, 2 theorems.
- **Why chosen:** clean geometry statement; the disproof is claimed to be
  formalised already somewhere on the problem page (follow the link).
- **Watch:** the statement uses `ConvexIndep`, `unitDistNum`,
  `maxConvexUnitDistances` — check the definitions are the intended ones; the
  FC category is stale; the "formalised proof" link should be checked for a
  Lean file before starting.
- **First Lean step:** open the "recent developments" link on
  erdosproblems.com/96 and see whether the claimed formalisation can be
  linked into FC as a `formal_proof` (there is no FC link, hence it is a
  target).

## 5. Erdős #212 — dense rational-distance set (disproved)

- **Statement (FC, `erdos_212`):**
  `∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast`
  — is there a dense subset of ℝ² with all pairwise distances rational?
  DB says **disproved** (Bombieri–Lang makes the rational-distance results
  unconditional: a rational distance set in general position must be finite).
- **Literature:** resolution via Bombieri–Lang (2026, per the problem page).
- **FC file:** `FormalConjectures/ErdosProblems/212.lean` — 39 lines, 1 theorem,
  **FC says `research open`** (stale).
- **Why chosen:** shortest remaining statement (84 chars) in geometry/distances;
  same mismatch fix as #96.
- **Watch:** Bombieri–Lang is extremely deep (definitely not a first proof);
  the statement's `u.Pairwise` includes the diagonal (`c₁ = c₂`) — check whether
  `dist c c = 0 ∈ range Rat.cast` is harmless; status category is stale.
- **First Lean step:** confirm the disproof is not already a one-line
  contradiction from the statement; then treat it as a status fix +
  statement-quality review, not a proof attempt.

---

## Remaining true targets (not in the five)

| # | score | state | why not now |
| ---: | ---: | --- | --- |
| 293 | 3 | solved | FC file has **no** `erdos_293` theorem (only definitions + test lemmas) → statement work first; unit fractions / v(k) |
| 216 | 9 | disproved | 7 theorems/variants (`g4=5`, `g5=10`, Horton g(k) doesn't exist…) → statement triage needed |
| 143 | 12 | solved | **$500 prize**; `parts.ii` is `research open`; one of the claimed answers may be a 2026 formalised negative answer → status is unsettled |

## What the first pass picked (now externally proved)

`69, 1024, 245, 402, 108` were the first shortlist. All but 108 are in the
plby/lean-proofs list (no real `sorry`): e.g. `Erdos245.lean` (Freiman's
theorem, packaged from 8 modules), `Erdos69.lean` (elementary six-term
cancellation), `Erdos1024.lean` (Phelps–Rödl), `Erdos402.lean`.
**They are no longer proving targets** — they moved to `external-lean-proof`.
Also checked and dropped from the first pass: 587 (plby has a complete
`erdos_587` + Nguyen–Vu variant; its only "sorry" was in a comment), 941, 79,
207, 439, 578, 722, 903, 985 was kept, 227, 471, 697, 985, 980, 999,
etc. — see the 104-id list in `queue.md`.

## Also in the snapshot, not targets

- **20 formal_proof-linked** (DB stale): 4, 81, 97, 131, 186, 223, 294, 297,
  304, 494, 504, 606, 633, 822, 910, 1005, 1015, 1042, 1130, 1166.
- **104 external-lean-proof** (plby/lean-proofs): see `queue.md`.
- **Status mismatches** (FC `research open`, DB settled): 81, 96, 212, 321,
  732, 910 — 96 and 212 are in the five; fix the category in the same PR.
- **0 batch B** — the 61 statement-less targets are all covered by plby files.

## Next action

1. **#108** — read the Nguyen–Walczak exposition; decide if the construction is
   finite.
2. **#985** — check mathlib `orderOf`/`ZMod` API and the MTT16 statement.
3. **#857** — inspect the FC sunflower definitions.
4. **#96 and #212** — first fix the stale `research open` category and chase the
   "formalised proof" links on the problem pages: they may be linkable as
   `formal_proof` (then they leave the queue too).

*The five are a triage decision, not a claim of tractability. Every one is a
research theorem; the shortest path is likely a partial result first.*
