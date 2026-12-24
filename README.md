---
license: apache-2.0
language:
- en
pretty_name: "IMO Dataset (1959–2026): Problems, Solutions & Verified Lean 4 Proofs"
tags:
- mathematics
- math
- olympiad
- imo
- lean4
- formal-proofs
- theorem-proving
- latex
task_categories:
- text-generation
- question-answering
size_categories:
- n<1K
configs:
- config_name: default
  data_files:
  - split: train
    path: data/train.parquet
---

# IMO Dataset (1959–2026): Problems, Solutions & Verified Lean 4 Proofs

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](LICENSE)
[![Problems: 404](https://img.shields.io/badge/problems-404-brightgreen.svg)](#dataset-at-a-glance)
[![Lean 4: v4.37.1](https://img.shields.io/badge/Lean%204-v4.37.1-blue.svg)](lean-toolchain)
[![Lean proofs: 404 verified](https://img.shields.io/badge/Lean%20proofs-404%20verified-success.svg)](#lean-4-verification)
[![Hugging Face](https://img.shields.io/badge/%F0%9F%A4%97%20Hugging%20Face-vuhung%2FIMO--dataset-yellow.svg)](https://huggingface.co/datasets/vuhung/IMO-dataset)
[![GitHub](https://img.shields.io/badge/GitHub-vuhung16au%2FIMO--dataset-181717.svg)](https://github.com/vuhung16au/IMO-dataset)

**404 IMO problems · 67 editions (1959–2026) · 404 LaTeX statements · 450 solutions · 404 verified Lean 4 proofs**

An Apache-2.0 dataset of every International Mathematical Olympiad problem from
**1959 to 2026**, pairing bare-LaTeX statements and rewritten, self-contained
solutions with machine-checked Lean 4 proofs, per-proof provenance, and
coverage reports.

- **Hugging Face:** [`vuhung/IMO-dataset`](https://huggingface.co/datasets/vuhung/IMO-dataset)
- **GitHub:** [`vuhung16au/IMO-dataset`](https://github.com/vuhung16au/IMO-dataset)
- **Release artifact:** [`data/train.parquet`](data/train.parquet) — 404 rows × 19 columns, 1.91 MiB (1,999,795 bytes)

## Contents

- [Overview](#overview)
- [Dataset at a glance](#dataset-at-a-glance)
- [Repository layout](#repository-layout)
- [Schema](#schema)
- [Usage](#usage)
- [Lean 4 verification](#lean-4-verification)
- [Sources, provenance & attribution](#sources-provenance--attribution)
- [Licensing](#licensing)
- [Limitations](#limitations)
- [Reproducing the dataset](#reproducing-the-dataset)
- [Citation](#citation)

## Overview

The **International Mathematical Olympiad (IMO)** is the world's oldest and most
prestigious pre-university mathematics competition. This dataset gathers all
**404 problems** from **67 editions** — 1959 through 2026, excluding the cancelled
1980 edition; 1960 and 1962 each contain 7 problems — and pairs each one with:

- a clean, bare-LaTeX **problem statement** (`problems/YYYY/pX.tex`);
- a **rewritten, self-contained solution** (`problems/YYYY/sX.tex`), keeping all
  distinct solutions under `\subsection*{Solution 1}`, `Solution 2`, …;
- for **all 404 problems (100%)**, a **sorry-free, axiom-audited Lean 4 proof**
  (`problems/YYYY/pX.lean`) that builds under `leanprover/lean4:v4.37.1` and
  mathlib4 `v4.37.1` (see [Lean 4 verification](#lean-4-verification)); the
  404 proof files contain **425 theorem declarations** in total;
- **108 figure assets** (Asymptote, TikZ, PNG), per-problem **metadata**,
  per-proof **provenance**, and **coverage reports** showing all 67 editions at
  100% coverage.

The dataset is designed for mathematical problem solving and reasoning,
Lean 4 theorem-proving research, retrieval-augmented proving, formalization
benchmarks, and cross-edition study of IMO statements and solutions.

**Highlights**

- **Complete coverage** — 404/404 statements, 404/404 solutions (450 distinct),
  and 404/404 verified Lean 4 proofs. All 67 editions are 100% formalized and
  every record is `status: complete`.
- **Dual representation** — bare-LaTeX statements and solutions plus Lean 4
  proofs, joined by a stable `id` (`imo_YYYY_pX`).
- **Traceable provenance** — statements and solution references carry their
  source URLs, and every proof has a provenance entry in
  [`data/lean_sources.json`](data/lean_sources.json): 324 proofs come from
  public [dwrensha/compfiles](https://github.com/dwrensha/compfiles) at a
  pinned commit, and 80 are ported with the author's permission from the
  dataset author's private IMO-Collections companion repository (the
  recorded upstream URL is not publicly reachable). Figure provenance is
  attributed at collection level in [`NOTICE`](NOTICE); every ported Lean
  file preserves its upstream copyright/licence header where one is present
  and adds a port note.
- **Verified without gaps** — all 404 proof files build under the pinned
  toolchain and all **425 theorem declarations** pass a per-theorem
  `#print axioms` audit (standard axioms only, no `sorryAx`); no `sorry` or
  `admit` is accepted anywhere.
- **One-command export** — [`scripts/export_hf.py`](scripts/export_hf.py) builds
  and validates the Hugging Face Parquet artifact deterministically.

## Dataset at a glance

| Component | Count | Notes |
| --- | ---: | --- |
| IMO problems | 404 | every problem slot, 1959–2026 excluding 1980 |
| Editions | 67 | 1960 and 1962 have 7 problems; every other edition has 6 |
| Problem statements (`pX.tex`) | 404 / 404 (100%) | bare LaTeX fragments |
| Solution files (`sX.tex`) | 404 / 404 (100%) | 450 distinct solutions: 360×1, 42×2, 2×3 |
| Lean 4 proofs (`pX.lean`) | 404 / 404 (100%) | 425 theorem declarations, all audited; `status: complete` |
| Theorem declarations | 425 | 345 from 324 compfiles proofs + 80 from 80 one-theorem IMO-Collections ports |
| Problems without a Lean proof | 0 | no `partial` or `missing` records |
| Assets | 108 files | 106 Asymptote `.asy`, 1 TikZ `.tex`, 1 PNG; across 73 problems |
| Solution references | 446 | 180 Evan Chen notes + 266 Kalva; 42 problems cite both |
| Training rows | 404 | [`data/train.parquet`](data/train.parquet), 19 columns, 1.91 MiB (1,999,795 bytes) |

Coverage is **100% for every one of the 67 editions**. See
[`coverage.md`](coverage.md) for the by-year table and
[`data/index.json`](data/index.json) for machine-readable aggregates.

**Verification status:** all 404 proof files build under the pinned toolchain
(`lake build Problems`, 19,257 jobs) and all 425 theorem declarations pass the
axiom audit (standard axioms only, no `sorryAx`); see
[Lean 4 verification](#lean-4-verification) and
[`data/lean_audit.json`](data/lean_audit.json).

**Topic labels** are a coarse heuristic assigned from the upstream compfiles
tags (not an official classification); `topic` is `null` when no reliable label
was available (84 problems: the 80 IMO-Collections ports, which carry no
compfiles tag, plus 4 compfiles proofs whose tag list is empty):

| Topic | Problems |
| --- | ---: |
| Algebra | 112 |
| Combinatorics | 76 |
| Number theory | 71 |
| Geometry | 61 |
| Unlabelled (`null`) | 84 |

## Repository layout

```text
IMO-dataset/
├── LICENSE                         # Apache-2.0
├── NOTICE                          # third-party attributions
├── README.md                       # this dataset card
├── lean-toolchain                  # leanprover/lean4:v4.37.1
├── lakefile.toml                   # mathlib4 v4.37.1 + Imo + Problems libraries
├── lake-manifest.json              # pinned dependency revisions
├── Imo/                            # helper modules ported from formal-imo
│   ├── ProblemImports.lean
│   └── ProblemImports/
│       ├── Attributes.lean
│       └── CircularOrder.lean
├── problems/
│   ├── Problems.lean               # generated shim for `lake build Problems`
│   ├── Problems/Y#### -> ../####   # symlinks (Lean module names cannot start with a digit)
│   └── YYYY/                       # 67 folders, 1959–2026 excluding 1980
│       ├── pX.tex                  # problem statement (bare LaTeX fragment)
│       ├── sX.tex                  # rewritten solution(s): \subsection*{Solution 1..N}
│       ├── pX.lean                 # Lean 4 proof (present for all 404 problems)
│       └── assets/                 # optional figures (Asymptote / TikZ / PNG)
├── scripts/
│   ├── common.py                   # shared constants + polite, cached HTTP client
│   ├── fetch_problems.py           # statements → problems/YYYY/pX.tex
│   ├── fetch_solutions.py          # raw solution references → .cache/raw_solutions/
│   ├── normalize_latex.py          # normalized references + figures → .cache/normalized_solutions/
│   ├── collect_lean.py             # port compfiles proofs → problems/YYYY/pX.lean, data/lean_sources.json
│   ├── port_imo_collections.py     # port/validate the 80 IMO-Collections proofs (needs private checkout)
│   ├── verify_lean.py              # static scan + lake build + #print axioms audit → data/lean_audit.json
│   ├── build_manifest.py           # data/metadata.jsonl, data/index.json, coverage.{json,md}
│   ├── validate_dataset.py         # validation gates (problems, solutions, lean, manifest, coverage)
│   └── export_hf.py                # data/train.parquet build + --check
├── data/
│   ├── metadata.jsonl              # 404 records (16 metadata fields, no embedded files)
│   ├── index.json                  # aggregate statistics and by-year/topic breakdowns
│   ├── lean_sources.json           # per-proof provenance (404 entries)
│   ├── lean_audit.json             # build + axiom audit report
│   ├── provenance_problems.json    # committed statement-source snapshot (404 entries)
│   ├── provenance_solutions.json   # committed solution-reference snapshot (404 entries)
│   └── train.parquet               # Hugging Face release artifact (404 × 19)
├── coverage.json                   # machine-readable coverage matrix
└── coverage.md                     # human-readable coverage table
```

`.cache/` (HTTP cache, raw references, the compfiles checkout, the private
IMO-Collections checkout, and the export virtualenv) and `.lake/` (Lean
build artifacts) are local build state and are gitignored.

## Erdős track (new)

A second, separate track lives in [`erdos/`](erdos/README.md): a reproducible
queue of Erdős problems that are settled in the literature but have no known
Lean proof, built from the [erdosproblems](https://github.com/teorth/erdosproblems)
community database and the [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
statements. The snapshot of 2026-12-24 leaves **8** such targets after checking
FC proof links and the external `plby/lean-proofs` collection. The plan is
[`erdos/PLAN.md`](erdos/PLAN.md), the triage [`erdos/shortlist.md`](erdos/shortlist.md),
the pipeline `scripts/erdos_fetch.py` + `scripts/erdos_queue.py`.

## Schema

[`data/train.parquet`](data/train.parquet) is the Hugging Face release artifact:
**404 rows × 19 columns**. It embeds every field of
[`data/metadata.jsonl`](data/metadata.jsonl) (the first 16 columns) and adds the
verbatim UTF-8 contents of the statement, solution, and Lean proof files.

| # | Column | Arrow type | Nullable | Description |
| ---: | --- | --- | :---: | --- |
| 1 | `id` | `string` | no | canonical id, `imo_YYYY_pX` |
| 2 | `year` | `int32` | no | edition year, 1959–2026 excluding 1980 |
| 3 | `problem_number` | `int32` | no | 1–6 (1–7 for 1960 and 1962) |
| 4 | `topic` | `string` | yes | `algebra`, `combinatorics`, `geometry`, `number_theory`, or `null` |
| 5 | `statement_path` | `string` | yes | repo-relative path to `problems/YYYY/pX.tex` |
| 6 | `statement_source` | `string` | yes | source URL of the statement (pythagoras.eisatopon.gr year page) |
| 7 | `solution_path` | `string` | yes | repo-relative path to `problems/YYYY/sX.tex` |
| 8 | `solution_source` | `string` | yes | reference URL(s) used, joined with `"; "` |
| 9 | `solution_count` | `int32` | no | number of distinct solutions (1–3) |
| 10 | `assets` | `list<string>` | no | repo-relative figure paths; `[]` when there are none |
| 11 | `lean_path` | `string` | yes | repo-relative path to `problems/YYYY/pX.lean` (present for all 404 rows) |
| 12 | `lean_source` | `string` | yes | upstream proof URL: compfiles at the pinned commit (324), or the pinned path in the private IMO-Collections repo (80; not publicly reachable) |
| 13 | `lean_has_proof` | `bool` | no | `true` iff `lean_path` / `lean_code` are present |
| 14 | `lean_toolchain` | `string` | no | `leanprover/lean4:v4.37.1` |
| 15 | `license` | `string` | no | `Apache-2.0` |
| 16 | `status` | `string` | no | `complete` (404) · `partial` (0) · `missing` (0) |
| 17 | `statement` | `string` | no | verbatim content of `pX.tex` |
| 18 | `solution` | `string` | no | verbatim content of `sX.tex` |
| 19 | `lean_code` | `string` | yes | verbatim content of `pX.lean` (non-null for all 404 rows) |

Notes:

- **Deterministic row order:** chronological by `(year, problem_number)`, which
  is also the order of `scripts.common.all_problem_ids()`.
- **Path fields** (`*_path`, `assets`) are relative to the repository root.
  They identify the canonical files in this repo; the Hugging Face artifact is
  self-contained for text (content columns), while figures remain repo assets.
- **Schema contract:** `statement_path`, `statement_source`, `solution_path`,
  `solution_source`, `lean_toolchain`, `license`, and `status` are nullable in
  the Arrow schema as a safety margin but are populated for every row of the
  404/404 release. `statement`, `solution`, and `lean_code` are non-null for
  all 404 rows. The only `null` field is `topic` (84 rows: the 80
  IMO-Collections ports plus 4 compfiles proofs with no upstream tag).
- `data/metadata.jsonl` records the same first 16 fields as one JSON object per
  line (404 lines); `statement`, `solution`, `lean_code` are added only at
  export time.
- `assets` paths use POSIX separators; each list is sorted and contains no
  duplicates.

## Usage

### Hugging Face `datasets`

```python
from datasets import load_dataset

ds = load_dataset("vuhung/IMO-dataset", split="train")
print(ds)
# Dataset({features: ['id', 'year', ..., 'lean_code'], num_rows: 404})

row = ds[0]
print(row["id"])               # imo_1959_p1
print(row["statement"])        # LaTeX statement
print(row["solution"][:200])   # rewritten solution
print(row["lean_code"][:120])  # Lean 4 proof (non-null for all 404 rows)

# Filter to problems with a Lean 4 proof, e.g. number theory
proofs = ds.filter(lambda r: r["lean_has_proof"] and r["topic"] == "number_theory")
print(len(proofs))
```

The dataset card declares a single `default` config with a `train` split
pointing at `data/train.parquet`, so `load_dataset("vuhung/IMO-dataset")`
works without extra arguments. You can also read the Parquet file directly.

### Local Parquet / JSONL

```python
import pandas as pd

df = pd.read_parquet("data/train.parquet")
print(df.shape)                              # (404, 19)
print(int(df["lean_has_proof"].sum()))       # 404
print(df["status"].value_counts().to_dict()) # {'complete': 404}

# Metadata-only view (16 fields, one JSON object per line)
meta = pd.read_json("data/metadata.jsonl", lines=True)
print(meta.shape)                            # (404, 16)

# Every problem has a Lean 4 proof; no rows are partial or missing.
assert df["lean_has_proof"].all() and (df["status"] == "complete").all()
```

With plain PyArrow:

```python
import pyarrow.parquet as pq

table = pq.read_table("data/train.parquet")
print(table.num_rows, table.num_columns)     # 404 19
print(table.schema)
```

## Lean 4 verification

**Toolchain:** `leanprover/lean4:v4.37.1` ([`lean-toolchain`](lean-toolchain)) with
mathlib4 `v4.37.1` (pinned in [`lake-manifest.json`](lake-manifest.json)).
The 404 proof files live in `problems/YYYY/pX.lean` and are compiled together by
`lake build Problems` through the generated shim `problems/Problems.lean`
(numeric directory names are mapped to Lean modules `Problems.Y####.pX` via
symlinks in `problems/Problems/`).

> **Note:** the Hugging Face mirror stores regular files only, so the
> `problems/Problems/Y####` symlinks exist only in the GitHub repository.
> Clone the GitHub repository to run `lake build Problems`; this does not
> affect the Parquet artifact or the proof sources.

### Checking the proofs yourself

```bash
# 1. Install the Lean toolchain manager (once)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
source "$HOME/.elan/env"

# 2. Build all 404 proofs (fetch the prebuilt mathlib4 cache first for speed)
lake exe cache get
lake build Problems

# 3. Full audit: static scan → build → `#print axioms` for every theorem
python3 scripts/verify_lean.py
```

`scripts/verify_lean.py` performs three checks and writes the machine-readable
report [`data/lean_audit.json`](data/lean_audit.json):

1. **Static scan** — rejects `sorry` / `admit` outside comments and strings,
   checks that every expected theorem declaration exists, and that the
   toolchain matches `v4.37.1`.
2. **`lake build Problems`** — type-checks all proof files together.
3. **Axiom audit** — generates one `#print axioms <name>` line per theorem in
   `.cache/lean_audit/AxiomAudit.lean` and requires every theorem to depend only
   on the standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
   `sorryAx` or any non-standard axiom fails the run.

Useful variants: `python3 scripts/verify_lean.py --static-only` (fast scan),
`--build-only` (scan + build, no audit), `--no-build` (audit existing build
artifacts), `--quiet`.

### Verification status (404/404 complete release)

The full audit is green in [`data/lean_audit.json`](data/lean_audit.json) and is
reproduced by `python3 scripts/verify_lean.py`:

| Check | Result |
| --- | --- |
| `lake build Problems` | **passed** — exit code 0, 404 proof files, 19,257 build jobs |
| Static scan (`sorry` / `admit`, declarations, toolchain) | **passed** — 404 files, 425 expected declarations, 0 `sorry` / `admit` hits |
| `#print axioms` audit | **passed** — 425 / 425 theorems parsed and audited |
| Axioms used | `propext` (425), `Classical.choice` (421), `Quot.sound` (421) — all standard |
| Violations / overall | none; `summary.all_ok = true` |

All 425 theorem declarations across the 404 proof files (345 from 324 compfiles
proofs and 80 from the one-theorem IMO-Collections ports) depend only on the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; there is
no `sorryAx` and no non-standard axiom. The build log contains only non-fatal
deprecation and unused-variable warnings and no errors. Per-theorem results,
axiom counts, and the build tail are recorded in
[`data/lean_audit.json`](data/lean_audit.json).

## Sources, provenance & attribution

Every record carries its source fields (`statement_source`, `solution_source`,
`lean_source`), and every one of the 404 proofs has a provenance entry (source
path, URL, SHA-256, theorem names, upstream origins) in
[`data/lean_sources.json`](data/lean_sources.json). Statement and solution
references have public URLs; the 80 IMO-Collections proofs were ported from a
private repository, so their recorded `lean_source` URLs are not publicly
reachable. Figure provenance is attributed at collection level in
[`NOTICE`](NOTICE). Full third-party notices are in [`NOTICE`](NOTICE).

| Component | Source | What was used |
| --- | --- | --- |
| Problem statements (404) | [pythagoras.eisatopon.gr](https://pythagoras.eisatopon.gr/?c=imo&y=YYYY) / [Eisatopon IMO bank](https://github.com/Eisatopon/national-olympiads-bank) | 404 statements, 1 PNG figure |
| Solution references | [Evan Chen's IMO notes](https://web.evanchen.cc/problems.html) | reference for 180 problems (1997–2026); 107 figures extracted |
| Solution references | [John Scholes' Kalva archive](https://prase.cz/kalva/imo.html) | reference for 266 problems (1959–2003) |
| Lean 4 proofs (324) | [dwrensha/compfiles](https://github.com/dwrensha/compfiles/tree/9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0) @ `9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0` | 324 ported proofs, 345 theorem declarations |
| Lean 4 proofs (80) | IMO-Collections, `vuhung16au/fpt-deekseek` (the dataset author's private companion repository) @ `f20261750f660e80531de75f211f588a4eba8547` | 80 ported proofs (one theorem each), path `maths/IMO-Collections/lean4/IMO<Y>/P<N>.lean`; used with the author's permission; no public URL |
| Lean dependency | [mathlib4](https://github.com/leanprover-community/mathlib4) `v4.37.1` | 55 `Archive/Imo` proofs, all also in compfiles; 43 record a mathlib4 `Archive/Imo` origin URL |
| Lean helper modules | [formal-imo](https://github.com/google-deepmind/formal-imo) | `Imo/ProblemImports*` |

**Problem statements** are adapted from the Eisatopon IMO problem bank (the
`pythagoras.eisatopon.gr` year pages; 404/404 `statement_source` URLs). The
official IMO problems remain authoritative for exact wording.

**Solutions** in `problems/YYYY/sX.tex` were **rewritten for this dataset** in
original prose and LaTeX. They are not verbatim reproductions of any reference,
and personal commentary from the references was omitted. Evan Chen's notes and
John Scholes' Kalva archive were consulted as mathematical references only
(180 and 266 problems respectively; 42 problems cite both). 107 of the diagram
assets (106 `.asy`, 1 `.tex`) were extracted from Evan Chen's notes and are
included with attribution; no AoPS Wiki text is included.

**Lean 4 proofs — compfiles (324).** 324 of the 404 proofs are ports of
sorry-free proofs from dwrensha/compfiles at the pinned commit. Each ported
file preserves the upstream copyright/licence header where one is present
(323 of 324 files carry a `Copyright` line; `problems/2025/p3.lean` has only
the upstream Apache-2.0/authors block) and adds a port note (upstream path,
commit, local edits). Local edits are limited to converting ProblemExtraction
commands to standard Lean, normalizing two theorem identifiers that had
upstream typos (`imo_2022_p3`, `imo_2023_p2`), and **one documented
portability patch** in `problems/1965/p4.lean`: the upstream
`grind +suggestions` step is replaced by the explicit missing fact
`(S.erase 0).card = 3` (the pinned upstream compfiles copy still has the old
line; the rest of the proof is unchanged). The patch is recorded in the file
header and under `local_patches` in `data/lean_sources.json`.

**Lean 4 proofs — IMO-Collections (80).** The other 80 proofs are ported from
the dataset author's private companion repository `vuhung16au/fpt-deekseek`
(IMO-Collections), path `maths/IMO-Collections/lean4/IMO<Y>/P<N>.lean`, at
commit `f20261750f660e80531de75f211f588a4eba8547`, and are included with the
author's permission under this dataset's Apache-2.0 license. The source
repository is private, so **no public URL is reachable**; each record's
`lean_source` and its entry in `data/lean_sources.json` record the private URL
at that commit (`origin: "vuhung16au/fpt-deekseek/IMO-Collections"`), the
source SHA-256, the upstream theorem name `IMO<Y>P<N>.main`, and the local
theorem name `Imo<Y>P<N>.imo_<Y>_p<N>`. Each port adds a provenance header and
applies only these local edits: namespace `IMO<Y>P<N>` → `Imo<Y>P<N>`;
`public theorem main` → `public theorem imo_<Y>_p<N>` (plus updating the
corresponding proof doc reference, needed for IMO 2000 P6); and, for
`problems/2006/p6.lean`, two Lean 4.37.1 build adaptations — three
`rw [subdivPt]` steps become `simp only [subdivPt]` (let-binders block `rw`),
and an explicit `{m : ℕ}` binder is added to `subdivPt_hdir` (the lakefile
sets `autoImplicit=false`). `scripts/port_imo_collections.py` reproduces and
validates this port; it needs the author's private IMO-Collections checkout,
which is not distributed with this dataset.

55 of the 324 compfiles-based problems correspond to proofs in mathlib4's
`Archive/Imo` collection (all 55 also present in compfiles;
`also_in_mathlib_archive` in `data/lean_sources.json`), and 43 of those 324
proofs record a mathlib4 `Archive/Imo` URL as an upstream proof origin in
their header (three further proofs record mathlib4 pull-request URLs). In
total, 80 of the 324 compfiles proofs record at least one upstream origin
(the 80 IMO-Collections ports record none); every recorded URL is preserved
in the file headers and in `data/lean_sources.json`. The `Imo/ProblemImports`
helper modules are ported from Google DeepMind's formal-imo (Apache-2.0).

See [`NOTICE`](NOTICE) for the complete, clause-by-clause attributions and
licence statements.

## Licensing

- **Project licence:** [Apache-2.0](LICENSE).
- **Ported Lean proofs and helper modules:** retain their upstream copyright
  headers and Apache-2.0 notices in each file. The 80 IMO-Collections proofs
  are included by their copyright owner (the dataset author) under this
  dataset's Apache-2.0 license and carry a provenance header; the private
  source repository has no separate public licence file. See
  [`NOTICE`](NOTICE).
- **Statements, solution references, and figures:** attributed to their
  original sources in [`NOTICE`](NOTICE); the source works remain the property
  of their respective authors. Rewritten solution prose, metadata, scripts, and
  documentation are released by this project under Apache-2.0.
- **No endorsement:** this is an independent dataset, not affiliated with or
  endorsed by the IMO, Google DeepMind, the mathlib4 or compfiles maintainers,
  Evan Chen, John Scholes, Eisatopon, or any other upstream author.

If you use the dataset, please keep the [`NOTICE`](NOTICE) file and the
copyright headers in ported Lean files intact, and cite the upstream sources
listed there alongside this dataset.

## Limitations

- **Formal statements are formalizations, not literal transcriptions.** Each
  Lean theorem formalizes the statement as encoded in compfiles/mathlib or
  IMO-Collections, which may fix quantifiers, include an answer, restrict to a
  core case, or split parts into multiple theorems; several proofs use WLOG
  coordinate normal forms (for example coordinates in `EuclideanSpace ℝ (Fin 2)`)
  rather than a synthetic-geometry encoding. Read the theorem statement in
  `lean_code` for the exact claim; 425 theorem declarations cover 404 problem
  files: 345 declarations in 324 compfiles files (308 declare one, 11 declare
  two, 5 declare three) plus 80 one-theorem IMO-Collections ports. The build
  and axiom audit check proof correctness, not faithfulness to the official
  wording.
- **Solutions are editorial rewrites, not official solutions.** They aim to be
  complete and self-contained, but they are not endorsed by the IMO or by the
  reference authors; always check against the references and official sources.
- **Statements are third-party transcriptions.** Typography and minor wording
  may differ from the official IMO papers; use the official problems when exact
  wording matters.
- **Topic labels are heuristic.** 84 problems are unlabelled (the 80
  IMO-Collections ports, which carry no compfiles tag, plus 4 compfiles proofs
  with an empty tag list); labels come from upstream compfiles tags.
- **Figures are separate repository assets.** 108 asset files (106 Asymptote,
  1 TikZ, 1 PNG) live under `problems/YYYY/assets/` and are listed per record
  in `assets`; attribution is given at collection level in [`NOTICE`](NOTICE)
  rather than per file. Seven solution figures (in `2025/s6` ×3, `2026/s2` ×1,
  `2026/s3` ×1, `2026/s4` ×2) are referenced inside `sX.tex` as
  `% [figure: assets/sX_figN.asy]` comment placeholders; the remaining assets
  are not inline-referenced. One PNG is embedded via `\includegraphics`.
  Rendering figures may require Asymptote/TikZ.
- **Pinned toolchain.** The proofs target `leanprover/lean4:v4.37.1` and
  mathlib4 `v4.37.1`; newer Lean/mathlib releases may require porting.
- **Local edits are documented, not silent.** `problems/1965/p4.lean` replaces
  the upstream `grind +suggestions` step with the explicit fact
  `(S.erase 0).card = 3` because the original exceeds default `grind`
  thresholds on this build; two compfiles theorem identifiers were also
  normalized. All 80 IMO-Collections ports rename the namespace and `main`
  theorem and add a provenance header, and `problems/2006/p6.lean` additionally
  carries the two Lean 4.37.1 adaptations described above. Everything is
  recorded in `data/lean_sources.json` (`local_patches`,
  `summary.theorem_renames`) and in the file headers. Other proof files retain
  the upstream mathematical content with only ProblemExtraction syntax
  converted.
- **One proof source is private.** The 80 IMO-Collections proofs come from the
  dataset author's private companion repository and are included with the
  author's permission under this dataset's Apache-2.0 license. Their recorded
  `source_url` / `lean_source` values are not publicly reachable, so the
  upstream files cannot be independently diffed from a public URL; the
  proof texts themselves are in this repository and are covered by the public
  build and axiom audit.
- **Web-sourced material can change upstream.** The HTTP cache under `.cache/`
  is not part of the release, so re-fetching live sources may yield slightly
  different text; the checked-in files are the canonical snapshot. The two
  small provenance snapshots under `data/` are committed so validation and
  manifest checks do not depend on `.cache/`.

## Reproducing the dataset

The pipeline is deterministic where the inputs are; network access is needed
for the fetching steps, and Lean (elan) is needed for the build/audit steps.
Python 3.11+ is recommended (tested with CPython 3.12 and 3.14). All pipeline
scripts except the HF exporter use only the Python standard library.

Run from the repository root, in order:

```bash
# 0. Dependencies for the optional Lean verification step (Lean via elan)
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y
source "$HOME/.elan/env"

# 1. Fetch problem statements → problems/YYYY/pX.tex (+ localized assets)
python3 scripts/fetch_problems.py

# 2. Fetch raw solution references → .cache/raw_solutions/ (provenance only)
python3 scripts/fetch_solutions.py

# 3. Normalize references + extract figures → .cache/normalized_solutions/
python3 scripts/normalize_latex.py
#    Final rewritten solutions are committed at problems/YYYY/sX.tex; the
#    editorial rewrite step is not a deterministic script and does not
#    overwrite them.

# 4. Port the 324 compfiles proofs + build shim + provenance
python3 scripts/collect_lean.py
#    (clones/fetches dwrensha/compfiles at the pinned commit if needed;
#     --check = dry run, --refresh = re-checkout the pinned commit)

# 4b. Port the 80 IMO-Collections proofs. This step needs the author's
#     private IMO-Collections checkout, which is not distributed; see
#     `python3 scripts/port_imo_collections.py --help`.
python3 scripts/port_imo_collections.py --apply --update-sources
python3 scripts/port_imo_collections.py --check

# 5. Verify Lean: static scan, lake build, #print axioms audit
lake exe cache get
python3 scripts/verify_lean.py

# 6. Build the manifest, index, and coverage reports
python3 scripts/build_manifest.py
python3 scripts/build_manifest.py --check   # optional: verify outputs are current

# 7. Run the dataset validation gates
python3 scripts/validate_dataset.py --stage all

# 8. Build and verify the Hugging Face Parquet artifact
python3 -m venv .cache/hf_venv
.cache/hf_venv/bin/python -m pip install 'pandas>=2.2' 'pyarrow>=20'
.cache/hf_venv/bin/python scripts/export_hf.py
.cache/hf_venv/bin/python scripts/export_hf.py --check
```

Details and options:

- `scripts/build_manifest.py` and `scripts/validate_dataset.py` read the
  committed `data/provenance_problems.json` and
  `data/provenance_solutions.json` snapshots. `.cache/provenance_*.json` is
  working state produced by the fetch scripts, not a validation input.
- `scripts/fetch_problems.py [--no-cache]` uses a polite, disk-cached HTTP
  client (rate limiting, retries, `robots.txt`); results and provenance are
  cached under `.cache/`.
- `scripts/fetch_solutions.py [--years YYYY ...] [--delay SECONDS] [--no-cache]`
  caches Evan Chen notes and Kalva pages under `.cache/raw_solutions/`.
- `scripts/normalize_latex.py [--years YYYY ...]` expands Evan Chen's custom
  macros into standard LaTeX and writes normalized references plus extracted
  figures under `.cache/normalized_solutions/`.
- `scripts/collect_lean.py [--check] [--refresh] [--no-shim]` ports proofs from
  the pinned compfiles commit `9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0`.
- `scripts/port_imo_collections.py --check` validates the 80 IMO-Collections
  proof files and their `data/lean_sources.json` entries against the author's
  private IMO-Collections checkout; `--apply` rewrites the 80 proof files
  (namespace/theorem renames, provenance headers, the 2006 P6 Lean 4.37.1
  adaptation), and `--apply --update-sources` also merges the generated
  provenance entries. The default checkout path is
  `.cache/upstream/fpt-deekseek/maths/IMO-Collections/lean4`; override it
  with `--source-dir DIR` or `IMO_COLLECTIONS_SOURCE_DIR`. The private
  checkout is not distributed with this dataset. Read-only by default; no
  network access.
- `scripts/verify_lean.py` exits non-zero if any `sorry`/`admit`, build error,
  missing theorem, or non-standard axiom is found; see `--help`.
- `scripts/build_manifest.py [--check] [--root PATH]` is deterministic and
  idempotent; `--check` fails if any generated output is stale.
- `scripts/validate_dataset.py --stage {problems,solutions,lean,manifest,coverage,all}`
  validates UTF-8/non-empty files, LaTeX balance, macro cleanup, proof
  consistency, the manifest, and coverage reports.
- `scripts/export_hf.py [--check] [--expected-lean-proofs N] [--metadata PATH] [--output PATH] [--audit PATH]`
  validates `data/metadata.jsonl` strictly, embeds file contents, writes
  `data/train.parquet` with an explicit Arrow schema (zstd, deterministic row
  order), then reads it back and verifies it. `--check` re-verifies schema,
  404 rows, 19 columns, non-empty statements/solutions, 404 non-null Lean
  proof codes, consistency with the source files, agreement with
  `data/index.json` counts, and — when present — that `data/lean_audit.json`
  reports a passing build and axiom audit for all 425 theorems. `--check`
  refuses to pass a stale export; when `data/lean_audit.json` is present (as in
  this repository) it also refuses an export that is not covered by a passing
  audit.

**Reference export artifact** (built here with pandas 3.1.2 + pyarrow 27.0.0 on
CPython 3.14): `data/train.parquet` = **1,999,795 bytes** (1.91 MiB), SHA-256
`853ac4bda38805d3dfbc0b25a084a6dad13ca5af95c0b034fbbb1e91a7b52c9c`.
Byte-for-byte output is deterministic for the same inputs and Arrow version;
a different pyarrow version may produce different bytes with identical content.
Web-sourced steps (1–2) depend on live upstream sites and the local HTTP cache.

## Citation

If you use this dataset, please cite it:

```bibtex
@misc{nguyen2026imodataset,
  author       = {Vu Hung Nguyen},
  title        = {{IMO Dataset (1959--2026): Problems, Solutions and Lean 4 Proofs}},
  year         = {2026},
  howpublished = {Hugging Face Datasets},
  url          = {https://huggingface.co/datasets/vuhung/IMO-dataset},
  note         = {404/404 complete release (2026-12-23); GitHub: https://github.com/vuhung16au/IMO-dataset; Apache-2.0}
}
```

Please also cite the upstream formalization and reference sources you use;
at minimum:

- dwrensha/compfiles — <https://github.com/dwrensha/compfiles> (commit
  `9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0`, Apache-2.0)
- IMO-Collections — `vuhung16au/fpt-deekseek`, the dataset author's private
  companion repository (commit `f20261750f660e80531de75f211f588a4eba8547`);
  80 proofs included with the author's permission under the dataset's
  Apache-2.0 license; no public URL
- mathlib4 — <https://github.com/leanprover-community/mathlib4> (Apache-2.0)
- formal-imo — <https://github.com/google-deepmind/formal-imo> (Apache-2.0)
- Evan Chen's IMO notes — <https://web.evanchen.cc/problems.html>
- John Scholes' Kalva archive — <https://prase.cz/kalva/imo.html>
- pythagoras.eisatopon.gr — <https://pythagoras.eisatopon.gr/?c=imo>

## Links

- **Hugging Face:** <https://huggingface.co/datasets/vuhung/IMO-dataset>
- **GitHub:** <https://github.com/vuhung16au/IMO-dataset>
- **Coverage report:** [`coverage.md`](coverage.md) · [`coverage.json`](coverage.json)
- **Proof audit:** [`data/lean_audit.json`](data/lean_audit.json) (see also `scripts/verify_lean.py`)
- **Third-party notices:** [`NOTICE`](NOTICE) · **Licence:** [`LICENSE`](LICENSE)

Maintained by **Vu Hung Nguyen**. Issues and pull requests are welcome on
GitHub.
