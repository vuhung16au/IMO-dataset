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
[![Lean proofs: 324 verified](https://img.shields.io/badge/Lean%20proofs-324%20verified-success.svg)](#lean-4-verification)
[![Hugging Face](https://img.shields.io/badge/%F0%9F%A4%97%20Hugging%20Face-vuhung%2FIMO--dataset-yellow.svg)](https://huggingface.co/datasets/vuhung/IMO-dataset)
[![GitHub](https://img.shields.io/badge/GitHub-vuhung16au%2FIMO--dataset-181717.svg)](https://github.com/vuhung16au/IMO-dataset)

**404 IMO problems · 67 editions (1959–2026) · 404 LaTeX statements · 450 solutions · 324 verified Lean 4 proofs**

An Apache-2.0 dataset of every International Mathematical Olympiad problem from
**1959 to 2026**, pairing bare-LaTeX statements and rewritten, self-contained
solutions with machine-checked Lean 4 proofs, per-proof provenance, and
coverage reports.

- **Hugging Face:** [`vuhung/IMO-dataset`](https://huggingface.co/datasets/vuhung/IMO-dataset)
- **GitHub:** [`vuhung16au/IMO-dataset`](https://github.com/vuhung16au/IMO-dataset)
- **Release artifact:** [`data/train.parquet`](data/train.parquet) — 404 rows × 19 columns, 1.29 MiB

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
- for **324 problems (80.2%)**, a **sorry-free, axiom-audited Lean 4 proof**
  (`problems/YYYY/pX.lean`) that builds under `leanprover/lean4:v4.37.1` and
  mathlib4 `v4.37.1` (see [Lean 4 verification](#lean-4-verification));
- **108 figure assets** (Asymptote, TikZ, PNG), per-problem **metadata**,
  per-proof **provenance**, and **coverage reports** that explicitly list the
  80 problems still without a formal proof.

The dataset is designed for mathematical problem solving and reasoning,
Lean 4 theorem-proving research, retrieval-augmented proving, formalization
benchmarks, and cross-edition study of IMO statements and solutions.

**Highlights**

- **Complete problem coverage** — 404/404 statements and 404/404 solutions.
- **Dual representation** — original-looking LaTeX plus Lean 4 proofs where
  available, joined by a stable `id` (`imo_YYYY_pX`).
- **Traceable provenance** — every statement, solution reference and proof has
  a source URL; figure provenance is attributed at collection level in
  [`NOTICE`](NOTICE); every ported Lean file preserves its upstream
  copyright/licence header where one is present.
- **Coverage without fabrication** — problems lacking a formal proof are
  marked `partial` with `lean_code = null` and are listed in
  [`coverage.md`](coverage.md); no `sorry` or `admit` is accepted anywhere.
- **One-command export** — [`scripts/export_hf.py`](scripts/export_hf.py) builds
  and validates the Hugging Face Parquet artifact deterministically.

## Dataset at a glance

| Component | Count | Notes |
| --- | ---: | --- |
| IMO problems | 404 | every problem slot, 1959–2026 excluding 1980 |
| Editions | 67 | 1960 and 1962 have 7 problems; every other edition has 6 |
| Problem statements (`pX.tex`) | 404 / 404 (100%) | bare LaTeX fragments |
| Solution files (`sX.tex`) | 404 / 404 (100%) | 450 distinct solutions: 360×1, 42×2, 2×3 |
| Lean 4 proofs (`pX.lean`) | 324 / 404 (80.2%) | 345 theorem declarations, all audited; `status: complete` |
| Problems without a Lean proof | 80 | `status: partial`; listed in [`coverage.md`](coverage.md) |
| Assets | 108 files | 106 Asymptote `.asy`, 1 TikZ `.tex`, 1 PNG; across 73 problems |
| Solution references | 446 | 180 Evan Chen notes + 266 Kalva; 42 problems cite both |
| Training rows | 404 | [`data/train.parquet`](data/train.parquet), 19 columns, 1.29 MiB |

Coverage ranges from **50.0%** (1959) to **100%**; 20 of 67 editions are fully
formalized. See [`coverage.md`](coverage.md) for the by-year table and the full
list of the 80 missing proofs, and [`data/index.json`](data/index.json) for
machine-readable aggregates.

**Verification status:** all 324 proof files build under the pinned toolchain and
all 345 theorem declarations pass the axiom audit (standard axioms only, no
`sorryAx`); see [Lean 4 verification](#lean-4-verification) and
[`data/lean_audit.json`](data/lean_audit.json).

**Topic labels** are a coarse heuristic assigned from the upstream compfiles
tags (not an official classification); `topic` is `null` when no reliable label
was available:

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
│       ├── pX.lean                 # Lean 4 proof (present for 324 of 404 problems)
│       └── assets/                 # optional figures (Asymptote / TikZ / PNG)
├── scripts/
│   ├── common.py                   # shared constants + polite, cached HTTP client
│   ├── fetch_problems.py           # statements → problems/YYYY/pX.tex
│   ├── fetch_solutions.py          # raw solution references → .cache/raw_solutions/
│   ├── normalize_latex.py          # normalized references + figures → .cache/normalized_solutions/
│   ├── collect_lean.py             # port compfiles proofs → problems/YYYY/pX.lean, data/lean_sources.json
│   ├── verify_lean.py              # static scan + lake build + #print axioms audit → data/lean_audit.json
│   ├── build_manifest.py           # data/metadata.jsonl, data/index.json, coverage.{json,md}
│   ├── validate_dataset.py         # validation gates (problems, solutions, lean, manifest, coverage)
│   └── export_hf.py                # data/train.parquet build + --check
├── data/
│   ├── metadata.jsonl              # 404 records (16 metadata fields, no embedded files)
│   ├── index.json                  # aggregate statistics and by-year/topic breakdowns
│   ├── lean_sources.json           # per-proof provenance (324 entries)
│   ├── lean_audit.json             # build + axiom audit report
│   └── train.parquet               # Hugging Face release artifact (404 × 19)
├── coverage.json                   # machine-readable coverage matrix + missing IDs
└── coverage.md                     # human-readable coverage table + missing proofs
```

`.cache/` (HTTP cache, raw references, the compfiles checkout, and the export
virtualenv) and `.lake/` (Lean build artifacts) are local build state and are
gitignored.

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
| 11 | `lean_path` | `string` | yes | repo-relative path to `problems/YYYY/pX.lean`, or `null` |
| 12 | `lean_source` | `string` | yes | upstream proof URL (compfiles at the pinned commit), or `null` |
| 13 | `lean_has_proof` | `bool` | no | `true` iff `lean_path` / `lean_code` are present |
| 14 | `lean_toolchain` | `string` | no | `leanprover/lean4:v4.37.1` |
| 15 | `license` | `string` | no | `Apache-2.0` |
| 16 | `status` | `string` | no | `complete` (324) · `partial` (80) · `missing` (0) |
| 17 | `statement` | `string` | no | verbatim content of `pX.tex` |
| 18 | `solution` | `string` | no | verbatim content of `sX.tex` |
| 19 | `lean_code` | `string` | yes | verbatim content of `pX.lean`; `null` for the 80 problems without a proof |

Notes:

- **Deterministic row order:** chronological by `(year, problem_number)`, which
  is also the order of `scripts.common.all_problem_ids()`.
- **Path fields** (`*_path`, `assets`) are relative to the repository root.
  They identify the canonical files in this repo; the Hugging Face artifact is
  self-contained for text (content columns), while figures remain repo assets.
- **Schema contract:** `statement_path`, `statement_source`, `solution_path`,
  `solution_source`, `lean_toolchain`, `license`, and `status` are nullable in
  the Arrow schema as a safety margin but are populated for every row in v1.0.
  `statement` and `solution` are non-null in v1.0 (404/404). The only `null`
  fields are `topic` (84 rows: the 80 `partial` rows plus 4 proved files with no
  upstream tag) and `lean_code` / `lean_path` / `lean_source` (exactly the 80
  `partial` rows).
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
print(row["lean_code"][:120])  # Lean 4 proof; None for the 80 unproved problems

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
print(int(df["lean_has_proof"].sum()))       # 324

# Metadata-only view (16 fields, one JSON object per line)
meta = pd.read_json("data/metadata.jsonl", lines=True)
print(meta.shape)                            # (404, 16)

# The 80 problems that still lack a formal proof
missing = df.loc[~df["lean_has_proof"], ["id", "year", "problem_number"]]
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
The 324 proof files live in `problems/YYYY/pX.lean` and are compiled together by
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

# 2. Build all 324 proofs (fetch the prebuilt mathlib4 cache first for speed)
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

### Verification status (v1.0)

The full audit is green in [`data/lean_audit.json`](data/lean_audit.json) and is
reproduced by `python3 scripts/verify_lean.py`:

| Check | Result |
| --- | --- |
| `lake build Problems` | **passed** — exit code 0, 324 proof files, 19,097 build jobs |
| Static scan (`sorry` / `admit`, declarations, toolchain) | **passed** — 324 files, 345 expected declarations, 0 `sorry` / `admit` hits |
| `#print axioms` audit | **passed** — 345 / 345 theorems parsed and audited |
| Axioms used | `propext` (345), `Classical.choice` (341), `Quot.sound` (341) — all standard |
| Violations / overall | none; `summary.all_ok = true` |

All 345 theorem declarations across the 324 proof files depend only on the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`; there is
no `sorryAx` and no non-standard axiom. The build log contains four non-fatal
unused-variable linter warnings and no errors. Per-theorem results, axiom
counts, and the build tail are recorded in
[`data/lean_audit.json`](data/lean_audit.json).

## Sources, provenance & attribution

Every record carries its source URLs (`statement_source`, `solution_source`,
`lean_source`); per-proof details (source path, URL, SHA-256, theorem names,
upstream origins) are in [`data/lean_sources.json`](data/lean_sources.json).
Full third-party notices are in [`NOTICE`](NOTICE).

| Component | Source | What was used |
| --- | --- | --- |
| Problem statements (404) | [pythagoras.eisatopon.gr](https://pythagoras.eisatopon.gr/?c=imo&y=YYYY) / [Eisatopon IMO bank](https://github.com/Eisatopon/national-olympiads-bank) | 404 statements, 1 PNG figure |
| Solution references | [Evan Chen's IMO notes](https://web.evanchen.cc/problems.html) | reference for 180 problems (1997–2026); 107 figures extracted |
| Solution references | [John Scholes' Kalva archive](https://prase.cz/kalva/imo.html) | reference for 266 problems (1959–2003) |
| Lean 4 proofs (324) | [dwrensha/compfiles](https://github.com/dwrensha/compfiles/tree/9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0) @ `9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0` | 324 ported proofs, 345 theorem declarations |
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

**Lean 4 proofs** are ports of 324 sorry-free proofs from
dwrensha/compfiles at the pinned commit. Each ported file preserves the
  upstream copyright/licence header where one is present (323 of 324 files
  carry a `Copyright` line; `problems/2025/p3.lean` has only the upstream
  Apache-2.0/authors block) and adds a port note (upstream path, commit, local
  edits). Local edits are limited to converting ProblemExtraction commands to
standard Lean, normalizing two theorem identifiers that had upstream typos
(`imo_2022_p3`, `imo_2023_p2`), and **one documented portability patch** in
`problems/1965/p4.lean`: the upstream `grind +suggestions` step is replaced by
the explicit missing fact `(S.erase 0).card = 3` (the pinned upstream compfiles
copy still has the old line; the rest of the proof is unchanged). The patch is
recorded in the file header and under `local_patches` in
`data/lean_sources.json`.

55 of the 324 ported problems correspond to proofs in mathlib4's `Archive/Imo`
collection (all 55 also present in compfiles; `also_in_mathlib_archive` in
`data/lean_sources.json`), and 43 ported proofs record a mathlib4 `Archive/Imo`
URL as an upstream proof origin in their header (three further proofs record
mathlib4 pull-request URLs). In total, 80 proofs record at least one upstream
origin; every recorded URL is preserved in the file headers and in
`data/lean_sources.json`. The `Imo/ProblemImports` helper modules are ported
from Google DeepMind's formal-imo (Apache-2.0).

See [`NOTICE`](NOTICE) for the complete, clause-by-clause attributions and
licence statements.

## Licensing

- **Project licence:** [Apache-2.0](LICENSE).
- **Ported Lean proofs and helper modules:** retain their upstream copyright
  headers and Apache-2.0 notices in each file; see [`NOTICE`](NOTICE).
- **Statements, solution references, and figures:** attributed to their
  original sources in [`NOTICE`](NOTICE); the source works remain the property
  of their respective authors. Rewritten solution prose, metadata, scripts, and
  documentation are released by this project under Apache-2.0.
- **No endorsement:** this is an independent dataset, not affiliated with or
  endorsed by the IMO, Google DeepMind, the mathlib4 or compfiles maintainers,
  Evan Chen, John Scholes, or Eisatopon.

If you use the dataset, please keep the [`NOTICE`](NOTICE) file and the
copyright headers in ported Lean files intact, and cite the upstream sources
listed there alongside this dataset.

## Limitations

- **80 of 404 problems (19.8%) have no Lean 4 proof in this release.** They are
  `status: partial`, with `lean_path = lean_source = lean_code = null`, and are
  listed individually in [`coverage.md`](coverage.md#missing-lean-proofs-80) and
  `coverage.json` (`missing_lean`). They are never filled with `sorry`/`admit`.
  Coverage is uneven: 20 of 67 editions are at 100%, and the minimum is 50.0%
  (1959).
- **Formal statements are not a literal transcription.** Each Lean theorem
  formalizes the statement as encoded in compfiles/mathlib (which may fix
  quantifiers, include an answer, or split parts into multiple theorems). Read
  the theorem statement in `lean_code` for the exact claim; 345 theorem
  declarations cover 324 problem files (16 files prove multiple parts/variants).
- **Solutions are editorial rewrites, not official solutions.** They aim to be
  complete and self-contained, but they are not endorsed by the IMO or by the
  reference authors; always check against the references and official sources.
- **Statements are third-party transcriptions.** Typography and minor wording
  may differ from the official IMO papers; use the official problems when exact
  wording matters.
- **Topic labels are heuristic.** 84 problems are unlabelled; labels come from
  upstream compfiles tags.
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
- **One documented portability patch.** `problems/1965/p4.lean` replaces the
  upstream `grind +suggestions` step with the explicit fact
  `(S.erase 0).card = 3` because the original exceeds default `grind`
  thresholds on this build; two theorem identifiers were also normalized.
  Both are recorded in `data/lean_sources.json` (`local_patches`,
  `summary.theorem_renames`) and the patch is noted in the file header. The
  other proof files retain the upstream mathematical content with only
  ProblemExtraction syntax converted.
- **Web-sourced material can change upstream.** The HTTP cache under `.cache/`
  is not part of the release, so re-fetching live sources may yield slightly
  different text; the checked-in files are the canonical snapshot.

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
  404 rows, 19 columns, non-empty statements/solutions, 324 non-null Lean
  proof codes, consistency with the source files, agreement with
  `data/index.json` counts, and — when present — that `data/lean_audit.json`
  reports a passing build and axiom audit for all 345 theorems. `--check`
  refuses to pass a stale export; when `data/lean_audit.json` is present (as in
  this repository) it also refuses an export that is not covered by a passing
  audit.

**Reference export artifact** (built here with pandas 3.1.2 + pyarrow 27.0.0 on
CPython 3.14): `data/train.parquet` = **1,350,476 bytes** (1.29 MiB), SHA-256
`73295072deedd8fa5f50543673da35665189c926c056d40dee13b0f98935c718`.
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
  note         = {Version 1.0; GitHub: https://github.com/vuhung16au/IMO-dataset; Apache-2.0}
}
```

Please also cite the upstream formalization and reference sources you use;
at minimum:

- dwrensha/compfiles — <https://github.com/dwrensha/compfiles> (commit
  `9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0`, Apache-2.0)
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
