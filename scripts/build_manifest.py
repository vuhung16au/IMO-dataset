"""Build the deterministic IMO dataset manifest and coverage reports.

Outputs (all relative to the repository root):

- ``data/metadata.jsonl`` -- 404 records, chronological, one JSON object per line
  following the PRD schema exactly.
- ``data/index.json`` -- aggregate index (counts, by-year table, by-topic
  counts and proof-source summary).
- ``coverage.json`` -- machine-readable Lean 4 coverage matrix.
- ``coverage.md`` -- human-readable coverage table and missing-proof log.

The generator is deterministic and idempotent: outputs depend only on repository
inputs (``problems/``, the committed provenance snapshots under ``data/`` and
``data/lean_sources.json``) and never on wall-clock time or filesystem
iteration order.

Usage::

    python3 scripts/build_manifest.py
    python3 scripts/build_manifest.py --check   # fail if outputs are stale
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import urlparse

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import IMO_YEARS, all_problem_ids, problem_count, problem_id

SCHEMA_VERSION = "1.0.0"
DATASET_NAME = "IMO-dataset"
LICENSE = "Apache-2.0"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.1"

COMPFILES_REPOSITORY = "https://github.com/dwrensha/compfiles"
COMPFILES_COMMIT = "9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0"

STATEMENT_URL_TEMPLATE = "https://pythagoras.eisatopon.gr/?c=imo&y={year}"
EVANCHEN_URL_TEMPLATE = "https://web.evanchen.cc/exams/IMO-{year}-notes.tex"
KALVA_URL_TEMPLATE = "https://prase.cz/kalva/imo/isoln/isoln{yy}{number}.html"

STATUS_VALUES: Tuple[str, ...] = ("complete", "partial", "missing")
VALID_TOPICS: Tuple[str, ...] = (
    "algebra",
    "number_theory",
    "geometry",
    "combinatorics",
)

# Exact PRD order; metadata.jsonl objects use these keys in this order.
METADATA_FIELDS: Tuple[str, ...] = (
    "id",
    "year",
    "problem_number",
    "topic",
    "statement_path",
    "statement_source",
    "solution_path",
    "solution_source",
    "solution_count",
    "assets",
    "lean_path",
    "lean_source",
    "lean_has_proof",
    "lean_toolchain",
    "license",
    "status",
)

# First compfiles tag (normalised to lowercase alphanumerics) -> PRD topic.
TOPIC_BY_TAG: Dict[str, str] = {
    "numbertheory": "number_theory",
    "algebra": "algebra",
    "geometry": "geometry",
    "combinatorics": "combinatorics",
    "inequality": "algebra",
}

SOLUTION_HEADING_RE = re.compile(r"\\subsection\*\s*\{Solution\s+(\d+)\}")

_ID_ORDER: Dict[str, int] = {pid: i for i, pid in enumerate(all_problem_ids())}


class ManifestError(RuntimeError):
    """Raised when required repository inputs are missing or malformed."""


# ---------------------------------------------------------------------------
# Source URL helpers (must match scripts/fetch_solutions.py)
# ---------------------------------------------------------------------------


def statement_url(year: int) -> str:
    return STATEMENT_URL_TEMPLATE.format(year=year)


def evanchen_url(year: int) -> str:
    return EVANCHEN_URL_TEMPLATE.format(year=year)


def kalva_url(year: int, number: int) -> str:
    return KALVA_URL_TEMPLATE.format(yy=f"{year % 100:02d}", number=number)


def solution_urls(year: int, number: int, info: Dict[str, Any]) -> List[str]:
    """Return the upstream solution reference URLs available for a problem."""
    urls: List[str] = []
    if info.get("evanchen_raw"):
        urls.append(evanchen_url(year))
    if info.get("kalva_raw"):
        urls.append(kalva_url(year, number))
    return urls


# ---------------------------------------------------------------------------
# Small pure helpers
# ---------------------------------------------------------------------------


def count_solution_headings(text: str) -> int:
    return len(SOLUTION_HEADING_RE.findall(text))


def normalize_tag(tag: Any) -> str:
    return re.sub(r"[^a-z0-9]", "", str(tag).lower())


def topic_from_tags(tags: Any) -> Optional[str]:
    """Map the first compfiles tag to a PRD topic (None if unknown/absent)."""
    if isinstance(tags, str):
        tags = [tags]
    if not isinstance(tags, (list, tuple)) or not tags:
        return None
    first = str(tags[0]).split(",")[0]
    return TOPIC_BY_TAG.get(normalize_tag(first))


def topic_for_entry(entry: Any) -> Optional[str]:
    if not isinstance(entry, dict):
        return None
    return topic_from_tags(entry.get("tags"))


def _rel(root: Path, path: Path) -> str:
    return path.relative_to(root).as_posix()


def discover_assets(root: Path, year: int, number: int) -> List[str]:
    """All asset files for a problem: basenames starting with ``pN_`` or ``sN_``."""
    asset_dir = root / "problems" / str(year) / "assets"
    if not asset_dir.is_dir():
        return []
    pattern = re.compile(rf"^[ps]{number}_(?!\d)")
    assets = [
        _rel(root, entry)
        for entry in asset_dir.iterdir()
        if entry.is_file() and pattern.match(entry.name)
    ]
    return sorted(assets)


# ---------------------------------------------------------------------------
# Input loading
# ---------------------------------------------------------------------------


def _load_json(path: Path, what: str) -> Any:
    if not path.is_file():
        raise ManifestError(f"{what}: missing file ({path})")
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise ManifestError(f"{what}: invalid JSON ({path}): {exc}") from exc


def load_provenance(root: Path) -> Tuple[Dict[str, Any], Dict[str, Any]]:
    problems = _load_json(
        root / "data" / "provenance_problems.json",
        "problem provenance snapshot",
    )
    solutions = _load_json(
        root / "data" / "provenance_solutions.json",
        "solution provenance snapshot",
    )
    if not isinstance(problems, dict) or not isinstance(solutions, dict):
        raise ManifestError("provenance snapshots must be JSON objects keyed by problem id")
    return problems, solutions


def load_lean_doc(root: Path) -> Dict[str, Any]:
    path = root / "data" / "lean_sources.json"
    if not path.is_file():
        raise ManifestError(
            "data/lean_sources.json: missing. Phase 3 must write the Lean 4 proof "
            "sources before the manifest can be built."
        )
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise ManifestError(f"data/lean_sources.json: invalid JSON: {exc}") from exc
    if not isinstance(doc, dict):
        raise ManifestError("data/lean_sources.json: top-level value must be an object")
    entries = doc.get("entries")
    if not isinstance(entries, dict):
        raise ManifestError(
            "data/lean_sources.json: missing 'entries' object keyed by problem id"
        )
    return doc


def load_inputs(
    root: Path,
) -> Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]:
    problems_prov, solutions_prov = load_provenance(root)
    lean_doc = load_lean_doc(root)
    return problems_prov, solutions_prov, lean_doc


# ---------------------------------------------------------------------------
# Metadata records
# ---------------------------------------------------------------------------


def build_records(
    root: Path,
    inputs: Optional[
        Tuple[Dict[str, Any], Dict[str, Any], Dict[str, Any]]
    ] = None,
) -> List[Dict[str, Any]]:
    """Build the 404 metadata records in chronological order."""
    root = Path(root).resolve()
    if inputs is None:
        inputs = load_inputs(root)
    problems_prov, solutions_prov, lean_doc = inputs
    lean_entries = lean_doc.get("entries", {})

    records: List[Dict[str, Any]] = []
    for year in IMO_YEARS:
        year_dir = root / "problems" / str(year)
        for number in range(1, problem_count(year) + 1):
            pid = problem_id(year, number)
            statement_file = year_dir / f"p{number}.tex"
            solution_file = year_dir / f"s{number}.tex"
            lean_file = year_dir / f"p{number}.lean"

            statement_exists = statement_file.is_file()
            solution_exists = solution_file.is_file()
            lean_exists = lean_file.is_file()

            prov = problems_prov.get(pid)
            prov = prov if isinstance(prov, dict) else {}
            sol_prov = solutions_prov.get(pid)
            sol_prov = sol_prov if isinstance(sol_prov, dict) else {}
            entry = lean_entries.get(pid)
            entry = entry if isinstance(entry, dict) else None

            urls = solution_urls(year, number, sol_prov)
            solution_count = 0
            if solution_exists:
                solution_count = count_solution_headings(
                    solution_file.read_text(encoding="utf-8")
                )

            if not statement_exists:
                status = "missing"
            elif solution_exists and lean_exists:
                status = "complete"
            else:
                status = "partial"

            records.append(
                {
                    "id": pid,
                    "year": year,
                    "problem_number": number,
                    "topic": topic_for_entry(entry) if (lean_exists and entry) else None,
                    "statement_path": _rel(root, statement_file)
                    if statement_exists
                    else None,
                    "statement_source": prov.get("statement_url"),
                    "solution_path": _rel(root, solution_file)
                    if solution_exists
                    else None,
                    "solution_source": "; ".join(urls) if urls else None,
                    "solution_count": solution_count,
                    "assets": discover_assets(root, year, number),
                    "lean_path": _rel(root, lean_file) if lean_exists else None,
                    "lean_source": entry.get("source_url")
                    if (lean_exists and entry)
                    else None,
                    "lean_has_proof": bool(lean_exists),
                    "lean_toolchain": LEAN_TOOLCHAIN,
                    "license": LICENSE,
                    "status": status,
                }
            )
    return records


# ---------------------------------------------------------------------------
# Aggregates
# ---------------------------------------------------------------------------


def _pct(numerator: int, denominator: int) -> str:
    """Coverage percentage with one decimal place (used in coverage.md)."""
    value = (100.0 * numerator / denominator) if denominator else 0.0
    return f"{value:.1f}%"


def summarize_records(records: List[Dict[str, Any]]) -> Dict[str, Any]:
    problems = len(records)
    lean_proofs = sum(1 for r in records if r["lean_has_proof"])
    return {
        "problems": problems,
        "years": len({r["year"] for r in records}),
        "statements": sum(1 for r in records if r["statement_path"]),
        "solutions": sum(1 for r in records if r["solution_path"]),
        "lean_proofs": lean_proofs,
        "coverage": round(lean_proofs / problems, 6) if problems else 0.0,
        "status": {
            status: sum(1 for r in records if r["status"] == status)
            for status in STATUS_VALUES
        },
        "assets": sum(len(r["assets"]) for r in records),
        "total_solution_count": sum(r["solution_count"] for r in records),
    }


def compute_by_year(
    records: List[Dict[str, Any]], *, include_missing_lean: bool = False
) -> Dict[str, Dict[str, Any]]:
    by_year: Dict[str, Dict[str, Any]] = {}
    for year in IMO_YEARS:
        rows = [r for r in records if r["year"] == year]
        row: Dict[str, Any] = {
            "problems": len(rows),
            "statements": sum(1 for r in rows if r["statement_path"]),
            "solutions": sum(1 for r in rows if r["solution_path"]),
            "lean_proofs": sum(1 for r in rows if r["lean_has_proof"]),
        }
        if include_missing_lean:
            row["missing_lean"] = sorted(
                (r["id"] for r in rows if not r["lean_has_proof"]),
                key=lambda pid: _ID_ORDER.get(pid, len(_ID_ORDER)),
            )
        else:
            for status in STATUS_VALUES:
                row[status] = sum(1 for r in rows if r["status"] == status)
        by_year[str(year)] = row
    return by_year


def compute_by_topic(records: List[Dict[str, Any]]) -> Dict[str, int]:
    counter: Counter = Counter(r["topic"] for r in records)
    by_topic: Dict[str, int] = {
        topic: counter.get(topic, 0) for topic in VALID_TOPICS
    }
    by_topic["unknown"] = counter.get(None, 0)
    for key, value in counter.items():
        if key is not None and key not in VALID_TOPICS:
            by_topic[str(key)] = value
    return dict(sorted(by_topic.items()))


def _upstream_block(lean_doc: Any) -> Dict[str, str]:
    upstream = lean_doc.get("upstream") if isinstance(lean_doc, dict) else None
    upstream = upstream if isinstance(upstream, dict) else {}
    return {
        "name": str(upstream.get("name", "dwrensha/compfiles")),
        "url": str(upstream.get("url", COMPFILES_REPOSITORY)),
        "commit": str(upstream.get("commit", COMPFILES_COMMIT)),
    }


def compute_proof_sources(
    records: List[Dict[str, Any]], lean_doc: Dict[str, Any]
) -> Dict[str, Any]:
    entries = lean_doc.get("entries") if isinstance(lean_doc, dict) else None
    entries = entries if isinstance(entries, dict) else {}
    proof_records = [r for r in records if r["lean_has_proof"]]

    origin_counts: Counter = Counter()
    source_hosts: Counter = Counter()
    unique_source_urls = set()
    theorem_declarations = 0
    unique_theorems = set()
    mathlib_archive_proofs = 0
    proofs_with_upstream_origins = 0
    compfiles_proofs = 0
    imo_collections_proofs = 0

    for record in proof_records:
        entry = entries.get(record["id"])
        entry = entry if isinstance(entry, dict) else {}

        origins = entry.get("upstream_origins") or []
        if isinstance(origins, str):
            origins = [origins]
        if isinstance(origins, list) and origins:
            proofs_with_upstream_origins += 1
            for origin in origins:
                origin_counts[str(origin)] += 1

        names = entry.get("theorem_names") or []
        if isinstance(names, list):
            theorem_declarations += len(names)
            unique_theorems.update(str(name) for name in names)

        if entry.get("also_in_mathlib_archive"):
            mathlib_archive_proofs += 1

        if entry.get("origin") == "vuhung16au/fpt-deekseek/IMO-Collections":
            imo_collections_proofs += 1
        elif str(entry.get("source_path", "")).startswith("Compfiles/"):
            compfiles_proofs += 1

        source = record.get("lean_source")
        if isinstance(source, str) and source:
            unique_source_urls.add(source)
            source_hosts[urlparse(source).netloc] += 1

    return {
        "primary": _upstream_block(lean_doc),
        "total_proofs": len(proof_records),
        "unique_source_urls": len(unique_source_urls),
        "theorem_declarations": theorem_declarations,
        "unique_theorem_names": len(unique_theorems),
        "mathlib_archive_proofs": mathlib_archive_proofs,
        "compfiles_proofs": compfiles_proofs,
        "imo_collections_proofs": imo_collections_proofs,
        "proofs_with_upstream_origins": proofs_with_upstream_origins,
        "upstream_origin_counts": dict(sorted(origin_counts.items())),
        "source_url_hosts": dict(sorted(source_hosts.items())),
    }


def compute_sources(
    records: List[Dict[str, Any]], lean_doc: Dict[str, Any]
) -> Dict[str, Any]:
    statement_urls = [
        r["statement_source"]
        for r in records
        if isinstance(r.get("statement_source"), str)
    ]

    all_references: List[str] = []
    problems_with_solution_source = 0
    for record in records:
        source = record.get("solution_source")
        if not isinstance(source, str) or not source.strip():
            continue
        problems_with_solution_source += 1
        all_references.extend(
            part.strip() for part in source.split(";") if part.strip()
        )

    evanchen_count = sum(
        1
        for url in all_references
        if url.startswith("https://web.evanchen.cc/exams/IMO-")
        and url.endswith("-notes.tex")
    )
    kalva_count = sum(
        1 for url in all_references if url.startswith("https://prase.cz/kalva/imo/isoln/")
    )
    lean_urls = [
        r["lean_source"] for r in records if isinstance(r.get("lean_source"), str)
    ]

    return {
        "statements": {
            "provider": "pythagoras.eisatopon.gr",
            "url_template": STATEMENT_URL_TEMPLATE,
            "problem_count": len(statement_urls),
            "distinct_urls": len(set(statement_urls)),
        },
        "solutions": {
            "evanchen": {
                "provider": "Evan Chen IMO notes",
                "url_template": EVANCHEN_URL_TEMPLATE,
                "problem_count": evanchen_count,
            },
            "kalva": {
                "provider": "Kalva archive (John Scholes)",
                "url_template": KALVA_URL_TEMPLATE,
                "problem_count": kalva_count,
            },
            "problems_with_solution_source": problems_with_solution_source,
            "total_references": len(all_references),
        },
        "lean": {
            **_upstream_block(lean_doc),
            "problem_count": len(lean_urls),
            "distinct_source_urls": len(set(lean_urls)),
        },
    }


def compute_index(
    records: List[Dict[str, Any]], lean_doc: Dict[str, Any]
) -> Dict[str, Any]:
    return {
        "schema_version": SCHEMA_VERSION,
        "dataset": DATASET_NAME,
        "license": LICENSE,
        "toolchain": LEAN_TOOLCHAIN,
        "counts": summarize_records(records),
        "by_year": compute_by_year(records, include_missing_lean=False),
        "by_topic": compute_by_topic(records),
        "proof_sources": compute_proof_sources(records, lean_doc),
    }


def compute_coverage(
    records: List[Dict[str, Any]], lean_doc: Dict[str, Any]
) -> Dict[str, Any]:
    counts = summarize_records(records)
    missing_lean = sorted(
        (r["id"] for r in records if not r["lean_has_proof"]),
        key=lambda pid: _ID_ORDER.get(pid, len(_ID_ORDER)),
    )
    by_year = compute_by_year(records, include_missing_lean=True)
    counts["missing_lean"] = len(missing_lean)
    return {
        "schema_version": SCHEMA_VERSION,
        "dataset": DATASET_NAME,
        "license": LICENSE,
        "toolchain": LEAN_TOOLCHAIN,
        "counts": counts,
        "by_year": by_year,
        "missing_lean": missing_lean,
        "missing_lean_by_year": {
            str(year): by_year[str(year)]["missing_lean"] for year in IMO_YEARS
        },
        "sources": compute_sources(records, lean_doc),
    }


# ---------------------------------------------------------------------------
# Markdown rendering
# ---------------------------------------------------------------------------


def render_coverage_md(
    records: List[Dict[str, Any]],
    coverage: Dict[str, Any],
    proof_sources: Dict[str, Any],
) -> str:
    counts = coverage["counts"]
    by_year = coverage["by_year"]
    missing_lean = coverage["missing_lean"]
    missing_by_year = coverage["missing_lean_by_year"]
    sources = coverage["sources"]
    problems = counts["problems"]
    record_by_id = {r["id"]: r for r in records}

    lines: List[str] = [
        "# IMO Dataset Coverage",
        "",
        "> Generated from `data/metadata.jsonl` by `scripts/build_manifest.py`; do not edit by hand.",
        "",
        f"- **Dataset**: {DATASET_NAME}",
        f"- **Scope**: {problems} problems across {counts['years']} editions (1959-2026, excluding cancelled 1980)",
        f"- **License**: {LICENSE}",
        f"- **Lean toolchain**: `{LEAN_TOOLCHAIN}`",
        "",
        "## Summary",
        "",
        "| Metric | Covered | Total | Coverage |",
        "| --- | ---: | ---: | ---: |",
        f"| Problem statements | {counts['statements']} | {problems} | {_pct(counts['statements'], problems)} |",
        f"| Solutions | {counts['solutions']} | {problems} | {_pct(counts['solutions'], problems)} |",
        f"| Lean 4 proofs | {counts['lean_proofs']} | {problems} | {_pct(counts['lean_proofs'], problems)} |",
        "",
        f"- **Status**: {counts['status']['complete']} complete, {counts['status']['partial']} partial, {counts['status']['missing']} missing",
        f"- **Solution count**: {counts['total_solution_count']} distinct solutions across {counts['solutions']} solution files",
        f"- **Assets**: {counts['assets']} asset files across {sum(1 for r in records if r['assets'])} problems",
        "",
        "## Coverage by year",
        "",
        "| Year | Problems | Statements | Solutions | Lean proofs | Missing Lean | Coverage |",
        "| ---: | ---: | ---: | ---: | ---: | ---: | ---: |",
    ]

    totals = {
        "problems": 0,
        "statements": 0,
        "solutions": 0,
        "lean_proofs": 0,
        "missing_lean": 0,
    }
    for year in IMO_YEARS:
        row = by_year[str(year)]
        missing_count = len(row["missing_lean"])
        totals["problems"] += row["problems"]
        totals["statements"] += row["statements"]
        totals["solutions"] += row["solutions"]
        totals["lean_proofs"] += row["lean_proofs"]
        totals["missing_lean"] += missing_count
        lines.append(
            f"| {year} | {row['problems']} | {row['statements']} | {row['solutions']} "
            f"| {row['lean_proofs']} | {missing_count} "
            f"| {_pct(row['lean_proofs'], row['problems'])} |"
        )
    lines.append(
        f"| **Total** | **{totals['problems']}** | **{totals['statements']}** "
        f"| **{totals['solutions']}** | **{totals['lean_proofs']}** "
        f"| **{totals['missing_lean']}** "
        f"| **{_pct(totals['lean_proofs'], totals['problems'])}** |"
    )
    lines += ["", f"## Missing Lean proofs ({len(missing_lean)})", ""]

    if missing_lean:
        lines.append(
            "Problems that have a statement and solution but no verified Lean 4 proof yet, grouped by year:"
        )
        lines.append("")
        for year in IMO_YEARS:
            ids = missing_by_year[str(year)]
            if not ids:
                continue
            lines.append(f"### {year} ({len(ids)} missing)")
            lines.append("")
            for pid in ids:
                record = record_by_id[pid]
                lines.append(
                    f"- `{pid}` - statement `{record['statement_path']}`, "
                    f"solution `{record['solution_path']}`"
                )
            lines.append("")
    else:
        lines.append("All problems have a verified Lean 4 proof.")
        lines.append("")

    statement_src = sources["statements"]
    solution_src = sources["solutions"]
    lean_src = sources["lean"]
    lines += [
        "## Sources & attribution",
        "",
        f"- **Statements** ({statement_src['problem_count']} problems, "
        f"{statement_src['distinct_urls']} distinct URLs): "
        f"[{statement_src['provider']}]({STATEMENT_URL_TEMPLATE}); "
        "each record's `statement_source` is the exact year URL.",
        f"- **Solutions** ({solution_src['problems_with_solution_source']} problems, "
        f"{solution_src['total_references']} source references):",
        f"  - [{solution_src['evanchen']['provider']}]({EVANCHEN_URL_TEMPLATE}) - "
        f"{solution_src['evanchen']['problem_count']} problems (1997-2026).",
        f"  - [{solution_src['kalva']['provider']}]({KALVA_URL_TEMPLATE}) - "
        f"{solution_src['kalva']['problem_count']} problems (1959-2003).",
        "  - Each record's `solution_source` joins all available reference URLs with `\"; \"`.",
        f"- **Lean 4 proofs** ({lean_src['problem_count']} problems, "
        f"{proof_sources['theorem_declarations']} theorem declarations): "
        f"{proof_sources['compfiles_proofs']} ported from "
        f"[{lean_src['name']}]({lean_src['url']}) at commit `{lean_src['commit']}`; "
        f"{proof_sources['imo_collections_proofs']} ported from the author's private "
        "IMO-Collections repository (`vuhung16au/fpt-deekseek`, commit "
        "`f20261750f660e80531de75f211f588a4eba8547`, used with permission; "
        "see `NOTICE`); "
        f"{proof_sources['mathlib_archive_proofs']} proofs are also in the mathlib4 "
        "`Archive/Imo` collection.",
        f"- **License**: {LICENSE}. See `NOTICE` for third-party attributions.",
        "",
    ]
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Serialisation / writing
# ---------------------------------------------------------------------------


def render_metadata_jsonl(records: List[Dict[str, Any]]) -> str:
    return "".join(
        json.dumps(record, ensure_ascii=False) + "\n" for record in records
    )


def render_json(obj: Any) -> str:
    return json.dumps(obj, indent=2, ensure_ascii=False, sort_keys=True) + "\n"


def build_file_contents(root: Path) -> Dict[Path, str]:
    """Compute all four output files' deterministic contents."""
    root = Path(root).resolve()
    inputs = load_inputs(root)
    records = build_records(root, inputs)
    lean_doc = inputs[2]
    index = compute_index(records, lean_doc)
    coverage = compute_coverage(records, lean_doc)
    coverage_md = render_coverage_md(records, coverage, index["proof_sources"])
    return {
        root / "data" / "metadata.jsonl": render_metadata_jsonl(records),
        root / "data" / "index.json": render_json(index),
        root / "coverage.json": render_json(coverage),
        root / "coverage.md": coverage_md,
    }


def write_outputs(
    files: Dict[Path, str], *, check: bool = False
) -> List[Path]:
    """Write outputs atomically; return paths whose on-disk content changed."""
    changed: List[Path] = []
    for path, content in files.items():
        existing: Optional[str] = None
        if path.is_file():
            existing = path.read_text(encoding="utf-8")
        if existing == content:
            continue
        changed.append(path)
        if check:
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        tmp_path = path.with_name(path.name + ".tmp")
        tmp_path.write_text(content, encoding="utf-8", newline="\n")
        os.replace(tmp_path, path)
    return changed


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Build the deterministic IMO dataset manifest and coverage reports."
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root (defaults to this checkout).",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Do not write; exit non-zero if any output is out of date.",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()
    try:
        files = build_file_contents(root)
    except ManifestError as exc:
        print(f"[build_manifest] ERROR: {exc}", file=sys.stderr)
        return 2
    changed = write_outputs(files, check=args.check)

    if args.check:
        if changed:
            print(
                "[build_manifest] OUT OF DATE: "
                + ", ".join(str(p.relative_to(root)) for p in changed)
            )
            return 1
        print("[build_manifest] OK: all outputs are up to date")
        return 0

    for path in files:
        rel = path.relative_to(root).as_posix()
        state = "wrote" if path in changed else "unchanged"
        print(f"[build_manifest] {state}: {rel}")

    index = json.loads(files[root / "data" / "index.json"])
    counts = index["counts"]
    status = counts["status"]
    print(
        "[build_manifest] records: "
        f"{counts['problems']} problems / {counts['years']} years | "
        f"statements: {counts['statements']} | solutions: {counts['solutions']} "
        f"({counts['total_solution_count']} distinct solutions) | "
        f"Lean proofs: {counts['lean_proofs']} ({counts['coverage'] * 100:.1f}%) | "
        f"status: complete={status['complete']} partial={status['partial']} "
        f"missing={status['missing']} | assets: {counts['assets']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
