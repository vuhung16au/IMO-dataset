#!/usr/bin/env python3
"""Export the IMO dataset to a Hugging Face-ready Parquet file.

Reads ``data/metadata.jsonl`` plus the files it references, checks the manifest
for internal consistency, and writes ``data/train.parquet`` with an explicit
PyArrow schema and a deterministic (chronological) row order.

``--check`` reloads an existing Parquet file and re-verifies the release
invariants: exact column list/types, 404 rows, non-empty statements and
solutions, 404 non-null Lean proofs, and consistency with ``data/metadata.jsonl``,
``data/index.json`` and ``data/lean_audit.json`` when those files are present.

Dependencies (pandas + pyarrow) live in a gitignored virtualenv under
``.cache/`` and are never added to the repository's runtime dependencies:

    python3 -m venv .cache/hf_venv
    .cache/hf_venv/bin/python -m pip install 'pandas>=2.2' 'pyarrow>=20'
    .cache/hf_venv/bin/python scripts/export_hf.py
    .cache/hf_venv/bin/python scripts/export_hf.py --check

Running ``python3 scripts/export_hf.py`` without activating the virtualenv also
works when ``.cache/hf_venv`` exists for the same Python minor version; the
script adds its ``site-packages`` to ``sys.path`` automatically.

Exit codes: 0 = success, 1 = validation failure, 2 = missing dependency or
bad command-line usage.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any, NoReturn, Sequence

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:  # allow `python3 scripts/export_hf.py` from any cwd
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import IMO_YEARS, all_problem_ids, problem_count, problem_id

DEFAULT_METADATA = REPO_ROOT / "data" / "metadata.jsonl"
DEFAULT_OUTPUT = REPO_ROOT / "data" / "train.parquet"
DEFAULT_INDEX = REPO_ROOT / "data" / "index.json"
DEFAULT_AUDIT = REPO_ROOT / "data" / "lean_audit.json"

# Release invariants. 404 problems (1959-2026, excluding cancelled 1980);
# 404 sorry-free Lean 4 proofs as of the v1.0 release.
EXPECTED_ROWS = 404
EXPECTED_LEAN_PROOFS = 404
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.37.1"
EXPECTED_LICENSE = "Apache-2.0"

VALID_TOPICS = frozenset({"algebra", "number_theory", "geometry", "combinatorics"})
VALID_STATUS = frozenset({"complete", "partial", "missing"})

ID_RE = re.compile(r"imo_(\d{4})_p(\d+)")
SOLUTION_HEADING_RE = re.compile(r"\\subsection\*\{Solution\s+(\d+)\}")

# PRD section 4 metadata field order, followed by the embedded content fields.
METADATA_FIELDS: list[str] = [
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
]
CONTENT_FIELDS: list[str] = ["statement", "solution", "lean_code"]
COLUMNS: list[str] = METADATA_FIELDS + CONTENT_FIELDS


class DatasetError(Exception):
    """Raised when the manifest or the exported Parquet fails validation."""


# ---------------------------------------------------------------------------
# Dependency bootstrap (pandas + pyarrow from the gitignored local venv)
# ---------------------------------------------------------------------------


def _bootstrap_local_deps() -> None:
    """Import pandas/pyarrow, falling back to ``.cache/hf_venv`` if present."""
    try:
        import pandas  # noqa: F401
        import pyarrow  # noqa: F401
        return
    except Exception:
        pass

    tag = f"python{sys.version_info.major}.{sys.version_info.minor}"
    for site in sorted((REPO_ROOT / ".cache").glob(f"hf_venv/lib/{tag}/site-packages")):
        if site.is_dir() and str(site) not in sys.path:
            sys.path.insert(0, str(site))
            try:
                import pandas  # noqa: F401
                import pyarrow  # noqa: F401
                return
            except Exception:
                sys.path.remove(str(site))

    sys.stderr.write(
        "error: this script needs pandas and pyarrow, which are not importable with "
        f"this interpreter ({sys.executable}).\n"
        "Install them in an isolated, gitignored virtualenv under .cache/ (do not add "
        "them to the repository's dependencies):\n"
        "  python3 -m venv .cache/hf_venv\n"
        "  .cache/hf_venv/bin/python -m pip install 'pandas>=2.2' 'pyarrow>=20'\n"
        "  .cache/hf_venv/bin/python scripts/export_hf.py [--check]\n"
    )
    raise SystemExit(2)


_bootstrap_local_deps()

import pandas as pd  # noqa: E402
import pyarrow as pa  # noqa: E402
import pyarrow.parquet as pq  # noqa: E402


# ---------------------------------------------------------------------------
# Schema
# ---------------------------------------------------------------------------


def build_schema() -> pa.Schema:
    """Return the explicit, version-independent Arrow schema for train.parquet."""
    return pa.schema(
        [
            pa.field("id", pa.string(), nullable=False),
            pa.field("year", pa.int32(), nullable=False),
            pa.field("problem_number", pa.int32(), nullable=False),
            pa.field("topic", pa.string(), nullable=True),
            pa.field("statement_path", pa.string(), nullable=True),
            pa.field("statement_source", pa.string(), nullable=True),
            pa.field("solution_path", pa.string(), nullable=True),
            pa.field("solution_source", pa.string(), nullable=True),
            pa.field("solution_count", pa.int32(), nullable=False),
            pa.field("assets", pa.list_(pa.string()), nullable=False),
            pa.field("lean_path", pa.string(), nullable=True),
            pa.field("lean_source", pa.string(), nullable=True),
            pa.field("lean_has_proof", pa.bool_(), nullable=False),
            pa.field("lean_toolchain", pa.string(), nullable=False),
            pa.field("license", pa.string(), nullable=False),
            pa.field("status", pa.string(), nullable=False),
            pa.field("statement", pa.string(), nullable=False),
            pa.field("solution", pa.string(), nullable=False),
            pa.field("lean_code", pa.string(), nullable=True),
        ]
    )


# ---------------------------------------------------------------------------
# Validation helpers
# ---------------------------------------------------------------------------


def _display(path: Path) -> str:
    try:
        return path.resolve().relative_to(REPO_ROOT).as_posix()
    except (OSError, ValueError):
        return str(path)


def _fail(message: str) -> NoReturn:
    raise DatasetError(message)


def _raise_errors(context: str, errors: list[str]) -> None:
    """Raise one DatasetError listing all problems (capped for readability)."""
    if not errors:
        return
    limit = 40
    shown = errors[:limit]
    more = len(errors) - len(shown)
    plural = "problem" if len(errors) == 1 else "problems"
    lines = [f"{context}: {len(errors)} {plural} found"]
    lines += [f"  - {item}" for item in shown]
    if more:
        lines.append(f"  ... and {more} more")
    raise DatasetError("\n".join(lines))


def _read_jsonl(path: Path) -> list[tuple[int, dict[str, Any]]]:
    """Read metadata.jsonl, returning (1-based line number, object) pairs."""
    if not path.is_file():
        _fail(
            f"metadata file not found: {_display(path)}\n"
            "Build the manifest first:  python3 scripts/build_manifest.py"
        )
    try:
        raw_lines = path.read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeDecodeError) as exc:
        _fail(f"cannot read metadata file {_display(path)}: {exc}")

    records: list[tuple[int, dict[str, Any]]] = []
    errors: list[str] = []
    for lineno, raw in enumerate(raw_lines, 1):
        if not raw.strip():
            continue
        try:
            obj = json.loads(raw)
        except json.JSONDecodeError as exc:
            errors.append(f"{_display(path)}:{lineno}: invalid JSON ({exc})")
            continue
        if not isinstance(obj, dict):
            errors.append(f"{_display(path)}:{lineno}: expected a JSON object, got {type(obj).__name__}")
            continue
        records.append((lineno, obj))

    _raise_errors(f"cannot parse {_display(path)}", errors)
    if not records:
        _fail(f"metadata file is empty: {_display(path)}")
    return records


def _resolve_rel_file(value: Any, field: str, where: str, errors: list[str]) -> Path | None:
    """Validate a repo-root-relative file path and return the absolute path."""
    if not isinstance(value, str) or not value.strip():
        errors.append(
            f"{where}: {field} must be a non-empty repo-relative path string, got {value!r}"
        )
        return None
    rel = Path(value)
    if rel.is_absolute() or ".." in rel.parts:
        errors.append(f"{where}: {field}={value!r} must be repo-relative and must not contain '..'")
        return None
    full = REPO_ROOT / rel
    try:
        full.resolve().relative_to(REPO_ROOT.resolve())
    except (OSError, ValueError):
        errors.append(f"{where}: {field}={value!r} escapes the repository root")
        return None
    if not full.is_file():
        errors.append(f"{where}: {field}={value!r} does not exist (run the build step first)")
        return None
    return full


def _read_text(path: Path, label: str, where: str, errors: list[str]) -> str:
    """Read a UTF-8 text file, recording clear errors for unreadable/empty files."""
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        errors.append(f"{where}: {label} is not valid UTF-8 ({_display(path)}): {exc}")
        return ""
    except OSError as exc:
        errors.append(f"{where}: cannot read {label} ({_display(path)}): {exc}")
        return ""
    if not text.strip():
        errors.append(f"{where}: {label} is empty ({_display(path)})")
    return text


# ---------------------------------------------------------------------------
# Load + validate metadata and referenced content
# ---------------------------------------------------------------------------


def load_and_validate(metadata_path: Path) -> list[dict[str, Any]]:
    """Load metadata.jsonl, validate every record, and embed file contents.

    Returns rows sorted by (year, problem_number) for deterministic output.
    Raises DatasetError with an aggregated, readable report on any problem.
    """
    records = _read_jsonl(metadata_path)
    errors: list[str] = []

    if len(records) != EXPECTED_ROWS:
        errors.append(
            f"expected exactly {EXPECTED_ROWS} records in {_display(metadata_path)}, "
            f"found {len(records)}"
        )

    expected_ids = all_problem_ids()
    if len(expected_ids) != EXPECTED_ROWS:
        _fail(
            f"internal error: scripts/common.py lists {len(expected_ids)} problem ids, "
            f"expected {EXPECTED_ROWS}"
        )

    seen: dict[str, int] = {}
    rows: list[dict[str, Any]] = []

    for lineno, rec in records:
        rid = rec.get("id")
        where = f"{_display(metadata_path)}:{lineno}"
        if isinstance(rid, str) and ID_RE.fullmatch(rid):
            where += f" ({rid})"

        missing = [name for name in METADATA_FIELDS if name not in rec]
        extra = sorted(set(rec) - set(METADATA_FIELDS))
        if missing:
            errors.append(f"{where}: missing metadata field(s): {', '.join(missing)}")
        if extra:
            errors.append(f"{where}: unexpected metadata field(s): {', '.join(extra)}")
        if missing:
            continue

        # --- identity / year / problem number -----------------------------
        id_match = ID_RE.fullmatch(rid) if isinstance(rid, str) else None
        if not isinstance(rid, str) or not rid:
            errors.append(f"{where}: id must be a non-empty string, got {rid!r}")
        elif id_match is None:
            errors.append(f"{where}: id {rid!r} does not match 'imo_YYYY_pX'")
        if isinstance(rid, str) and rid:
            if rid in seen:
                errors.append(f"{where}: duplicate id {rid!r} (first seen at line {seen[rid]})")
            else:
                seen[rid] = lineno

        year = rec["year"]
        number = rec["problem_number"]
        year_ok = type(year) is int and year in IMO_YEARS
        number_ok = type(number) is int
        if not year_ok:
            errors.append(
                f"{where}: year must be one of the {len(IMO_YEARS)} IMO years "
                f"(1959-2026, excluding 1980), got {year!r}"
            )
        if not number_ok:
            errors.append(f"{where}: problem_number must be an integer, got {number!r}")
        elif year_ok and not (1 <= number <= problem_count(year)):
            errors.append(
                f"{where}: problem_number {number} out of range for {year} "
                f"(1..{problem_count(year)})"
            )
            number_ok = False
        if year_ok and number_ok and id_match is not None and rid != problem_id(year, number):
            errors.append(
                f"{where}: id {rid!r} inconsistent with year={year}, "
                f"problem_number={number} (expected {problem_id(year, number)!r})"
            )

        # --- topic / sources ----------------------------------------------
        topic = rec["topic"]
        if topic is not None and (not isinstance(topic, str) or topic not in VALID_TOPICS):
            errors.append(
                f"{where}: topic must be null or one of {sorted(VALID_TOPICS)}, got {topic!r}"
            )

        for field in ("statement_source", "solution_source"):
            value = rec[field]
            if value is not None and not (isinstance(value, str) and value.strip()):
                errors.append(f"{where}: {field} must be null or a non-empty string, got {value!r}")

        # --- paths / assets ------------------------------------------------
        statement_file = _resolve_rel_file(rec["statement_path"], "statement_path", where, errors)
        solution_file = _resolve_rel_file(rec["solution_path"], "solution_path", where, errors)

        assets = rec["assets"]
        if not isinstance(assets, list) or not all(isinstance(a, str) for a in assets):
            errors.append(
                f"{where}: assets must be a list of repo-relative path strings, got {assets!r}"
            )
            assets = []
        else:
            if len(set(assets)) != len(assets):
                errors.append(f"{where}: assets contains duplicate entries")
            for i, asset in enumerate(assets):
                _resolve_rel_file(asset, f"assets[{i}]", where, errors)

        # --- solution count -------------------------------------------------
        solution_count = rec["solution_count"]
        if type(solution_count) is not int or solution_count < 1:
            errors.append(f"{where}: solution_count must be a positive integer, got {solution_count!r}")

        # --- Lean fields ----------------------------------------------------
        lean_path = rec["lean_path"]
        lean_source = rec["lean_source"]
        lean_has_proof = rec["lean_has_proof"]
        if type(lean_has_proof) is not bool:
            errors.append(f"{where}: lean_has_proof must be a boolean, got {lean_has_proof!r}")
            lean_has_proof = None
        lean_file: Path | None = None
        if lean_path is None:
            if lean_has_proof is True:
                errors.append(f"{where}: lean_has_proof is true but lean_path is null")
            if lean_source is not None:
                errors.append(
                    f"{where}: lean_source must be null when lean_path is null, got {lean_source!r}"
                )
        else:
            lean_file = _resolve_rel_file(lean_path, "lean_path", where, errors)
            if lean_has_proof is False:
                errors.append(f"{where}: lean_path is set but lean_has_proof is false")
            if not (isinstance(lean_source, str) and lean_source.strip()):
                errors.append(f"{where}: lean_source must be a non-empty string when lean_path is set")

        toolchain = rec["lean_toolchain"]
        if toolchain != EXPECTED_TOOLCHAIN:
            errors.append(
                f"{where}: lean_toolchain must be {EXPECTED_TOOLCHAIN!r}, got {toolchain!r}"
            )
        if rec["license"] != EXPECTED_LICENSE:
            errors.append(f"{where}: license must be {EXPECTED_LICENSE!r}, got {rec['license']!r}")
        status = rec["status"]
        if not isinstance(status, str) or status not in VALID_STATUS:
            errors.append(f"{where}: status must be one of {sorted(VALID_STATUS)}, got {status!r}")

        # --- embedded content ----------------------------------------------
        statement = _read_text(statement_file, "statement", where, errors) if statement_file else ""
        solution = _read_text(solution_file, "solution", where, errors) if solution_file else ""
        if solution_file and solution:
            headings = [int(n) for n in SOLUTION_HEADING_RE.findall(solution)]
            if type(solution_count) is int and len(headings) != solution_count:
                errors.append(
                    f"{where}: solution_count={solution_count} but the solution file contains "
                    f"{len(headings)} '\\subsection*{{Solution N}}' heading(s)"
                )
            if not headings:
                errors.append(f"{where}: solution has no '\\subsection*{{Solution N}}' heading")
            elif headings != list(range(1, len(headings) + 1)):
                errors.append(
                    f"{where}: solution headings are not numbered sequentially from 1: {headings}"
                )

        lean_code: str | None = None
        if lean_file is not None:
            lean_code = _read_text(lean_file, "lean_path file", where, errors)

        # --- status consistency --------------------------------------------
        if isinstance(status, str) and status in VALID_STATUS:
            if status == "complete" and lean_has_proof is not True:
                errors.append(f"{where}: status 'complete' requires lean_has_proof=true")
            if status == "partial" and lean_has_proof is True:
                errors.append(f"{where}: status 'partial' conflicts with lean_has_proof=true")
            if status == "missing":
                errors.append(
                    f"{where}: status 'missing' conflicts with present statement/solution files "
                    "(records without content must already have been rejected above)"
                )

        row: dict[str, Any] = {name: rec[name] for name in METADATA_FIELDS}
        row["assets"] = list(assets)
        row["statement"] = statement
        row["solution"] = solution
        row["lean_code"] = lean_code
        rows.append(row)

    # --- completeness of the 404-problem release ---------------------------
    expected_set = set(expected_ids)
    seen_set = set(seen)
    missing_ids = [i for i in expected_ids if i not in seen_set]
    unexpected_ids = sorted(seen_set - expected_set)
    if missing_ids:
        errors.append(
            f"missing {len(missing_ids)} expected problem id(s): {', '.join(missing_ids[:12])}"
            + (" ..." if len(missing_ids) > 12 else "")
        )
    if unexpected_ids:
        errors.append(
            f"unexpected problem id(s) not in the 404-problem release: {', '.join(unexpected_ids[:12])}"
            + (" ..." if len(unexpected_ids) > 12 else "")
        )
    if len(rows) != EXPECTED_ROWS and not missing_ids and not unexpected_ids:
        errors.append(f"built {len(rows)} rows from {len(records)} records, expected {EXPECTED_ROWS}")

    _raise_errors(f"metadata validation failed ({_display(metadata_path)})", errors)

    # Deterministic row order: chronological, then problem number.
    rows.sort(key=lambda row: (row["year"], row["problem_number"]))
    return rows


# ---------------------------------------------------------------------------
# Build / write / summarise
# ---------------------------------------------------------------------------


def build_table(rows: list[dict[str, Any]]) -> pa.Table:
    """Build the Arrow table with the explicit release schema."""
    schema = build_schema()
    try:
        arrays = [pa.array([row[field.name] for row in rows], type=field.type) for field in schema]
        return pa.Table.from_arrays(arrays, schema=schema)
    except (pa.ArrowInvalid, pa.ArrowTypeError, KeyError) as exc:
        _fail(f"failed to build the Arrow table from validated rows: {exc}")


def write_parquet(table: pa.Table, output: Path) -> None:
    """Write the Parquet artifact atomically with deterministic settings."""
    output.parent.mkdir(parents=True, exist_ok=True)
    tmp = output.with_name(f".{output.name}.tmp")
    try:
        pq.write_table(
            table,
            tmp,
            compression="zstd",
            compression_level=3,
            use_dictionary=True,
            write_statistics=True,
            data_page_version="1.0",
            version="2.6",
        )
        tmp.replace(output)
    finally:
        if tmp.exists():
            try:
                tmp.unlink()
            except OSError:
                pass


def compute_stats(table: pa.Table) -> dict[str, Any]:
    """Compute the summary statistics printed by export/check (via pandas)."""
    df = table.to_pandas()
    return {
        "rows": int(len(df)),
        "columns": int(len(df.columns)),
        "years": int(df["year"].nunique()),
        "year_min": int(df["year"].min()),
        "year_max": int(df["year"].max()),
        "statements_nonempty": int((df["statement"].fillna("").str.strip() != "").sum()),
        "solutions_nonempty": int((df["solution"].fillna("").str.strip() != "").sum()),
        "solution_count": int(df["solution_count"].sum()),
        "lean_proofs": int(df["lean_has_proof"].sum()),
        "lean_code_nonnull": int(df["lean_code"].notna().sum()),
        "assets": int(df["assets"].map(lambda a: len(a) if a is not None else 0).sum()),
        "topics": {
            str(k): int(v)
            for k, v in df["topic"].fillna("(null)").value_counts().sort_index().items()
        },
        "status": {
            str(k): int(v) for k, v in df["status"].value_counts().sort_index().items()
        },
    }


def _sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _format_size(num_bytes: int) -> str:
    return f"{num_bytes:,} bytes ({num_bytes / (1024 * 1024):.2f} MiB)"


def _print_stats(stats: dict[str, Any]) -> None:
    topics = ", ".join(f"{key}={value}" for key, value in stats["topics"].items())
    status = ", ".join(f"{key}={value}" for key, value in stats["status"].items())
    print(f"  years:             {stats['years']} ({stats['year_min']}-{stats['year_max']}, excluding 1980)")
    print(f"  statements:        {stats['statements_nonempty']}/{stats['rows']} non-empty")
    print(
        f"  solutions:         {stats['solutions_nonempty']}/{stats['rows']} non-empty "
        f"({stats['solution_count']} solutions total)"
    )
    print(
        f"  Lean proofs:       {stats['lean_proofs']} (lean_code non-null: "
        f"{stats['lean_code_nonnull']}; no proof: {stats['rows'] - stats['lean_proofs']})"
    )
    print(f"  assets:            {stats['assets']}")
    print(f"  topics:            {topics}")
    print(f"  status:            {status}")


# ---------------------------------------------------------------------------
# --check: verify a written Parquet artifact
# ---------------------------------------------------------------------------


def _check_lean_audit(audit_path: Path | None, proof_rows: int, errors: list[str]) -> bool:
    """Cross-check data/lean_audit.json against the Parquet release.

    Returns True when an audit file existed and was checked (whether or not it
    passed; failures are appended to ``errors``). Returns False when absent, so
    the Parquet can still be checked in isolation before verification runs.
    """
    if audit_path is None or not audit_path.is_file():
        return False

    label = _display(audit_path)
    try:
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        errors.append(f"cannot read {label}: {exc}")
        return True
    if not isinstance(audit, dict):
        errors.append(f"{label}: expected a JSON object")
        return True

    summary = audit.get("summary")
    if not isinstance(summary, dict):
        errors.append(f"{label}: missing 'summary' object")
        return True
    build = audit.get("build") if isinstance(audit.get("build"), dict) else {}
    static = audit.get("static_scan") if isinstance(audit.get("static_scan"), dict) else {}
    axiom_audit = audit.get("axiom_audit") if isinstance(audit.get("axiom_audit"), dict) else {}

    def flag(condition: bool, message: str) -> None:
        if not condition:
            errors.append(f"{label}: {message}")

    flag(summary.get("all_ok") is True, "summary.all_ok is not true — Lean verification has not passed")
    flag(build.get("ok") is True, "build.ok is not true — `lake build Problems` did not pass")
    flag(static.get("ok") is True, "static_scan.ok is not true — the sorry/admit static scan did not pass")
    flag(axiom_audit.get("ok") is True, "axiom_audit.ok is not true — the #print axioms audit did not pass")
    flag(
        audit.get("lean_toolchain") == EXPECTED_TOOLCHAIN,
        f"lean_toolchain is not {EXPECTED_TOOLCHAIN!r}",
    )
    flag(not summary.get("violations"), f"axiom violations reported: {summary.get('violations')!r}")
    flag(
        summary.get("files") == proof_rows,
        f"summary.files={summary.get('files')!r} disagrees with the {proof_rows} proof rows in the Parquet file",
    )
    flag(
        build.get("file_count") == proof_rows,
        f"build.file_count={build.get('file_count')!r} disagrees with the {proof_rows} proof rows in the Parquet file",
    )

    theorems = audit.get("theorems")
    n_theorems = len(theorems) if isinstance(theorems, dict) else None
    flag(
        isinstance(theorems, dict) and n_theorems == summary.get("theorems"),
        f"theorems map size ({n_theorems!r}) disagrees with summary.theorems ({summary.get('theorems')!r})",
    )
    flag(
        summary.get("theorems_audited") == summary.get("theorems"),
        f"not all theorems were audited ({summary.get('theorems_audited')!r}/{summary.get('theorems')!r})",
    )
    flag(
        axiom_audit.get("parsed") == axiom_audit.get("expected") == summary.get("theorems"),
        f"axiom_audit parsed {axiom_audit.get('parsed')!r}/{axiom_audit.get('expected')!r} "
        f"does not match summary.theorems {summary.get('theorems')!r}",
    )

    allowed = audit.get("allowed_axioms")
    used = summary.get("axioms_used")
    if isinstance(allowed, list) and isinstance(used, list):
        extra = sorted(set(used) - set(allowed))
        flag(not extra, f"axioms_used includes non-allowed axiom(s): {', '.join(map(str, extra))}")
        flag(
            "sorryAx" not in allowed and "sorryAx" not in used,
            "sorryAx is present in the axiom report",
        )
    else:
        errors.append(f"{label}: missing allowed_axioms / axioms_used lists")

    if isinstance(theorems, dict):
        not_ok = [
            name for name, entry in theorems.items()
            if not isinstance(entry, dict) or entry.get("ok") is not True
        ]
        flag(
            not not_ok,
            f"{len(not_ok)} theorem(s) are not ok: {', '.join(map(str, not_ok[:8]))}",
        )
        if isinstance(allowed, list):
            bad_axioms = [
                name for name, entry in theorems.items()
                if isinstance(entry, dict)
                and any(axiom not in allowed for axiom in (entry.get("axioms") or []))
            ]
            flag(
                not bad_axioms,
                f"{len(bad_axioms)} theorem(s) use non-allowed axioms: "
                f"{', '.join(map(str, bad_axioms[:8]))}",
            )
    return True


def verify_parquet(
    output: Path,
    expected_lean: int,
    *,
    metadata_path: Path | None = None,
    index_path: Path | None = None,
    audit_path: Path | None = None,
) -> pa.Table:
    """Verify a Parquet artifact against the release invariants.

    When ``metadata_path`` / ``index_path`` / ``audit_path`` exist they are
    cross-checked as well so a stale or unverified export cannot pass.
    Raises DatasetError with all findings.
    """
    if not output.is_file():
        _fail(
            f"Parquet file not found: {_display(output)}\n"
            "Build it first:  .cache/hf_venv/bin/python scripts/export_hf.py"
        )
    try:
        table = pq.read_table(output)
    except Exception as exc:  # pyarrow raises ArrowInvalid / OSError depending on failure
        _fail(f"cannot read Parquet file {_display(output)}: {exc}")

    errors: list[str] = []
    schema = build_schema()

    # --- schema ------------------------------------------------------------
    if table.column_names != COLUMNS:
        errors.append(
            "column mismatch: expected [" + ", ".join(COLUMNS) + "]; got ["
            + ", ".join(table.column_names) + "]"
        )
    else:
        for field in schema:
            actual = table.schema.field(field.name)
            if actual.type != field.type:
                errors.append(f"column {field.name!r}: expected type {field.type}, got {actual.type}")
            if actual.nullable != field.nullable:
                errors.append(
                    f"column {field.name!r}: expected nullable={field.nullable}, got {actual.nullable}"
                )
    if table.schema.metadata:
        # Metadata is not part of the contract but is harmless; report only if unexpected keys.
        pass
    if errors:
        _raise_errors(f"Parquet schema verification failed ({_display(output)})", errors)

    data = table.to_pydict()
    n = table.num_rows

    # --- row count / ids / order -------------------------------------------
    if n != EXPECTED_ROWS:
        errors.append(f"row count is {n}, expected {EXPECTED_ROWS}")

    ids = data["id"]
    id_set = set(ids)
    if len(id_set) != len(ids):
        duplicates = sorted({rid for rid in ids if ids.count(rid) > 1})
        errors.append(f"duplicate id(s): {', '.join(duplicates[:10])}")
    expected_ids = all_problem_ids()
    missing_ids = [rid for rid in expected_ids if rid not in id_set]
    extra_ids = sorted(id_set - set(expected_ids))
    if missing_ids:
        errors.append(
            f"missing {len(missing_ids)} expected id(s): {', '.join(missing_ids[:10])}"
            + (" ..." if len(missing_ids) > 10 else "")
        )
    if extra_ids:
        errors.append(f"unexpected id(s): {', '.join(extra_ids[:10])}")
    if not missing_ids and not extra_ids and ids != expected_ids:
        errors.append(
            "row order is not deterministic chronological order "
            "(expected stats sorted by year, problem_number — rerun export_hf.py)"
        )

    # --- non-empty statements / solutions ----------------------------------
    for column in ("statement", "solution"):
        bad = [
            ids[i]
            for i, value in enumerate(data[column])
            if not isinstance(value, str) or not value.strip()
        ]
        if bad:
            errors.append(f"{column}: {len(bad)} null/empty value(s): {', '.join(bad[:10])}")

    # --- Lean columns -------------------------------------------------------
    lean_path = data["lean_path"]
    lean_code = data["lean_code"]
    lean_source = data["lean_source"]
    has_proof = data["lean_has_proof"]
    n_code = sum(value is not None for value in lean_code)
    n_has = sum(value is True for value in has_proof)
    n_path = sum(value is not None for value in lean_path)
    if n_code != expected_lean:
        errors.append(f"lean_code non-null count is {n_code}, expected {expected_lean}")
    if n_has != expected_lean:
        errors.append(f"lean_has_proof=true count is {n_has}, expected {expected_lean}")
    if n_path != expected_lean:
        errors.append(f"lean_path non-null count is {n_path}, expected {expected_lean}")

    inconsistent: list[str] = []
    for i in range(n):
        path_set = lean_path[i] is not None
        code_set = lean_code[i] is not None
        proof_set = has_proof[i] is True
        if not (path_set == code_set == proof_set):
            inconsistent.append(ids[i])
            continue
        if code_set and (not isinstance(lean_code[i], str) or not lean_code[i].strip()):
            errors.append(f"{ids[i]}: lean_code is null/empty for a proof row")
        if proof_set and (not isinstance(lean_source[i], str) or not lean_source[i].strip()):
            errors.append(f"{ids[i]}: lean_source is missing for a proof row")
        if not proof_set and lean_source[i] is not None:
            errors.append(f"{ids[i]}: lean_source must be null for a no-proof row")
    if inconsistent:
        errors.append(
            f"{len(inconsistent)} row(s) where lean_path/lean_code/lean_has_proof disagree: "
            + ", ".join(inconsistent[:10])
        )

    # --- solution_count vs headings ----------------------------------------
    bad_counts: list[str] = []
    solution_counts = data["solution_count"]
    for i in range(n):
        solution = data["solution"][i] if isinstance(data["solution"][i], str) else ""
        headings = [int(m) for m in SOLUTION_HEADING_RE.findall(solution)]
        if len(headings) != solution_counts[i] or headings != list(range(1, len(headings) + 1)):
            bad_counts.append(ids[i])
    if bad_counts:
        errors.append(
            f"solution_count / '\\subsection*{{Solution N}}' mismatch for {len(bad_counts)} row(s): "
            + ", ".join(bad_counts[:10])
        )

    # --- referenced files exist on disk -------------------------------------
    missing_files: list[str] = []
    for i in range(n):
        for column in ("statement_path", "solution_path", "lean_path"):
            rel = data[column][i]
            if rel is not None and not (REPO_ROOT / rel).is_file():
                missing_files.append(f"{ids[i]}:{column}={rel}")
        for asset in data["assets"][i]:
            if not (REPO_ROOT / asset).is_file():
                missing_files.append(f"{ids[i]}:asset={asset}")
    if missing_files:
        errors.append(
            f"{len(missing_files)} referenced file(s) missing on disk: "
            + ", ".join(missing_files[:8])
        )

    # --- optional cross-check against data/index.json -----------------------
    assets_total = sum(len(assets) for assets in data["assets"])
    total_solutions = sum(solution_counts)
    if index_path is not None and index_path.is_file():
        try:
            index = json.loads(index_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            errors.append(f"cannot read {_display(index_path)}: {exc}")
            index = None
        if isinstance(index, dict):
            counts = index.get("counts")
            if not isinstance(counts, dict):
                errors.append(f"{_display(index_path)}: missing 'counts' object")
            else:
                derived = {
                    "problems": n,
                    "statements": sum(
                        1 for value in data["statement"] if isinstance(value, str) and value.strip()
                    ),
                    "solutions": sum(
                        1 for value in data["solution"] if isinstance(value, str) and value.strip()
                    ),
                    "lean_proofs": n_has,
                    "assets": assets_total,
                    "total_solution_count": total_solutions,
                }
                for key, value in derived.items():
                    if key in counts and counts[key] != value:
                        errors.append(
                            f"{_display(index_path)}: counts.{key}={counts[key]!r} disagrees "
                            f"with parquet-derived {value}"
                        )

    # --- optional cross-check against data/lean_audit.json --------------------
    _check_lean_audit(audit_path, n_has, errors)

    # --- optional source-of-truth comparison with metadata.jsonl -------------
    if metadata_path is not None and metadata_path.is_file():
        expected_rows = load_and_validate(metadata_path)
        expected_table = build_table(expected_rows)
        if not table.equals(expected_table):
            differing = [
                name
                for name in COLUMNS
                if name in table.column_names
                and table[name].to_pylist() != expected_table[name].to_pylist()
            ]
            if differing:
                errors.append(
                    "Parquet content is out of date with data/metadata.jsonl and/or the source "
                    "files in column(s): " + ", ".join(differing) + " — rerun scripts/export_hf.py"
                )
            else:
                errors.append(
                    "Parquet schema/encoding differs from a fresh build of data/metadata.jsonl — "
                    "rerun scripts/export_hf.py"
                )

    _raise_errors(f"Parquet verification failed ({_display(output)})", errors)
    return table


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Export or verify data/train.parquet for the IMO dataset (Hugging Face release).",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Examples:\n"
            "  .cache/hf_venv/bin/python scripts/export_hf.py\n"
            "  .cache/hf_venv/bin/python scripts/export_hf.py --check\n"
        ),
    )
    parser.add_argument(
        "--metadata",
        type=Path,
        default=DEFAULT_METADATA,
        help=f"metadata JSONL path (default: {_display(DEFAULT_METADATA)})",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help=f"Parquet path (default: {_display(DEFAULT_OUTPUT)})",
    )
    parser.add_argument(
        "--index",
        type=Path,
        default=DEFAULT_INDEX,
        help=(
            "index.json for optional count cross-checks in --check "
            f"(default: {_display(DEFAULT_INDEX)})"
        ),
    )
    parser.add_argument(
        "--audit",
        type=Path,
        default=DEFAULT_AUDIT,
        help=(
            "lean_audit.json for the optional verification cross-check "
            f"(default: {_display(DEFAULT_AUDIT)})"
        ),
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="verify an existing Parquet artifact instead of writing one",
    )
    parser.add_argument(
        "--expected-lean-proofs",
        type=int,
        default=EXPECTED_LEAN_PROOFS,
        help=(
            "expected number of rows with lean_code/lean_path set "
            f"(default: {EXPECTED_LEAN_PROOFS}; use 0 for fixtures without proofs)"
        ),
    )
    return parser


def _audit_summary(audit_path: Path) -> str:
    """Return a one-line summary of a (already validated) lean_audit.json."""
    try:
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
        summary = audit.get("summary", {}) if isinstance(audit, dict) else {}
        axioms = ", ".join(summary.get("axioms_used", [])) or "(none)"
        return (
            f"OK ({summary.get('files')} files, {summary.get('theorems')} theorems audited; "
            f"axioms: {axioms}) — {_display(audit_path)}"
        )
    except Exception:
        return f"OK — {_display(audit_path)}"


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(argv)
    if args.expected_lean_proofs < 0:
        _fail("--expected-lean-proofs must be >= 0")

    try:
        if args.check:
            metadata_for_check = args.metadata if args.metadata.is_file() else None
            table = verify_parquet(
                args.output,
                args.expected_lean_proofs,
                metadata_path=metadata_for_check,
                index_path=args.index,
                audit_path=args.audit,
            )
            stats = compute_stats(table)
            size = args.output.stat().st_size
            print(f"[check] OK: {_display(args.output)} is a valid release artifact")
            print(f"  rows:              {stats['rows']} (expected {EXPECTED_ROWS})")
            print(f"  columns:           {stats['columns']} (all match the explicit schema)")
            _print_stats(stats)
            print(f"  size:              {_format_size(size)}")
            print(f"  sha256:            {_sha256(args.output)}")
            if metadata_for_check is None:
                print(
                    f"  note:              {_display(args.metadata)} not found; "
                    "source comparison skipped"
                )
            else:
                print(f"  source match:      OK (equals a fresh build of {_display(args.metadata)})")
            if args.index.is_file():
                print(f"  index counts:      OK (consistent with {_display(args.index)})")
            else:
                print(f"  note:              {_display(args.index)} not found; index cross-check skipped")
            if args.audit.is_file():
                print(f"  lean audit:        {_audit_summary(args.audit)}")
            else:
                print(
                    f"  note:              {_display(args.audit)} not found; "
                    "Lean audit cross-check skipped"
                )
            return 0

        # --- export mode ----------------------------------------------------
        rows = load_and_validate(args.metadata)
        proofs = sum(1 for row in rows if row["lean_has_proof"])
        if proofs != args.expected_lean_proofs:
            _fail(
                f"metadata has {proofs} Lean proof(s), expected {args.expected_lean_proofs} "
                "(the 404-problem release ships 404; override with --expected-lean-proofs "
                "only for fixtures)"
            )
        table = build_table(rows)
        write_parquet(table, args.output)

        # Read the artifact back and verify it (including against its sources).
        verified = verify_parquet(
            args.output,
            args.expected_lean_proofs,
            metadata_path=args.metadata,
            index_path=args.index,
            audit_path=args.audit,
        )
        stats = compute_stats(verified)
        print(f"Exported {_display(args.output)}")
        print(f"  rows:              {stats['rows']} + {stats['columns']} columns")
        _print_stats(stats)
        print(f"  size:              {_format_size(args.output.stat().st_size)}")
        print(f"  sha256:            {_sha256(args.output)}")
        print("  read-back check:   OK (schema, row count, contents and source match verified)")
        if args.audit.is_file():
            print(f"  lean audit:        {_audit_summary(args.audit)}")
        return 0
    except DatasetError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
