"""Validate IMO dataset files (problems, solutions, Lean 4 proofs, manifest).

Stages (``--stage``):

- ``problems``  -- statement files (original checks, unchanged).
- ``solutions`` -- solution files (original checks, unchanged).
- ``lean``      -- static Lean 4 proof checks: proof file existence vs
  ``data/metadata.jsonl`` and ``data/lean_sources.json``, plus a comment-aware
  scan for ``sorry``/``admit`` tokens, plus consistency of
  ``data/lean_audit.json`` (build + axiom audit evidence) with the proof
  inventory and the standard-axiom policy.  Does NOT run ``lake build`` or the
  axiom audit (``scripts/verify_lean.py`` owns those).
- ``manifest``  -- ``data/metadata.jsonl`` schema/paths/statuses and
  ``data/index.json`` agreement with metadata.
- ``coverage``  -- ``coverage.json`` and ``coverage.md`` agreement with metadata.
- ``all``       -- all of the above (the default).
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import IMO_YEARS, PROBLEMS_DIR, all_problem_ids, problem_count
from scripts.build_manifest import (
    DATASET_NAME,
    LEAN_TOOLCHAIN,
    LICENSE,
    METADATA_FIELDS,
    SCHEMA_VERSION,
    STATUS_VALUES,
    VALID_TOPICS,
    ManifestError,
    compute_coverage,
    compute_index,
    count_solution_headings,
    discover_assets,
    load_lean_doc,
    load_provenance,
    solution_urls,
    topic_for_entry,
)

HTML_TAG_RE = re.compile(r"<(img|svg|figure|table|br|p|div)\b", re.IGNORECASE)
ENV_TOKEN_RE = re.compile(r"\\(begin|end)\{([^{}]+)\}")
URL_RE = re.compile(r"https?://", re.IGNORECASE)
INCLUDEGRAPHICS_RE = re.compile(r"\\includegraphics(?:\[[^\]]*\])?\{([^{}]+)\}")
EVAN_MACRO_RE = re.compile(
    r"\\(vocab|ol|ul|wt|wh|dg|dang|cycsum|symsum|cycprod|symprod|cbrt|floor|ceiling|ray|seg|opname|half|inv|CC|RR|ZZ|NN|QQ|eps|ii)\b"
)
SOLUTION_HEADING_RE = re.compile(r"\\subsection\*\{Solution\s+1\}")

# Lean tokens forbidden by the zero-sorry policy.  Checked after stripping
# comments and string/char literals so prose can still mention "sorry".
LEAN_FORBIDDEN_TOKEN_RE = re.compile(
    r"(?<![A-Za-z0-9_'])(sorry|admit|sorryAx)(?![A-Za-z0-9_'])"
)

# coverage.md parsers (kept in lock-step with build_manifest.render_coverage_md).
SUMMARY_ROW_RE = re.compile(
    r"^\|\s*(Problem statements|Solutions|Lean 4 proofs)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([0-9.]+)%\s*\|$"
)
YEAR_ROW_RE = re.compile(
    r"^\|\s*(\d{4})\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([0-9.]+)%\s*\|$"
)
TOTAL_ROW_RE = re.compile(
    r"^\|\s*\*\*Total\*\*\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*(\d+)\*\*\s*\|\s*\*\*([0-9.]+)%\*\*\s*\|$"
)
STATUS_LINE_RE = re.compile(
    r"^- \*\*Status\*\*: (\d+) complete, (\d+) partial, (\d+) missing$"
)
SOLUTION_COUNT_LINE_RE = re.compile(
    r"^- \*\*Solution count\*\*: (\d+) distinct solutions across (\d+) solution files$"
)
ASSETS_LINE_RE = re.compile(
    r"^- \*\*Assets\*\*: (\d+) asset files across (\d+) problems$"
)
MISSING_HEADING_RE = re.compile(r"^## Missing Lean proofs \((\d+)\)$")
MISSING_YEAR_HEADING_RE = re.compile(r"^### (\d{4}) \((\d+) missing\)$")
MISSING_ITEM_RE = re.compile(
    r"^- `(imo_\d{4}_p\d+)` - statement `([^`]+)`, solution `([^`]+)`$"
)


# ---------------------------------------------------------------------------
# Original LaTeX fragment checks (unchanged behaviour)
# ---------------------------------------------------------------------------


def _check_balanced_environments(text: str) -> List[str]:
    errors: List[str] = []
    stack: List[str] = []
    for match in ENV_TOKEN_RE.finditer(text):
        kind, name = match.group(1), match.group(2).strip()
        if kind == "begin":
            stack.append(name)
        else:
            if not stack:
                errors.append(f"unmatched \\end{{{name}}}")
            elif stack[-1] != name:
                errors.append(
                    f"mismatched environment: expected \\end{{{stack[-1]}}}, got \\end{{{name}}}"
                )
            else:
                stack.pop()
    if stack:
        errors.append(f"unclosed environment(s): {', '.join(stack)}")
    return errors


def _check_math_delimiters(text: str) -> List[str]:
    """Check unescaped $$ and $ parity, ignoring \\$."""
    errors: List[str] = []
    # Strip escaped dollar signs first.
    cleaned = re.sub(r"\\\$", "", text)
    # Count and remove display math $$ tokens before checking single $.
    display_count = cleaned.count("$$")
    if display_count % 2 != 0:
        errors.append(f"unbalanced $$ delimiters (count={display_count})")
    cleaned_no_display = cleaned.replace("$$", "")
    inline_count = cleaned_no_display.count("$")
    if inline_count % 2 != 0:
        errors.append(f"unbalanced $ delimiters (count={inline_count})")
    return errors


def validate_tex_fragment(path: Path) -> List[str]:
    errors: List[str] = []
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        return [f"invalid UTF-8: {exc}"]

    if not text.strip():
        errors.append("file is empty")
        return errors

    if "\\documentclass" in text or "\\begin{document}" in text:
        errors.append("contains standalone LaTeX preamble (must be bare fragment)")

    if HTML_TAG_RE.search(text):
        errors.append("contains raw HTML tag")

    if URL_RE.search(text):
        errors.append("contains raw external URL")

    for match in INCLUDEGRAPHICS_RE.finditer(text):
        asset_rel = match.group(1).strip()
        if not (path.parent / asset_rel).exists():
            errors.append(f"missing referenced asset: {asset_rel}")

    errors.extend(_check_balanced_environments(text))
    errors.extend(_check_math_delimiters(text))
    return errors


def validate_problems(root: Path = REPO_ROOT) -> Tuple[int, List[str]]:
    root = Path(root).resolve()
    problems_dir = root / "problems"
    checked = 0
    failures: List[str] = []

    for year in IMO_YEARS:
        year_dir = problems_dir / str(year)
        if not year_dir.is_dir():
            failures.append(f"problems/{year}: missing directory")
            continue

        expected_nums = set(range(1, problem_count(year) + 1))
        for pfile in sorted(year_dir.glob("p*.tex")):
            m = re.fullmatch(r"p(\d+)\.tex", pfile.name)
            if not m or int(m.group(1)) not in expected_nums:
                failures.append(
                    f"{pfile.relative_to(root).as_posix()}: unexpected problem file"
                )

        for num in sorted(expected_nums):
            pfile = year_dir / f"p{num}.tex"
            if not pfile.exists():
                failures.append(f"problems/{year}/p{num}.tex: missing file")
                continue
            checked += 1
            for err in validate_tex_fragment(pfile):
                failures.append(f"problems/{year}/p{num}.tex: {err}")

    return checked, failures


def validate_solutions(
    require_complete: bool = False, root: Path = REPO_ROOT
) -> Tuple[int, int, List[str]]:
    root = Path(root).resolve()
    problems_dir = root / "problems"
    present = 0
    total_expected = sum(problem_count(y) for y in IMO_YEARS)
    failures: List[str] = []

    for year in IMO_YEARS:
        year_dir = problems_dir / str(year)
        expected_nums = set(range(1, problem_count(year) + 1))

        if year_dir.is_dir():
            for sfile in sorted(year_dir.glob("s*.tex")):
                m = re.fullmatch(r"s(\d+)\.tex", sfile.name)
                if not m or int(m.group(1)) not in expected_nums:
                    failures.append(
                        f"{sfile.relative_to(root).as_posix()}: unexpected solution file"
                    )

        for num in sorted(expected_nums):
            sfile = year_dir / f"s{num}.tex"
            if not sfile.exists():
                if require_complete:
                    failures.append(f"problems/{year}/s{num}.tex: missing file")
                continue
            present += 1
            errs = validate_tex_fragment(sfile)
            text = sfile.read_text(encoding="utf-8", errors="replace")
            macro_hits = sorted(set(EVAN_MACRO_RE.findall(text)))
            if macro_hits:
                errs.append(
                    f"contains unexpanded custom macro(s): {', '.join(macro_hits)}"
                )
            if not SOLUTION_HEADING_RE.search(text):
                errs.append("missing '\\subsection*{Solution 1}' heading")
            for err in errs:
                failures.append(f"problems/{year}/s{num}.tex: {err}")

    return present, total_expected, failures


# ---------------------------------------------------------------------------
# Small helpers shared by the newer validation stages
# ---------------------------------------------------------------------------


def _print_failures(failures: List[str], limit: int = 60) -> None:
    for item in failures[:limit]:
        print(f"  - {item}")
    if len(failures) > limit:
        print(f"  ... and {len(failures) - limit} more issue(s)")


def _is_int(value: Any) -> bool:
    return type(value) is int


def _is_optional_str(value: Any) -> bool:
    return value is None or isinstance(value, str)


def _is_repo_relative(value: str) -> bool:
    if not value or value.startswith("/") or "\\" in value:
        return False
    parts = Path(value).parts
    return ".." not in parts and "." not in parts


def _pct_num(numerator: int, denominator: int) -> str:
    return f"{(100.0 * numerator / denominator) if denominator else 0.0:.1f}"


def _short_repr(value: Any) -> str:
    if isinstance(value, dict):
        return f"<object with {len(value)} keys>"
    if isinstance(value, list):
        return f"<list of {len(value)} items>"
    return repr(value)


def _diff_json(expected: Any, actual: Any, path: str = "") -> List[str]:
    """Recursively diff expected vs actual JSON values for clear messages."""
    diffs: List[str] = []
    if isinstance(expected, dict) and isinstance(actual, dict):
        for key in sorted(set(expected) | set(actual), key=str):
            child = f"{path}.{key}" if path else str(key)
            if key not in actual:
                diffs.append(f"{child}: missing (expected {_short_repr(expected[key])})")
            elif key not in expected:
                diffs.append(
                    f"{child}: unexpected key (value {_short_repr(actual[key])})"
                )
            else:
                diffs.extend(_diff_json(expected[key], actual[key], child))
    elif isinstance(expected, list) and isinstance(actual, list):
        if expected != actual:
            if len(expected) != len(actual):
                diffs.append(
                    f"{path}: list length {len(actual)} != expected {len(expected)}"
                )
            missing = [x for x in expected if x not in actual]
            extra = [x for x in actual if x not in expected]
            if missing:
                diffs.append(
                    f"{path}: missing item(s) {missing[:5]!r}"
                    + (" ..." if len(missing) > 5 else "")
                )
            if extra:
                diffs.append(
                    f"{path}: unexpected item(s) {extra[:5]!r}"
                    + (" ..." if len(extra) > 5 else "")
                )
    elif expected != actual or type(expected) is not type(actual):
        diffs.append(f"{path}: {actual!r} != expected {expected!r}")
    return diffs


def _load_metadata_records(
    root: Path,
) -> Tuple[List[Dict[str, Any]], List[str]]:
    """Leniently read metadata.jsonl for aggregate checks (schema is validated elsewhere)."""
    failures: List[str] = []
    path = root / "data" / "metadata.jsonl"
    if not path.is_file():
        return [], ["data/metadata.jsonl: missing file"]
    try:
        raw = path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        return [], [f"data/metadata.jsonl: invalid UTF-8: {exc}"]
    records: List[Dict[str, Any]] = []
    for lineno, line in enumerate(raw.splitlines(), start=1):
        if not line.strip():
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            failures.append(f"data/metadata.jsonl:{lineno}: invalid JSON: {exc}")
            continue
        if isinstance(obj, dict):
            records.append(obj)
        else:
            failures.append(
                f"data/metadata.jsonl:{lineno}: record must be a JSON object"
            )
    return records, failures


# ---------------------------------------------------------------------------
# Manifest: data/metadata.jsonl
# ---------------------------------------------------------------------------


def validate_metadata(root: Path = REPO_ROOT) -> Tuple[int, List[str]]:
    root = Path(root).resolve()
    failures: List[str] = []
    path = root / "data" / "metadata.jsonl"
    expected_ids = all_problem_ids()
    expected_total = len(expected_ids)

    if not path.is_file():
        return 0, ["data/metadata.jsonl: missing file"]
    try:
        raw = path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        return 0, [f"data/metadata.jsonl: invalid UTF-8: {exc}"]

    lines = raw.splitlines()
    if len(lines) != expected_total:
        failures.append(
            f"data/metadata.jsonl: expected {expected_total} records, found {len(lines)} lines"
        )

    parsed: List[Tuple[int, Dict[str, Any]]] = []
    for lineno, line in enumerate(lines, start=1):
        if not line.strip():
            failures.append(f"data/metadata.jsonl:{lineno}: blank line is not allowed")
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError as exc:
            failures.append(f"data/metadata.jsonl:{lineno}: invalid JSON: {exc}")
            continue
        if not isinstance(obj, dict):
            failures.append(f"data/metadata.jsonl:{lineno}: record must be a JSON object")
            continue
        parsed.append((lineno, obj))

    parsed_ids = [obj.get("id") for _, obj in parsed]
    id_counts = Counter(pid for pid in parsed_ids if isinstance(pid, str))
    duplicates = sorted(pid for pid, count in id_counts.items() if count > 1)
    if duplicates:
        failures.append(
            f"data/metadata.jsonl: duplicate id(s): {', '.join(duplicates[:10])}"
        )
    missing_ids = [pid for pid in expected_ids if pid not in id_counts]
    if missing_ids:
        failures.append(
            f"data/metadata.jsonl: missing {len(missing_ids)} expected id(s): "
            + ", ".join(missing_ids[:10])
            + (" ..." if len(missing_ids) > 10 else "")
        )
    extra_ids = sorted(pid for pid in id_counts if pid not in set(expected_ids))
    if extra_ids:
        failures.append(
            f"data/metadata.jsonl: unexpected id(s): {', '.join(extra_ids[:10])}"
        )
    if (
        len(parsed) == expected_total
        and parsed_ids != expected_ids
        and not (duplicates or missing_ids or extra_ids)
    ):
        failures.append("data/metadata.jsonl: records are not in chronological order")

    # Provenance caches give the expected sources; a missing cache is a failure.
    try:
        problems_prov, solutions_prov = load_provenance(root)
    except ManifestError as exc:
        failures.append(str(exc))
        problems_prov, solutions_prov = {}, {}

    entries: Optional[Dict[str, Any]] = None
    try:
        lean_doc = load_lean_doc(root)
        entries = lean_doc["entries"]
    except ManifestError as exc:
        failures.append(str(exc))

    key_set = set(METADATA_FIELDS)
    type_checks = (
        ("id", lambda v: isinstance(v, str), "a string"),
        ("year", _is_int, "an integer"),
        ("problem_number", _is_int, "an integer"),
        (
            "topic",
            lambda v: v is None or (isinstance(v, str) and v in VALID_TOPICS),
            "null or one of " + ", ".join(VALID_TOPICS),
        ),
        ("statement_path", _is_optional_str, "a string or null"),
        ("statement_source", _is_optional_str, "a string or null"),
        ("solution_path", _is_optional_str, "a string or null"),
        ("solution_source", _is_optional_str, "a string or null"),
        ("solution_count", _is_int, "an integer"),
        (
            "assets",
            lambda v: isinstance(v, list) and all(isinstance(x, str) for x in v),
            "a list of strings",
        ),
        ("lean_path", _is_optional_str, "a string or null"),
        ("lean_source", _is_optional_str, "a string or null"),
        ("lean_has_proof", lambda v: type(v) is bool, "a boolean"),
        ("lean_toolchain", lambda v: isinstance(v, str), "a string"),
        ("license", lambda v: isinstance(v, str), "a string"),
        (
            "status",
            lambda v: isinstance(v, str) and v in STATUS_VALUES,
            "one of " + ", ".join(STATUS_VALUES),
        ),
    )

    for lineno, obj in parsed:
        label = f"data/metadata.jsonl:{lineno}"
        pid = obj.get("id")
        if isinstance(pid, str):
            label = f"{label} ({pid})"

        missing_keys = [key for key in METADATA_FIELDS if key not in obj]
        extra_keys = sorted(set(obj) - key_set)
        if missing_keys:
            failures.append(f"{label}: missing key(s): {', '.join(missing_keys)}")
        if extra_keys:
            failures.append(f"{label}: unexpected key(s): {', '.join(extra_keys)}")

        for key, check, description in type_checks:
            if key in obj and not check(obj[key]):
                failures.append(
                    f"{label}: field {key!r} must be {description}, "
                    f"got {type(obj[key]).__name__} {obj[key]!r}"
                )

        if not isinstance(pid, str):
            continue
        match = re.fullmatch(r"imo_(\d{4})_p(\d+)", pid)
        if not match:
            failures.append(f"{label}: malformed id (expected imo_YYYY_pX)")
            continue
        year, number = int(match.group(1)), int(match.group(2))
        if year not in IMO_YEARS or not (1 <= number <= problem_count(year)):
            failures.append(f"{label}: id is not a canonical IMO problem id")
            continue

        year_dir = root / "problems" / str(year)
        statement_file = year_dir / f"p{number}.tex"
        solution_file = year_dir / f"s{number}.tex"
        lean_file = year_dir / f"p{number}.lean"
        statement_exists = statement_file.is_file()
        solution_exists = solution_file.is_file()
        lean_exists = lean_file.is_file()

        if obj.get("year") != year:
            failures.append(
                f"{label}: year {obj.get('year')!r} does not match id year {year}"
            )
        if obj.get("problem_number") != number:
            failures.append(
                f"{label}: problem_number {obj.get('problem_number')!r} "
                f"does not match id number {number}"
            )

        prov = problems_prov.get(pid)
        prov = prov if isinstance(prov, dict) else {}
        sol_prov = solutions_prov.get(pid)
        sol_prov = sol_prov if isinstance(sol_prov, dict) else {}

        expected_statement_path = (
            f"problems/{year}/p{number}.tex" if statement_exists else None
        )
        if obj.get("statement_path") != expected_statement_path:
            failures.append(
                f"{label}: statement_path {obj.get('statement_path')!r} "
                f"!= expected {expected_statement_path!r}"
            )
        expected_statement_source = prov.get("statement_url")
        if obj.get("statement_source") != expected_statement_source:
            failures.append(
                f"{label}: statement_source {obj.get('statement_source')!r} "
                f"!= provenance statement_url {expected_statement_source!r}"
            )

        expected_solution_path = (
            f"problems/{year}/s{number}.tex" if solution_exists else None
        )
        if obj.get("solution_path") != expected_solution_path:
            failures.append(
                f"{label}: solution_path {obj.get('solution_path')!r} "
                f"!= expected {expected_solution_path!r}"
            )
        expected_solution_source = "; ".join(
            solution_urls(year, number, sol_prov)
        ) or None
        if obj.get("solution_source") != expected_solution_source:
            failures.append(
                f"{label}: solution_source {obj.get('solution_source')!r} "
                f"!= expected {expected_solution_source!r}"
            )

        expected_solution_count = 0
        if solution_exists:
            expected_solution_count = count_solution_headings(
                solution_file.read_text(encoding="utf-8")
            )
        if obj.get("solution_count") != expected_solution_count:
            failures.append(
                f"{label}: solution_count {obj.get('solution_count')!r} "
                f"!= {expected_solution_count} \\subsection*{{Solution N}} headings"
            )

        expected_assets = discover_assets(root, year, number)
        if obj.get("assets") != expected_assets:
            failures.append(
                f"{label}: assets {obj.get('assets')!r} != expected {expected_assets!r}"
            )

        expected_status = (
            "missing"
            if not statement_exists
            else ("complete" if (solution_exists and lean_exists) else "partial")
        )
        if obj.get("status") != expected_status:
            failures.append(
                f"{label}: status {obj.get('status')!r} != expected {expected_status!r}"
            )

        if obj.get("lean_has_proof") is not lean_exists:
            failures.append(
                f"{label}: lean_has_proof={obj.get('lean_has_proof')!r} "
                f"but problems/{year}/p{number}.lean exists={lean_exists}"
            )
        expected_lean_path = (
            f"problems/{year}/p{number}.lean" if lean_exists else None
        )
        if obj.get("lean_path") != expected_lean_path:
            failures.append(
                f"{label}: lean_path {obj.get('lean_path')!r} "
                f"!= expected {expected_lean_path!r}"
            )
        if obj.get("lean_toolchain") != LEAN_TOOLCHAIN:
            failures.append(
                f"{label}: lean_toolchain {obj.get('lean_toolchain')!r} "
                f"!= {LEAN_TOOLCHAIN!r}"
            )
        if obj.get("license") != LICENSE:
            failures.append(
                f"{label}: license {obj.get('license')!r} != {LICENSE!r}"
            )

        if entries is not None:
            entry = entries.get(pid)
            has_entry = pid in entries
            if has_entry and not isinstance(entry, dict):
                failures.append(
                    f"data/lean_sources.json: {pid}: entry must be a JSON object"
                )
                entry = None
            if lean_exists != has_entry:
                failures.append(
                    f"{label}: lean consistency violated: pX.lean exists={lean_exists}, "
                    f"data/lean_sources.json entry exists={has_entry} (must be equivalent)"
                )
            expected_lean_source = (
                entry.get("source_url")
                if (lean_exists and isinstance(entry, dict))
                else None
            )
            if obj.get("lean_source") != expected_lean_source:
                failures.append(
                    f"{label}: lean_source {obj.get('lean_source')!r} "
                    f"!= lean_sources source_url {expected_lean_source!r}"
                )
            expected_topic = (
                topic_for_entry(entry)
                if (lean_exists and isinstance(entry, dict))
                else None
            )
            if obj.get("topic") != expected_topic:
                failures.append(
                    f"{label}: topic {obj.get('topic')!r} "
                    f"!= first compfiles tag mapped to {expected_topic!r}"
                )
            if (
                lean_exists
                and isinstance(entry, dict)
                and entry.get("lean_path") != expected_lean_path
            ):
                failures.append(
                    f"data/lean_sources.json: {pid}: lean_path "
                    f"{entry.get('lean_path')!r} != {expected_lean_path!r}"
                )
        else:
            if not lean_exists:
                if obj.get("lean_source") is not None:
                    failures.append(
                        f"{label}: lean_source must be null when pX.lean is absent"
                    )
                if obj.get("topic") is not None:
                    failures.append(
                        f"{label}: topic must be null when pX.lean is absent"
                    )

        # Every non-null path must be repo-relative and exist on disk.
        for field in ("statement_path", "solution_path", "lean_path"):
            value = obj.get(field)
            if isinstance(value, str):
                if not _is_repo_relative(value) or not value.startswith("problems/"):
                    failures.append(
                        f"{label}: {field} must be a repo-relative path under problems/: {value!r}"
                    )
                elif not (root / value).is_file():
                    failures.append(f"{label}: {field} does not exist: {value}")
        assets = obj.get("assets")
        if isinstance(assets, list):
            if assets != sorted(assets):
                failures.append(f"{label}: assets must be sorted")
            if len(set(assets)) != len(assets):
                failures.append(f"{label}: assets contains duplicate paths")
            for asset in assets:
                if not isinstance(asset, str):
                    continue
                if not _is_repo_relative(asset) or not asset.startswith("problems/"):
                    failures.append(
                        f"{label}: asset must be a repo-relative path under problems/: {asset!r}"
                    )
                elif not (root / asset).is_file():
                    failures.append(f"{label}: asset does not exist: {asset}")

    return len(parsed), failures


# ---------------------------------------------------------------------------
# Manifest: data/index.json
# ---------------------------------------------------------------------------


def validate_index(root: Path = REPO_ROOT) -> List[str]:
    root = Path(root).resolve()
    failures: List[str] = []
    path = root / "data" / "index.json"
    if not path.is_file():
        return ["data/index.json: missing file"]
    try:
        actual = json.loads(path.read_text(encoding="utf-8"))
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        return [f"data/index.json: invalid JSON: {exc}"]
    if not isinstance(actual, dict):
        return ["data/index.json: top-level value must be an object"]

    for key in (
        "schema_version",
        "dataset",
        "license",
        "toolchain",
        "counts",
        "by_year",
        "by_topic",
        "proof_sources",
    ):
        if key not in actual:
            failures.append(f"data/index.json: missing top-level key {key!r}")

    records, meta_failures = _load_metadata_records(root)
    failures.extend(meta_failures)
    try:
        lean_doc = load_lean_doc(root)
    except ManifestError as exc:
        failures.append(str(exc))
        return failures
    try:
        expected = compute_index(records, lean_doc)
    except Exception as exc:  # malformed metadata is reported by validate_metadata
        failures.append(
            f"data/index.json: cannot derive expected index from metadata: {exc!r}"
        )
        return failures

    failures.extend(
        f"data/index.json: {diff}" for diff in _diff_json(expected, actual)
    )

    # Independent cross-checks: counts must agree with metadata and with by_year.
    counts = actual.get("counts")
    if isinstance(counts, dict):
        independent = {
            "problems": len(records),
            "statements": sum(1 for r in records if r.get("statement_path")),
            "solutions": sum(1 for r in records if r.get("solution_path")),
            "lean_proofs": sum(1 for r in records if r.get("lean_has_proof") is True),
            "assets": sum(
                len(r.get("assets") or [])
                for r in records
                if isinstance(r.get("assets"), list)
            ),
            "total_solution_count": sum(
                r.get("solution_count", 0)
                for r in records
                if _is_int(r.get("solution_count"))
            ),
        }
        for key, value in independent.items():
            if counts.get(key) != value:
                failures.append(
                    f"data/index.json: counts.{key}={counts.get(key)!r} "
                    f"!= metadata-derived {value}"
                )
        status = counts.get("status")
        if isinstance(status, dict):
            for key in STATUS_VALUES:
                expected_status = sum(1 for r in records if r.get("status") == key)
                if status.get(key) != expected_status:
                    failures.append(
                        f"data/index.json: counts.status.{key}={status.get(key)!r} "
                        f"!= metadata-derived {expected_status}"
                    )

    by_year = actual.get("by_year")
    if isinstance(by_year, dict) and isinstance(counts, dict):
        expected_years = {str(y) for y in IMO_YEARS}
        if set(by_year) != expected_years:
            failures.append(
                "data/index.json: by_year must have exactly the 67 IMO year keys"
            )
        else:
            row_keys = (
                "problems",
                "statements",
                "solutions",
                "lean_proofs",
                "complete",
                "partial",
                "missing",
            )
            for key in row_keys:
                total = sum(
                    row.get(key, 0) for row in by_year.values() if isinstance(row, dict)
                )
                target = (
                    counts.get("status", {}).get(key)
                    if key in STATUS_VALUES
                    else counts.get(key)
                )
                if target != total:
                    failures.append(
                        f"data/index.json: sum of by_year.{key}={total} "
                        f"!= counts target {target!r}"
                    )

    return failures


# ---------------------------------------------------------------------------
# Manifest: coverage.json + coverage.md
# ---------------------------------------------------------------------------


def _parse_coverage_md(text: str) -> Dict[str, Any]:
    data: Dict[str, Any] = {
        "summary": {},
        "years": {},
        "total": None,
        "status": None,
        "solution_count": None,
        "assets": None,
        "missing_heading": None,
        "missing_by_year": {},
        "missing_items": {},
        "missing_items_without_year": [],
        "has_sources": False,
    }
    current_missing_year: Optional[str] = None
    for raw_line in text.splitlines():
        line = raw_line.rstrip()
        match = SUMMARY_ROW_RE.match(line)
        if match:
            data["summary"][match.group(1)] = (
                int(match.group(2)),
                int(match.group(3)),
                match.group(4),
            )
            continue
        match = YEAR_ROW_RE.match(line)
        if match:
            data["years"][match.group(1)] = tuple(
                int(match.group(i)) for i in range(2, 7)
            ) + (match.group(7),)
            continue
        match = TOTAL_ROW_RE.match(line)
        if match:
            data["total"] = tuple(int(match.group(i)) for i in range(1, 6)) + (
                match.group(6),
            )
            continue
        match = STATUS_LINE_RE.match(line)
        if match:
            data["status"] = tuple(int(match.group(i)) for i in range(1, 4))
            continue
        match = SOLUTION_COUNT_LINE_RE.match(line)
        if match:
            data["solution_count"] = (int(match.group(1)), int(match.group(2)))
            continue
        match = ASSETS_LINE_RE.match(line)
        if match:
            data["assets"] = (int(match.group(1)), int(match.group(2)))
            continue
        match = MISSING_HEADING_RE.match(line)
        if match:
            data["missing_heading"] = int(match.group(1))
            current_missing_year = None
            continue
        match = MISSING_YEAR_HEADING_RE.match(line)
        if match:
            current_missing_year = match.group(1)
            data["missing_by_year"][current_missing_year] = {
                "declared": int(match.group(2)),
                "ids": [],
            }
            continue
        match = MISSING_ITEM_RE.match(line)
        if match:
            pid, statement, solution = (
                match.group(1),
                match.group(2),
                match.group(3),
            )
            data["missing_items"][pid] = (statement, solution)
            if current_missing_year is None:
                data["missing_items_without_year"].append(pid)
            else:
                data["missing_by_year"][current_missing_year]["ids"].append(pid)
            continue
        if line == "## Sources & attribution":
            data["has_sources"] = True
    return data


def _validate_coverage_md(
    text: str,
    records: List[Dict[str, Any]],
    coverage: Dict[str, Any],
    proof_sources: Dict[str, Any],
) -> List[str]:
    failures: List[str] = []
    parsed = _parse_coverage_md(text)
    counts = coverage["counts"]
    problems = counts["problems"]

    expected_summary = {
        "Problem statements": (
            counts["statements"],
            problems,
            _pct_num(counts["statements"], problems),
        ),
        "Solutions": (
            counts["solutions"],
            problems,
            _pct_num(counts["solutions"], problems),
        ),
        "Lean 4 proofs": (
            counts["lean_proofs"],
            problems,
            _pct_num(counts["lean_proofs"], problems),
        ),
    }
    if parsed["summary"] != expected_summary:
        failures.append(
            "coverage.md: summary table does not agree with metadata: "
            f"found {parsed['summary']!r}, expected {expected_summary!r}"
        )

    expected_status = tuple(counts["status"][key] for key in STATUS_VALUES)
    if parsed["status"] is None:
        failures.append("coverage.md: missing '**Status**' summary line")
    elif parsed["status"] != expected_status:
        failures.append(
            f"coverage.md: status line {parsed['status']!r} != expected {expected_status!r}"
        )

    problems_with_assets = sum(1 for r in records if r.get("assets"))
    expected_solution_count = (counts["total_solution_count"], counts["solutions"])
    if parsed["solution_count"] != expected_solution_count:
        failures.append(
            f"coverage.md: solution-count line {parsed['solution_count']!r} "
            f"!= expected {expected_solution_count!r}"
        )
    expected_assets = (counts["assets"], problems_with_assets)
    if parsed["assets"] != expected_assets:
        failures.append(
            f"coverage.md: assets line {parsed['assets']!r} != expected {expected_assets!r}"
        )

    expected_years: Dict[str, Tuple[int, int, int, int, int, str]] = {}
    for year in IMO_YEARS:
        row = coverage["by_year"][str(year)]
        expected_years[str(year)] = (
            row["problems"],
            row["statements"],
            row["solutions"],
            row["lean_proofs"],
            len(row["missing_lean"]),
            _pct_num(row["lean_proofs"], row["problems"]),
        )
    found_years = parsed["years"]
    if set(found_years) != set(expected_years):
        missing_years = sorted(set(expected_years) - set(found_years))
        extra_years = sorted(set(found_years) - set(expected_years))
        if missing_years:
            failures.append(
                "coverage.md: year table is missing year(s): " + ", ".join(missing_years)
            )
        if extra_years:
            failures.append(
                "coverage.md: year table has unexpected year(s): "
                + ", ".join(extra_years)
            )
    for year in sorted(set(found_years) & set(expected_years)):
        if found_years[year] != expected_years[year]:
            failures.append(
                f"coverage.md: year {year} row {found_years[year]!r} "
                f"!= expected {expected_years[year]!r}"
            )

    expected_total = (
        sum(row[0] for row in expected_years.values()),
        sum(row[1] for row in expected_years.values()),
        sum(row[2] for row in expected_years.values()),
        sum(row[3] for row in expected_years.values()),
        sum(row[4] for row in expected_years.values()),
        _pct_num(
            sum(row[3] for row in expected_years.values()),
            sum(row[0] for row in expected_years.values()),
        ),
    )
    if parsed["total"] is None:
        failures.append("coverage.md: missing '**Total**' row")
    elif parsed["total"] != expected_total:
        failures.append(
            f"coverage.md: total row {parsed['total']!r} != expected {expected_total!r}"
        )

    missing_lean = coverage["missing_lean"]
    if parsed["missing_heading"] != len(missing_lean):
        failures.append(
            f"coverage.md: missing-proof heading count {parsed['missing_heading']!r} "
            f"!= {len(missing_lean)}"
        )

    expected_missing_by_year = {
        year: list(ids)
        for year, ids in coverage["missing_lean_by_year"].items()
        if ids
    }
    for year, ids in expected_missing_by_year.items():
        section = parsed["missing_by_year"].get(year)
        if section is None:
            failures.append(
                f"coverage.md: missing section for year {year} ({len(ids)} missing)"
            )
            continue
        if section["declared"] != len(ids):
            failures.append(
                f"coverage.md: year {year} heading says {section['declared']} missing, "
                f"expected {len(ids)}"
            )
        if section["ids"] != ids:
            failures.append(
                f"coverage.md: year {year} missing id list {section['ids']!r} != {ids!r}"
            )
    for year in sorted(set(parsed["missing_by_year"]) - set(expected_missing_by_year)):
        failures.append(
            f"coverage.md: unexpected missing-proof section for year {year}"
        )
    if parsed["missing_items_without_year"]:
        failures.append(
            "coverage.md: missing-proof entry outside a year section: "
            + ", ".join(parsed["missing_items_without_year"][:5])
        )
    if set(parsed["missing_items"]) != set(missing_lean):
        failures.append(
            "coverage.md: missing-proof entries do not match metadata missing_lean list"
        )
    record_by_id = {r.get("id"): r for r in records if isinstance(r.get("id"), str)}
    for pid, (statement, solution) in parsed["missing_items"].items():
        record = record_by_id.get(pid)
        if record is None:
            failures.append(f"coverage.md: missing-proof id {pid!r} is not in metadata")
            continue
        if (
            statement != record.get("statement_path")
            or solution != record.get("solution_path")
        ):
            failures.append(
                f"coverage.md: {pid} paths ({statement!r}, {solution!r}) "
                "do not match metadata paths"
            )

    if not parsed["has_sources"]:
        failures.append("coverage.md: missing '## Sources & attribution' section")
    sources = coverage["sources"]
    needles = [
        sources["statements"]["provider"],
        sources["solutions"]["evanchen"]["provider"],
        sources["solutions"]["kalva"]["provider"],
        sources["lean"]["name"],
        sources["lean"]["commit"],
        LICENSE,
    ]
    for needle in needles:
        if needle and needle not in text:
            failures.append(
                f"coverage.md: sources/attribution section is missing {needle!r}"
            )
    return failures


def validate_coverage(
    root: Path = REPO_ROOT,
) -> Tuple[Optional[Dict[str, Any]], List[str]]:
    root = Path(root).resolve()
    failures: List[str] = []
    coverage_path = root / "coverage.json"
    actual: Optional[Dict[str, Any]] = None
    if not coverage_path.is_file():
        failures.append("coverage.json: missing file")
    else:
        try:
            loaded = json.loads(coverage_path.read_text(encoding="utf-8"))
        except (json.JSONDecodeError, UnicodeDecodeError) as exc:
            failures.append(f"coverage.json: invalid JSON: {exc}")
        else:
            if isinstance(loaded, dict):
                actual = loaded
            else:
                failures.append("coverage.json: top-level value must be an object")

    records, meta_failures = _load_metadata_records(root)
    failures.extend(meta_failures)
    try:
        lean_doc = load_lean_doc(root)
    except ManifestError as exc:
        failures.append(str(exc))
        return actual, failures

    try:
        expected = compute_coverage(records, lean_doc)
        expected_index = compute_index(records, lean_doc)
    except Exception as exc:  # malformed metadata is reported by validate_metadata
        failures.append(
            f"coverage.json: cannot derive expected coverage from metadata: {exc!r}"
        )
        return actual, failures

    if actual is not None:
        for key in (
            "schema_version",
            "counts",
            "by_year",
            "missing_lean",
            "missing_lean_by_year",
            "sources",
        ):
            if key not in actual:
                failures.append(f"coverage.json: missing top-level key {key!r}")
        failures.extend(
            f"coverage.json: {diff}" for diff in _diff_json(expected, actual)
        )

        # Independent count checks against metadata records.
        counts = actual.get("counts")
        if isinstance(counts, dict):
            independent = {
                "problems": len(records),
                "statements": sum(1 for r in records if r.get("statement_path")),
                "solutions": sum(1 for r in records if r.get("solution_path")),
                "lean_proofs": sum(
                    1 for r in records if r.get("lean_has_proof") is True
                ),
                "missing_lean": sum(
                    1 for r in records if r.get("lean_has_proof") is not True
                ),
            }
            for key, value in independent.items():
                if counts.get(key) != value:
                    failures.append(
                        f"coverage.json: counts.{key}={counts.get(key)!r} "
                        f"!= metadata-derived {value}"
                    )
        missing = actual.get("missing_lean")
        if isinstance(missing, list):
            expected_missing = [
                r.get("id")
                for r in records
                if r.get("lean_has_proof") is not True
            ]
            if missing != expected_missing:
                failures.append(
                    "coverage.json: missing_lean list does not match metadata "
                    "(order/content)"
                )

    md_path = root / "coverage.md"
    if not md_path.is_file():
        failures.append("coverage.md: missing file")
    else:
        try:
            md_text = md_path.read_text(encoding="utf-8")
        except UnicodeDecodeError as exc:
            failures.append(f"coverage.md: invalid UTF-8: {exc}")
        else:
            failures.extend(
                _validate_coverage_md(
                    md_text, records, expected, expected_index["proof_sources"]
                )
            )

    return actual, failures


# ---------------------------------------------------------------------------
# Lean 4 static consistency checks (no lake build)
# ---------------------------------------------------------------------------


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean comments and string/char literals, preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        if text.startswith("/-", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    if text[i] == "\n":
                        out.append("\n")
                    i += 1
            continue
        if text.startswith("--", i):
            end = text.find("\n", i)
            if end == -1:
                break
            out.append("\n")
            i = end + 1
            continue
        if text[i] == '"':
            i += 1
            while i < n:
                char = text[i]
                if char == "\\":
                    i += 2
                    continue
                if char == '"':
                    i += 1
                    break
                if char == "\n":
                    out.append("\n")
                i += 1
            continue
        if text[i] == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'!?")
        ):
            # Lean char literal ('a', '\n', '\u1234', ...) vs. identifier prime.
            j = i + 1
            limit = min(n, i + 14)
            close = -1
            while j < limit:
                if text[j] == "\n":
                    break
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == "'":
                    close = j
                    break
                j += 1
            if close != -1:
                i = close + 1
                continue
        out.append(text[i])
        i += 1
    return "".join(out)


def scan_lean_for_forbidden_tokens(text: str) -> List[Tuple[int, str]]:
    """Return (line, token) hits for sorry/admit/sorryAx outside comments/strings."""
    code = strip_lean_comments_and_strings(text)
    hits: List[Tuple[int, str]] = []
    for match in LEAN_FORBIDDEN_TOKEN_RE.finditer(code):
        line = code.count("\n", 0, match.start()) + 1
        hits.append((line, match.group(1)))
    return hits


def validate_lean(root: Path = REPO_ROOT) -> Tuple[int, List[str]]:
    root = Path(root).resolve()
    failures: List[str] = []

    entries: Optional[Dict[str, Any]] = None
    try:
        lean_doc = load_lean_doc(root)
        entries = lean_doc["entries"]
    except ManifestError as exc:
        failures.append(str(exc))

    records, meta_failures = _load_metadata_records(root)
    failures.extend(meta_failures)
    record_by_id = {
        r.get("id"): r for r in records if isinstance(r.get("id"), str)
    }

    expected_ids = set(all_problem_ids())
    scanned = 0

    for year in IMO_YEARS:
        year_dir = root / "problems" / str(year)
        if not year_dir.is_dir():
            failures.append(f"problems/{year}: missing directory")
            continue
        allowed_names = {f"p{n}.lean" for n in range(1, problem_count(year) + 1)}
        for lean_file in sorted(year_dir.glob("*.lean")):
            if lean_file.name not in allowed_names:
                failures.append(
                    f"{lean_file.relative_to(root).as_posix()}: unexpected Lean file"
                )

        for number in range(1, problem_count(year) + 1):
            pid = f"imo_{year}_p{number}"
            rel = f"problems/{year}/p{number}.lean"
            lean_file = year_dir / f"p{number}.lean"
            exists = lean_file.is_file()
            record = record_by_id.get(pid)

            if record is not None:
                if record.get("lean_has_proof") is not exists:
                    failures.append(
                        f"{rel}: metadata lean_has_proof="
                        f"{record.get('lean_has_proof')!r} but file exists={exists}"
                    )
                if record.get("lean_path") != (rel if exists else None):
                    failures.append(
                        f"{rel}: metadata lean_path="
                        f"{record.get('lean_path')!r} inconsistent with file exists={exists}"
                    )

            if entries is not None:
                has_entry = pid in entries
                if exists != has_entry:
                    failures.append(
                        f"{rel}: existence mismatch: file exists={exists}, "
                        f"data/lean_sources.json entry exists={has_entry}"
                    )
                if exists:
                    entry = entries.get(pid)
                    if not isinstance(entry, dict):
                        failures.append(
                            f"data/lean_sources.json: {pid}: entry must be a JSON object"
                        )
                    else:
                        if entry.get("lean_path") != rel:
                            failures.append(
                                f"data/lean_sources.json: {pid}: lean_path "
                                f"{entry.get('lean_path')!r} != {rel!r}"
                            )
                        for required in (
                            "lean_path",
                            "source_url",
                            "tags",
                            "theorem_names",
                        ):
                            if required not in entry:
                                failures.append(
                                    f"data/lean_sources.json: {pid}: "
                                    f"missing required key {required!r}"
                                )
                        source_url = entry.get("source_url")
                        if not (isinstance(source_url, str) and source_url):
                            failures.append(
                                f"data/lean_sources.json: {pid}: "
                                "source_url must be a non-empty string"
                            )
                        tags = entry.get("tags")
                        if not isinstance(tags, list) or not all(
                            isinstance(tag, str) for tag in tags
                        ):
                            failures.append(
                                f"data/lean_sources.json: {pid}: tags must be a list of strings"
                            )
                        theorem_names = entry.get("theorem_names")
                        if (
                            not isinstance(theorem_names, list)
                            or not theorem_names
                            or not all(isinstance(n, str) for n in theorem_names)
                        ):
                            failures.append(
                                f"data/lean_sources.json: {pid}: theorem_names must be "
                                "a non-empty list of strings"
                            )
                        for list_key in ("upstream_origins", "upstream_theorem_names"):
                            if list_key in entry and not isinstance(
                                entry[list_key], list
                            ):
                                failures.append(
                                    f"data/lean_sources.json: {pid}: "
                                    f"{list_key} must be a list"
                                )
                        if "source_path" in entry and not isinstance(
                            entry["source_path"], str
                        ):
                            failures.append(
                                f"data/lean_sources.json: {pid}: source_path must be a string"
                            )

            if not exists:
                continue

            scanned += 1
            try:
                text = lean_file.read_text(encoding="utf-8")
            except UnicodeDecodeError as exc:
                failures.append(f"{rel}: invalid UTF-8: {exc}")
                continue
            if not text.strip():
                failures.append(f"{rel}: file is empty")
                continue
            for line_no, token in scan_lean_for_forbidden_tokens(text):
                failures.append(
                    f"{rel}:{line_no}: forbidden token {token!r} "
                    "(zero-sorry policy; comments/strings are ignored)"
                )

    if entries is not None:
        for pid in sorted(set(entries) - expected_ids):
            failures.append(
                f"data/lean_sources.json: entry for unknown problem id {pid!r}"
            )

    failures.extend(validate_lean_audit(root, entries))
    return scanned, failures


LEAN_AXIOM_POLICY = frozenset({"propext", "Classical.choice", "Quot.sound"})


def validate_lean_audit(
    root: Path = REPO_ROOT, entries: Optional[Dict[str, Any]] = None
) -> List[str]:
    """Check ``data/lean_audit.json`` (build + axiom audit) against the proof inventory.

    ``scripts/verify_lean.py`` produces this evidence; the validator only
    checks its internal consistency and that every theorem in
    ``data/lean_sources.json`` was audited with only standard axioms.
    """

    root = Path(root).resolve()
    failures: List[str] = []
    path = root / "data" / "lean_audit.json"
    if not path.is_file():
        return [
            "data/lean_audit.json: missing (run `python3 scripts/verify_lean.py`)"
        ]
    try:
        audit = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return [f"data/lean_audit.json: cannot read/parse: {exc}"]
    if not isinstance(audit, dict):
        return ["data/lean_audit.json: top level must be a JSON object"]

    if audit.get("lean_toolchain") != LEAN_TOOLCHAIN:
        failures.append(
            f"data/lean_audit.json: lean_toolchain must be {LEAN_TOOLCHAIN!r}"
        )
    allowed = audit.get("allowed_axioms")
    if not isinstance(allowed, list) or not set(allowed) <= LEAN_AXIOM_POLICY:
        failures.append(
            "data/lean_audit.json: allowed_axioms must be a subset of "
            f"{sorted(LEAN_AXIOM_POLICY)}"
        )

    build = audit.get("build")
    if not isinstance(build, dict):
        failures.append("data/lean_audit.json: missing 'build' object")
    else:
        if build.get("ok") is not True or build.get("exit_code") != 0:
            failures.append(
                "data/lean_audit.json: build.ok must be true with exit_code 0"
            )
        if build.get("target") not in (None, "Problems"):
            failures.append("data/lean_audit.json: build.target must be 'Problems'")

    expected_theorems: Dict[str, str] = {}
    if entries is not None:
        for pid, entry in entries.items():
            if not isinstance(entry, dict):
                continue
            names = entry.get("theorem_names")
            if not isinstance(names, list):
                continue
            for name in names:
                if isinstance(name, str):
                    expected_theorems[name] = str(entry.get("lean_path", ""))

    axiom_report = audit.get("axiom_audit")
    if not isinstance(axiom_report, dict):
        failures.append("data/lean_audit.json: missing 'axiom_audit' object")
    else:
        if axiom_report.get("ok") is not True or axiom_report.get("exit_code") != 0:
            failures.append(
                "data/lean_audit.json: axiom_audit.ok must be true with exit_code 0"
            )
        if axiom_report.get("missing") not in ([], None):
            failures.append("data/lean_audit.json: axiom_audit.missing must be empty")
        if axiom_report.get("parse_errors") not in ([], None):
            failures.append(
                "data/lean_audit.json: axiom_audit.parse_errors must be empty"
            )
        if expected_theorems and axiom_report.get("expected") != len(expected_theorems):
            failures.append(
                "data/lean_audit.json: axiom_audit.expected does not match the "
                f"{len(expected_theorems)} theorem names in data/lean_sources.json"
            )
        if expected_theorems and axiom_report.get("parsed") != len(expected_theorems):
            failures.append(
                "data/lean_audit.json: axiom_audit.parsed does not match the "
                f"{len(expected_theorems)} theorem names in data/lean_sources.json"
            )

    summary = audit.get("summary")
    if not isinstance(summary, dict):
        failures.append("data/lean_audit.json: missing 'summary' object")
    else:
        if summary.get("all_ok") is not True:
            failures.append("data/lean_audit.json: summary.all_ok must be true")
        if summary.get("violations") != []:
            failures.append("data/lean_audit.json: summary.violations must be empty")
        used = summary.get("axioms_used")
        if not isinstance(used, list) or not set(used) <= LEAN_AXIOM_POLICY:
            failures.append(
                "data/lean_audit.json: summary.axioms_used contains a non-standard axiom"
            )
        if expected_theorems:
            if summary.get("theorems") != len(expected_theorems):
                failures.append(
                    "data/lean_audit.json: summary.theorems does not match "
                    "data/lean_sources.json"
                )
            if summary.get("theorems_audited") != len(expected_theorems):
                failures.append(
                    "data/lean_audit.json: summary.theorems_audited does not match "
                    "data/lean_sources.json"
                )
            if build is not None and build.get("file_count") is not None:
                expected_files = len(
                    {
                        str(entry.get("lean_path", ""))
                        for entry in (entries or {}).values()
                        if isinstance(entry, dict)
                    }
                )
                if build.get("file_count") != expected_files:
                    failures.append(
                        "data/lean_audit.json: build.file_count does not match "
                        "the proof file count in data/lean_sources.json"
                    )
                if summary.get("files") != expected_files:
                    failures.append(
                        "data/lean_audit.json: summary.files does not match "
                        "the proof file count in data/lean_sources.json"
                    )

    theorems = audit.get("theorems")
    if not isinstance(theorems, dict):
        failures.append("data/lean_audit.json: missing 'theorems' object")
    else:
        if expected_theorems:
            missing = sorted(set(expected_theorems) - set(theorems))
            extra = sorted(set(theorems) - set(expected_theorems))
            if missing:
                failures.append(
                    "data/lean_audit.json: theorems missing from audit: "
                    + ", ".join(missing[:10])
                )
            if extra:
                failures.append(
                    "data/lean_audit.json: audited theorems not in lean_sources.json: "
                    + ", ".join(extra[:10])
                )
        for name, info in sorted(theorems.items()):
            if not isinstance(info, dict):
                failures.append(
                    f"data/lean_audit.json: theorem {name}: entry must be an object"
                )
                continue
            if info.get("ok") is not True:
                failures.append(
                    f"data/lean_audit.json: theorem {name}: ok is not true"
                )
            axioms = info.get("axioms")
            if not isinstance(axioms, list) or not set(axioms) <= LEAN_AXIOM_POLICY:
                failures.append(
                    f"data/lean_audit.json: theorem {name}: non-standard axioms "
                    f"{axioms!r}"
                )
            expected_path = expected_theorems.get(name)
            if expected_path is not None and info.get("lean_path") != expected_path:
                failures.append(
                    f"data/lean_audit.json: theorem {name}: lean_path "
                    f"{info.get('lean_path')!r} != {expected_path!r}"
                )

    return failures


def validate_manifest(root: Path = REPO_ROOT) -> Tuple[int, List[str]]:
    checked, failures = validate_metadata(root)
    all_failures = list(failures)
    all_failures.extend(validate_index(root))
    return checked, all_failures


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main() -> int:
    parser = argparse.ArgumentParser(description="Validate IMO dataset files.")
    parser.add_argument(
        "--stage",
        choices=["problems", "solutions", "lean", "manifest", "coverage", "all"],
        default="all",
        help="Which validation stage to run.",
    )
    parser.add_argument(
        "--require-complete",
        action="store_true",
        help="Fail if any expected solution file is missing.",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root (defaults to this checkout).",
    )
    args = parser.parse_args()
    root = args.root.resolve()
    total_expected = sum(problem_count(y) for y in IMO_YEARS)
    overall_ok = True

    if args.stage in ("problems", "all"):
        checked, failures = validate_problems(root)
        if failures:
            overall_ok = False
            print(
                f"[problems] FAILED ({checked}/{total_expected} checked, {len(failures)} issues):"
            )
            _print_failures(failures)
        else:
            print(f"[problems] OK: {checked}/{total_expected} files valid")

    if args.stage in ("solutions", "all"):
        present, _, failures = validate_solutions(
            require_complete=args.require_complete, root=root
        )
        if failures:
            overall_ok = False
            print(
                f"[solutions] FAILED ({present}/{total_expected} present, {len(failures)} issues):"
            )
            _print_failures(failures)
        else:
            print(f"[solutions] OK: {present}/{total_expected} present and valid")

    if args.stage in ("lean", "all"):
        scanned, failures = validate_lean(root)
        if failures:
            overall_ok = False
            print(
                f"[lean] FAILED ({scanned} proof files scanned, {len(failures)} issues):"
            )
            _print_failures(failures)
        else:
            print(
                f"[lean] OK: {scanned}/{total_expected} proof files present, "
                "sorry/admit-free, and consistent with metadata + data/lean_sources.json "
                f"({total_expected - scanned} problems without proofs)"
            )

    if args.stage in ("manifest", "all"):
        checked, failures = validate_manifest(root)
        if failures:
            overall_ok = False
            print(
                f"[manifest] FAILED ({checked}/{total_expected} records parsed, {len(failures)} issues):"
            )
            _print_failures(failures)
        else:
            print(
                f"[manifest] OK: {checked}/{total_expected} metadata records valid; "
                "data/index.json agrees with metadata"
            )

    if args.stage in ("coverage", "all"):
        coverage_obj, failures = validate_coverage(root)
        if failures:
            overall_ok = False
            print(f"[coverage] FAILED ({len(failures)} issues):")
            _print_failures(failures)
        else:
            counts = coverage_obj["counts"] if coverage_obj else {}
            print(
                "[coverage] OK: coverage.json and coverage.md agree with metadata "
                f"({counts.get('lean_proofs')}/{counts.get('problems')} lean proofs, "
                f"{counts.get('missing_lean')} missing)"
            )

    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
