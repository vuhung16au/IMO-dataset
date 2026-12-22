#!/usr/bin/env python3
"""Verify the Lean 4 portion of the IMO dataset.

This script is the Phase 3 validation gate.  It performs three checks:

1. Static scan of every canonical ``problems/YYYY/pX.lean`` file:
   - comments (line ``--``, nested ``/- ... -/`` blocks, docstrings) and
     string literals are stripped, then the remaining tokens must not contain
     ``sorry`` or ``admit``;
   - ``lean-toolchain`` must be ``leanprover/lean4:v4.37.1``;
   - every problem in ``data/lean_sources.json`` must have its Lean file and
     every fully-qualified name in its ``theorem_names`` must be declared in
     that file (namespace scopes are resolved while scanning).
2. ``lake build Problems`` from the repository root (captured, generous
   timeout, tail recorded).
3. Axiom audit: one generated ``.cache/lean_audit/AxiomAudit.lean`` importing
   ``Problems`` with one ``#print axioms <name>`` line per theorem, run with
   ``lake env lean``.  Every theorem must be printed and its transitive
   axioms must be a subset of {propext, Classical.choice, Quot.sound}.

The machine-readable result is written to ``data/lean_audit.json`` with
deterministic (sorted) keys and no volatile timestamps.

Usage examples::

    python3 scripts/verify_lean.py                 # static + build + audit
    python3 scripts/verify_lean.py --static-only   # fast pre-check
    python3 scripts/verify_lean.py --build-only    # static + build, no audit
    python3 scripts/verify_lean.py --no-build      # re-audit existing build
    python3 scripts/verify_lean.py --quiet

Exit codes: 0 all checks passed, 1 verification failure, 2 setup/usage error.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Tuple

SCHEMA_VERSION = "1.0.0"
LEAN_TOOLCHAIN = "leanprover/lean4:v4.37.1"
BUILD_TARGET = "Problems"
ALLOWED_AXIOMS: Tuple[str, ...] = ("propext", "Classical.choice", "Quot.sound")
IMO_YEARS: Tuple[int, ...] = tuple(y for y in range(1959, 2027) if y != 1980)
AUDIT_DIR_REL = Path(".cache") / "lean_audit"
AUDIT_LEAN_REL = AUDIT_DIR_REL / "AxiomAudit.lean"
AUDIT_OUT_REL = AUDIT_DIR_REL / "AxiomAudit.out"
BUILD_LOG_REL = AUDIT_DIR_REL / "build.log"

# ---------------------------------------------------------------------------
# Lean lexing helpers
# ---------------------------------------------------------------------------

_RAW_STRING_OPEN_RE = re.compile(r'r(?P<hashes>#*)"')
_CHAR_LITERAL_RE = re.compile(r"'(?:\\.|[^\\'\n])'")
# A whole word token; Lean identifiers may contain unicode word chars and `'`.
_FORBIDDEN_TOKEN_RE = re.compile(r"(?<![\w'])(sorry|admit)(?![\w'])")


def strip_lean_comments_and_strings(source: str) -> str:
    """Return *source* with comments and string/char literals blanked out.

    Blanking preserves every newline and character offset, so line numbers and
    columns in the result match the original file.  Handles:
    - line comments ``-- ...``
    - nested block comments ``/- ... -/`` (including ``/--`` docstrings and
      ``/-!`` module docs)
    - ordinary and interpolated string literals ``"..."`` (with escapes)
    - raw strings ``r"..."`` / ``r#"..."#``
    - character literals ``'a'`` / ``'"'`` / ``'\\n'``
    """
    out: List[str] = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]

        # Line comment.
        if ch == "-" and source.startswith("--", i):
            j = source.find("\n", i)
            if j == -1:
                j = n
            out.append(" " * (j - i))
            i = j
            continue

        # Nested block comment (docstrings are block comments too).
        if ch == "/" and source.startswith("/-", i):
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if source.startswith("/-", j):
                    depth += 1
                    j += 2
                elif source.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            segment = source[i:j]
            out.append("".join("\n" if c == "\n" else " " for c in segment))
            i = j
            continue

        # Raw string literal: r"..." or r#"..."#.
        if ch == "r" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
            m = _RAW_STRING_OPEN_RE.match(source, i)
            if m:
                close = '"' + m.group("hashes")
                j = source.find(close, m.end())
                j = n if j == -1 else j + len(close)
                segment = source[i:j]
                out.append("".join("\n" if c == "\n" else " " for c in segment))
                i = j
                continue

        # Ordinary / interpolated string literal.
        if ch == '"':
            j = i + 1
            while j < n:
                cj = source[j]
                if cj == "\\":
                    j += 2
                    continue
                if cj == '"':
                    j += 1
                    break
                j += 1
            else:
                j = n
            segment = source[i:j]
            out.append("".join("\n" if c == "\n" else " " for c in segment))
            i = j
            continue

        # Character literal (must be checked before treating `'` as a prime).
        if ch == "'":
            m = _CHAR_LITERAL_RE.match(source, i)
            if m:
                out.append(" " * (m.end() - i))
                i = m.end()
                continue

        out.append(ch)
        i += 1
    return "".join(out)


# ---------------------------------------------------------------------------
# Declaration / namespace parsing
# ---------------------------------------------------------------------------

_NAMESPACE_RE = re.compile(r"^\s*(?:(?:public|private)\s+)?namespace\s+([^\s]+)")
_SECTION_RE = re.compile(
    r"^\s*(?:@\[[^\n]*\]\s*)*"
    r"(?:(?:public|private|noncomputable)\s+)*"
    r"section(?:\s+([^\s]+))?\s*$"
)
_END_RE = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\n]*?\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|public|scoped|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|irreducible_def)\s+"
    r"([^\s:({}\[\]=]+)"
)


def parse_declarations(stripped: str) -> Tuple[Dict[str, Dict[str, object]], List[str]]:
    """Resolve declarations in *stripped* Lean source to fully-qualified names.

    Returns ``(declarations, issues)`` where ``declarations`` maps a full name
    to ``{"line": int, "kind": str}``.  ``issues`` contains duplicate-name
    warnings (which would also make Lean fail, but the static report is more
    useful with the exact location).
    """
    declarations: Dict[str, Dict[str, object]] = {}
    issues: List[str] = []
    # Stack entries: ("ns", name) for namespaces, ("section", name|None).
    stack: List[Tuple[str, Optional[str]]] = []

    for lineno, line in enumerate(stripped.splitlines(), 1):
        s = line.strip()
        if not s:
            continue

        m = _NAMESPACE_RE.match(line)
        if m and s.startswith(("namespace ", "public namespace ", "private namespace ")):
            stack.append(("ns", m.group(1)))
            continue

        m = _SECTION_RE.match(line)
        if m:
            stack.append(("section", m.group(1)))
            continue

        m = _END_RE.match(line)
        if m:
            name = m.group(1)
            if name is not None:
                # Close the innermost scope with this name; Lean requires it to
                # be the innermost, but popping to the matching scope is more
                # forgiving of odd whitespace/attribute forms.
                idx = None
                for k in range(len(stack) - 1, -1, -1):
                    if stack[k][1] == name:
                        idx = k
                        break
                if idx is not None:
                    del stack[idx:]
                # An unmatched named `end` is ignored rather than popping an
                # unrelated scope; Lean reports such scoping errors itself.
            elif stack:
                stack.pop()
            continue

        m = _DECL_RE.match(line)
        if m:
            kind = re.search(
                r"(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom|irreducible_def)",
                s,
            )
            raw_name = m.group(1)
            # Drop universe parameters such as `foo.{u}`.
            raw_name = raw_name.split(".{")[0]
            if raw_name.startswith("_root_."):
                full = raw_name[len("_root_.") :]
            else:
                prefix = ".".join(
                    nm for kind_, nm in stack if kind_ == "ns" and nm
                )
                full = f"{prefix}.{raw_name}" if prefix else raw_name
            if full in declarations:
                issues.append(
                    f"line {lineno}: duplicate declaration '{full}' "
                    f"(first at line {declarations[full]['line']})"
                )
            else:
                declarations[full] = {
                    "line": lineno,
                    "kind": kind.group(1) if kind else "decl",
                }

    return declarations, issues


# ---------------------------------------------------------------------------
# data/lean_sources.json loading
# ---------------------------------------------------------------------------


@dataclass
class SourceProblem:
    problem_id: str
    lean_path: str
    theorem_names: List[str]
    source_url: Optional[str] = None
    extra: Dict[str, object] = field(default_factory=dict)


class ConfigError(Exception):
    """Missing or malformed input configuration (exit code 2)."""


def _normalize_rel_path(raw: str, repo_root: Path) -> str:
    p = Path(raw)
    if p.is_absolute():
        try:
            p = p.resolve().relative_to(repo_root.resolve())
        except ValueError:
            return p.as_posix()
    return Path(os.path.normpath(str(p))).as_posix()


def _extract_theorem_names(record: dict) -> List[str]:
    raw = None
    for key in ("theorem_names", "theorems", "theorem", "names"):
        if key in record and record[key] is not None:
            raw = record[key]
            break
    if raw is None:
        return []
    if isinstance(raw, str):
        raw = [raw]
    if not isinstance(raw, (list, tuple)):
        return []
    names: List[str] = []
    for item in raw:
        if isinstance(item, str) and item.strip():
            names.append(item.strip())
        elif isinstance(item, dict):
            for key in ("name", "full_name", "theorem_name", "theorem", "id"):
                val = item.get(key)
                if isinstance(val, str) and val.strip():
                    names.append(val.strip())
                    break
    return names


def load_lean_sources(repo_root: Path) -> List[SourceProblem]:
    path = repo_root / "data" / "lean_sources.json"
    if not path.is_file():
        raise ConfigError(f"missing {path.relative_to(repo_root)}")
    try:
        raw = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"cannot read {path}: {exc}") from exc

    # Tolerate a few reasonable container shapes:
    #   {"imo_1959_p1": {...}, ...}
    #   {"problems": {"imo_1959_p1": {...}, ...}}
    #   {"problems": [{...}, ...]} / [ {...}, ... ]
    keys = ("problems", "sources", "entries", "items", "records")
    if isinstance(raw, dict) and any(k in raw and isinstance(raw[k], (dict, list)) for k in keys):
        container = None
        for k in keys:
            if k in raw and isinstance(raw[k], (dict, list)):
                container = raw[k]
                break
        entries_iter: Iterable[Tuple[Optional[str], object]] = (
            container.items() if isinstance(container, dict) else [(None, e) for e in container]
        )
    elif isinstance(raw, dict):
        entries_iter = raw.items()
    elif isinstance(raw, list):
        entries_iter = [(None, e) for e in raw]
    else:
        raise ConfigError("data/lean_sources.json: top level must be an object or list")

    problems: List[SourceProblem] = []
    seen_ids: set = set()
    for key, rec in entries_iter:
        if not isinstance(rec, dict):
            continue
        # Top-level metadata blocks (e.g. "_meta", "schema_version") are not
        # problem records; skip entries that carry neither theorem names nor a
        # lean path and whose key does not look like a problem id.
        if key in ("schema_version", "generated_at", "source", "_meta", "meta", "version"):
            continue
        pid_raw = rec.get("id") or rec.get("problem_id") or rec.get("problemId") or key
        pid = pid_raw if isinstance(pid_raw, str) else None
        lean_path_raw = rec.get("lean_path") or rec.get("path")
        theorem_names = _extract_theorem_names(rec)
        if lean_path_raw is None and theorem_names == [] and not (pid and re.match(r"^imo_\d{4}_p\d+", pid)):
            # Not a problem record (e.g. metadata block).
            continue
        if pid is None:
            raise ConfigError("data/lean_sources.json: problem record without an id")
        if pid in seen_ids:
            raise ConfigError(f"data/lean_sources.json: duplicate problem id '{pid}'")
        seen_ids.add(pid)

        if lean_path_raw is None:
            m = re.fullmatch(r"imo_(\d{4})_p(\d+)", pid)
            if not m:
                raise ConfigError(
                    f"data/lean_sources.json: '{pid}' has no lean_path and cannot be derived from id"
                )
            lean_path_raw = f"problems/{m.group(1)}/p{m.group(2)}.lean"
        if not isinstance(lean_path_raw, str):
            raise ConfigError(f"data/lean_sources.json: '{pid}' has non-string lean_path")
        lean_path = _normalize_rel_path(lean_path_raw, repo_root)

        problems.append(
            SourceProblem(
                problem_id=pid,
                lean_path=lean_path,
                theorem_names=theorem_names,
                source_url=rec.get("source_url") if isinstance(rec.get("source_url"), str) else None,
            )
        )

    if not problems:
        raise ConfigError("data/lean_sources.json contains no problem records")
    problems.sort(key=lambda p: p.problem_id)
    return problems


# ---------------------------------------------------------------------------
# Static scan
# ---------------------------------------------------------------------------


def discover_canonical_lean_files(repo_root: Path) -> List[str]:
    """Return sorted repo-relative paths of canonical ``problems/YYYY/pX.lean``.

    Only 4-digit IMO year directories (1959..2026 except 1980) are visited.
    ``problems/Problems/`` (the Lake shim) and ``problems/Problems.lean`` are
    never scanned.
    """
    problems_dir = repo_root / "problems"
    if not problems_dir.is_dir():
        return []
    found: List[str] = []
    for year_dir in sorted(problems_dir.iterdir(), key=lambda p: p.name):
        if not year_dir.is_dir():
            continue
        if not re.fullmatch(r"\d{4}", year_dir.name):
            continue
        year = int(year_dir.name)
        if year not in IMO_YEARS:
            continue
        try:
            children = sorted(year_dir.iterdir(), key=lambda p: p.name)
        except OSError:
            continue
        for f in children:
            if re.fullmatch(r"p\d+\.lean", f.name) and f.is_file():
                found.append(f.relative_to(repo_root).as_posix())
    return sorted(found)


def problem_count_for_year(year: int) -> int:
    return 7 if year in (1960, 1962) else 6


def scan_lean_file(repo_root: Path, rel_path: str) -> Dict[str, object]:
    """Statically scan one canonical Lean file."""
    path = repo_root / rel_path
    issues: List[str] = []
    hits: List[Dict[str, object]] = []
    declarations: Dict[str, Dict[str, object]] = {}

    try:
        source = path.read_text(encoding="utf-8")
    except UnicodeDecodeError as exc:
        return {
            "ok": False,
            "issues": [f"not valid UTF-8: {exc}"],
            "declarations": {},
            "sorry_hits": [],
        }
    except OSError as exc:
        return {
            "ok": False,
            "issues": [f"cannot read file: {exc}"],
            "declarations": {},
            "sorry_hits": [],
        }

    if not source.strip():
        issues.append("file is empty")

    stripped = strip_lean_comments_and_strings(source)
    original_lines = source.splitlines()

    for m in _FORBIDDEN_TOKEN_RE.finditer(stripped):
        lineno = stripped.count("\n", 0, m.start()) + 1
        snippet = original_lines[lineno - 1].strip() if 0 < lineno <= len(original_lines) else ""
        hits.append(
            {
                "file": rel_path,
                "line": lineno,
                "column": m.start() - stripped.rfind("\n", 0, m.start()),
                "token": m.group(1),
                "snippet": snippet[:200],
            }
        )
        issues.append(f"line {lineno}: forbidden token '{m.group(1)}'")

    declarations, decl_issues = parse_declarations(stripped)
    for msg in decl_issues:
        issues.append(msg)

    # Canonical naming check: problems/YYYY/pX.lean with X within the official
    # problem count for that year.
    m = re.fullmatch(r"problems/(\d{4})/p(\d+)\.lean", rel_path)
    if m:
        year, num = int(m.group(1)), int(m.group(2))
        if year not in IMO_YEARS:
            issues.append(f"non-canonical year directory {year}")
        elif not (1 <= num <= problem_count_for_year(year)):
            issues.append(
                f"problem number p{num} outside official range 1..{problem_count_for_year(year)} for {year}"
            )
    else:
        issues.append("path is not canonical problems/YYYY/pX.lean")

    return {
        "ok": not issues,
        "issues": issues,
        "declarations": declarations,
        "sorry_hits": hits,
    }


def run_static_scan(
    repo_root: Path,
    sources: List[SourceProblem],
    quiet: bool = False,
) -> Dict[str, object]:
    """Run the complete static gate and return a JSON-serialisable report."""
    scanned_paths = discover_canonical_lean_files(repo_root)
    file_reports: Dict[str, Dict[str, object]] = {}
    global_issues: List[str] = []
    unlisted: List[str] = []
    missing_files: List[str] = []
    missing_declarations: List[Dict[str, str]] = []
    path_id_mismatches: List[Dict[str, str]] = []
    all_hits: List[Dict[str, object]] = []

    for rel in scanned_paths:
        report = scan_lean_file(repo_root, rel)
        file_reports[rel] = report
        all_hits.extend(report["sorry_hits"])  # type: ignore[arg-type]
        if not quiet:
            status = "OK" if report["ok"] else "FAIL"
            n_decl = len(report["declarations"])  # type: ignore[arg-type]
            print(f"[{status}] {rel} (declarations={n_decl})", flush=True)
            for issue in report["issues"]:  # type: ignore[union-attr]
                print(f"       {issue}", flush=True)

    # Toolchain file.
    toolchain_path = repo_root / "lean-toolchain"
    actual_toolchain: Optional[str] = None
    if toolchain_path.is_file():
        try:
            actual_toolchain = toolchain_path.read_text(encoding="utf-8").strip()
        except (OSError, UnicodeDecodeError):
            actual_toolchain = None
    toolchain_ok = actual_toolchain == LEAN_TOOLCHAIN
    if not toolchain_ok:
        global_issues.append(
            f"lean-toolchain: expected '{LEAN_TOOLCHAIN}', got {actual_toolchain!r}"
        )

    # Cross-check data/lean_sources.json against the scanned files.
    sources_by_path: Dict[str, List[SourceProblem]] = {}
    expected_names: List[str] = []
    name_to_source: Dict[str, SourceProblem] = {}
    for src in sources:
        sources_by_path.setdefault(src.lean_path, []).append(src)
        # problem id must agree with its lean_path (imo_YYYY_pX -> problems/YYYY/pX.lean)
        m = re.fullmatch(r"imo_(\d{4})_p(\d+)", src.problem_id)
        if m:
            expected_path = f"problems/{m.group(1)}/p{m.group(2)}.lean"
            if src.lean_path != expected_path:
                msg = (
                    f"{src.problem_id}: lean_path '{src.lean_path}' does not match "
                    f"id-derived path '{expected_path}'"
                )
                path_id_mismatches.append(
                    {"problem_id": src.problem_id, "lean_path": src.lean_path, "expected": expected_path}
                )
                global_issues.append(msg)
                if src.lean_path in file_reports:
                    file_reports[src.lean_path]["issues"].append(msg)  # type: ignore[union-attr]
                    file_reports[src.lean_path]["ok"] = False

        if not src.theorem_names:
            msg = f"{src.problem_id}: no theorem_names in data/lean_sources.json"
            global_issues.append(msg)
            if src.lean_path in file_reports:
                file_reports[src.lean_path]["issues"].append(msg)  # type: ignore[union-attr]
                file_reports[src.lean_path]["ok"] = False
            continue

        if src.lean_path not in file_reports:
            msg = f"{src.problem_id}: missing canonical Lean file '{src.lean_path}'"
            missing_files.append(src.lean_path)
            global_issues.append(msg)
            continue

        report = file_reports[src.lean_path]
        decls: Dict[str, Dict[str, object]] = report["declarations"]  # type: ignore[assignment]
        for name in src.theorem_names:
            if name in name_to_source:
                other = name_to_source[name].problem_id
                msg = f"theorem name '{name}' listed for both {other} and {src.problem_id}"
                global_issues.append(msg)
                report["issues"].append(msg)  # type: ignore[union-attr]
                report["ok"] = False
                continue
            name_to_source[name] = src
            expected_names.append(name)
            if name not in decls:
                msg = (
                    f"{src.problem_id}: theorem '{name}' not declared in '{src.lean_path}'"
                )
                missing_declarations.append(
                    {"problem_id": src.problem_id, "theorem": name, "lean_path": src.lean_path}
                )
                global_issues.append(msg)
                report["issues"].append(msg)  # type: ignore[union-attr]
                report["ok"] = False

    # Report canonical files not referenced by lean_sources.json as a warning
    # (the hard requirement is only one direction, but an unlisted proof file
    # is almost certainly an oversight).
    known_paths = set(sources_by_path)
    for rel in scanned_paths:
        if rel not in known_paths:
            unlisted.append(rel)

    # Per-file issues are the source of global issues for local problems.
    for rel, report in file_reports.items():
        for issue in report["issues"]:  # type: ignore[union-attr]
            if issue not in global_issues:
                global_issues.append(issue)

    static_ok = (
        toolchain_ok
        and not global_issues
        and not missing_files
        and not missing_declarations
        and not all_hits
        and all(bool(r["ok"]) for r in file_reports.values())
    )

    return {
        "ok": static_ok,
        "files_scanned": len(scanned_paths),
        "theorems_expected": len(expected_names),
        "files": {
            rel: {
                "ok": bool(r["ok"]),
                "issues": list(r["issues"]),  # type: ignore[arg-type]
            }
            for rel, r in sorted(file_reports.items())
        },
        "toolchain": {
            "expected": LEAN_TOOLCHAIN,
            "actual": actual_toolchain,
            "ok": toolchain_ok,
        },
        "sorry_admit_hits": all_hits,
        "missing_files": sorted(set(missing_files)),
        "missing_declarations": missing_declarations,
        "path_id_mismatches": path_id_mismatches,
        "unlisted_lean_files": sorted(unlisted),
        "issues": global_issues,
        "theorem_names": sorted(expected_names),
        "theory_names_to_source": {  # kept internal, stripped before JSON
            name: {"problem_id": src.problem_id, "lean_path": src.lean_path}
            for name, src in name_to_source.items()
        },
    }


def public_static_report(static: Dict[str, object]) -> Dict[str, object]:
    """Drop internal helper fields before serialising the static report."""
    drop = {"theorem_names", "theory_names_to_source"}
    return {k: v for k, v in static.items() if k not in drop}


# ---------------------------------------------------------------------------
# Subprocess helper
# ---------------------------------------------------------------------------

_ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]")


def run_command(
    cmd: Sequence[str],
    cwd: Path,
    timeout: int,
    log_path: Optional[Path] = None,
) -> Dict[str, object]:
    """Run *cmd*, capturing combined stdout/stderr, and kill its group on timeout."""
    start = time.monotonic()
    timed_out = False
    output = ""
    exit_code: Optional[int] = None
    try:
        proc = subprocess.Popen(
            list(cmd),
            cwd=str(cwd),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            start_new_session=True,
        )
    except OSError as exc:
        duration = time.monotonic() - start
        output = f"[verify_lean] failed to launch {list(cmd)}: {exc}\n"
        if log_path is not None:
            log_path.parent.mkdir(parents=True, exist_ok=True)
            log_path.write_text(output, encoding="utf-8")
        return {
            "exit_code": None,
            "timed_out": False,
            "duration_seconds": round(duration, 3),
            "output": output,
        }

    try:
        output, _ = proc.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        timed_out = True
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            try:
                proc.kill()
            except OSError:
                pass
        try:
            output, _ = proc.communicate(timeout=60)
        except subprocess.TimeoutExpired:
            output = ""
        output = (output or "") + f"\n[verify_lean] timed out after {timeout}s\n"
    except KeyboardInterrupt:
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            pass
        proc.communicate()
        raise

    exit_code = proc.returncode
    duration = time.monotonic() - start
    output = output or ""
    if log_path is not None:
        log_path.parent.mkdir(parents=True, exist_ok=True)
        log_path.write_text(output, encoding="utf-8")
    return {
        "exit_code": exit_code,
        "timed_out": timed_out,
        "duration_seconds": round(duration, 3),
        "output": output,
    }


def clean_output_lines(output: str, tail_lines: int = 40) -> List[str]:
    """Return a deterministic tail of cleaned output lines."""
    text = _ANSI_RE.sub("", output)
    text = text.replace("\r", "\n")
    # Lake suffixes per-file progress lines with elapsed times such as
    # "(275ms)" and prefixes them with a job index such as "[18748/19097]".
    # Those progress indices and durations vary between identical cached
    # builds, so they are normalized out of the JSON tail; the raw output is
    # kept in .cache/lean_audit/build.log.
    timing_re = re.compile(r"\(\d+(?:\.\d+)?(?:ms|s|m|µs|us)\)")
    progress_re = re.compile(r"\[\d+/\d+\]\s*")
    lines: List[str] = []
    for raw_line in text.splitlines():
        line = progress_re.sub("", raw_line.rstrip())
        line = timing_re.sub("(…)", line)
        if not line.strip():
            continue
        if len(line) > 500:
            line = line[:500] + "…"
        lines.append(line)
    if tail_lines <= 0:
        return []
    return lines[-tail_lines:]


# ---------------------------------------------------------------------------
# Build
# ---------------------------------------------------------------------------


def run_build(repo_root: Path, timeout: int, quiet: bool, tail_lines: int = 40) -> Dict[str, object]:
    log_path = repo_root / BUILD_LOG_REL
    if not quiet:
        print(
            f"\n== lake build {BUILD_TARGET} ==\n"
            f"$ lake build {BUILD_TARGET}  (cwd={repo_root}, timeout={timeout}s)",
            flush=True,
        )
    result = run_command(["lake", "build", BUILD_TARGET], repo_root, timeout, log_path)
    output: str = result["output"]  # type: ignore[assignment]
    exit_code = result["exit_code"]
    timed_out = bool(result["timed_out"])
    ok = (not timed_out) and exit_code == 0
    tail = clean_output_lines(output, tail_lines)
    if not quiet or not ok:
        if ok:
            print(f"Build OK in {result['duration_seconds']}s (exit 0)", flush=True)
            if tail:
                print(f"  tail: {tail[-1]}", flush=True)
        else:
            print(
                f"Build FAILED in {result['duration_seconds']}s "
                f"(exit={exit_code}, timed_out={timed_out}); last {len(tail)} lines:",
                flush=True,
            )
            for line in tail[-tail_lines:]:
                print(f"  {line}", flush=True)
    return {
        "ok": ok,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "duration_seconds": result["duration_seconds"],
        "tail": tail,
        "log_file": BUILD_LOG_REL.as_posix(),
    }


def problems_olean_path(repo_root: Path) -> Path:
    return repo_root / ".lake" / "build" / "lib" / "lean" / "Problems.olean"


# ---------------------------------------------------------------------------
# Axiom audit
# ---------------------------------------------------------------------------


def parse_axiom_output(
    output: str,
    theorem_names: Sequence[str],
    allowed: Sequence[str] = ALLOWED_AXIOMS,
) -> Dict[str, object]:
    """Parse Lean's ``#print axioms`` output for *theorem_names*.

    Lean prints (possibly line-wrapped)::

        'Foo.bar' depends on axioms: [propext, Classical.choice, Quot.sound]
        'Foo.baz' does not depend on any axioms

    Returns ``{"axioms": {name: [...]}, "raw_axioms": {name: [...]},
    "missing": [...], "parse_errors": [...]}``.
    """
    allowed_set = set(allowed)
    # The audit file has one #print per unique theorem name.
    theorem_names = list(dict.fromkeys(theorem_names))
    parsed: Dict[str, List[str]] = {}
    raw_parsed: Dict[str, List[str]] = {}
    missing: List[str] = []
    parse_errors: List[str] = []

    for name in theorem_names:
        pattern = re.compile(
            r"'" + re.escape(name) + r"' (depends on axioms: \[|does not depend on any axioms)"
        )
        m = pattern.search(output)
        if m is None:
            missing.append(name)
            continue
        if m.group(1).startswith("depends"):
            close = output.find("]", m.end())
            if close == -1:
                parse_errors.append(f"{name}: unterminated axiom list in output")
                missing.append(name)
                continue
            body = output[m.end() : close]
            tokens = [tok.strip() for tok in re.split(r"[,\s]+", body) if tok.strip()]
            if not tokens:
                parse_errors.append(f"{name}: empty axiom list")
                missing.append(name)
                continue
            # Guard against accidentally swallowing a following line's text if
            # the expected `]` was never printed: a valid axiom token must look
            # like a Lean name.
            bad = [t for t in tokens if not re.fullmatch(r"[A-Za-z_][\w.'«»]*", t)]
            if bad:
                parse_errors.append(f"{name}: malformed axiom token(s): {bad!r}")
                missing.append(name)
                continue
        else:
            tokens = []
        raw_parsed[name] = tokens
        normalized: List[str] = []
        for tok in tokens:
            if tok.startswith("_root_."):
                tok = tok[len("_root_.") :]
            normalized.append(tok)
        parsed[name] = normalized

    # Any `depends on axioms` block we could not attribute is suspicious.
    # Counting output markers (instead of re-parsing quoted names) keeps this
    # robust for theorem names containing primes such as `Foo.bar'`.
    marker_count = output.count("depends on axioms: [") + output.count(
        "does not depend on any axioms"
    )
    if marker_count > len(parsed):
        extra = marker_count - len(parsed)
        # Unterminated/malformed blocks were already reported above; avoid
        # double-reporting those.
        if not any("unterminated" in e or "malformed" in e or "empty axiom" in e for e in parse_errors):
            parse_errors.append(
                f"{extra} axiom output block(s) did not match any expected theorem name"
            )

    return {
        "axioms": parsed,
        "raw_axioms": raw_parsed,
        "missing": missing,
        "parse_errors": parse_errors,
        "allowed": sorted(allowed_set),
    }


def run_axiom_audit(
    repo_root: Path,
    theorem_names: Sequence[str],
    timeout: int,
    quiet: bool,
) -> Dict[str, object]:
    """Generate and run the single-file ``#print axioms`` audit."""
    names = sorted(dict.fromkeys(theorem_names))
    audit_dir = repo_root / AUDIT_DIR_REL
    audit_dir.mkdir(parents=True, exist_ok=True)
    audit_lean = repo_root / AUDIT_LEAN_REL

    lines = [
        "-- Generated by scripts/verify_lean.py. Do not edit by hand.",
        f"-- Axiom audit for {len(names)} fully-qualified theorem names.",
        "import Problems",
        "",
    ]
    for name in names:
        lines.append(f"#print axioms {name}")
    audit_lean.write_text("\n".join(lines) + "\n", encoding="utf-8")

    # If we are running --no-build, make sure there is an actual build to audit.
    if not problems_olean_path(repo_root).is_file():
        msg = (
            f"missing {problems_olean_path(repo_root).relative_to(repo_root)}; "
            "run `lake build Problems` (or verify_lean.py without --no-build) first"
        )
        if not quiet:
            print(f"\n== Axiom audit ==\nSKIPPED: {msg}", flush=True)
        return {
            "ok": False,
            "exit_code": None,
            "timed_out": False,
            "duration_seconds": 0.0,
            "expected": len(names),
            "parsed": 0,
            "missing": list(names),
            "parse_errors": [msg],
            "lean_file": AUDIT_LEAN_REL.as_posix(),
            "output_file": None,
            "axioms": {},
            "raw_axioms": {},
            "skipped": True,
        }

    if not quiet:
        print(
            f"\n== Axiom audit ==\n"
            f"$ lake env lean {AUDIT_LEAN_REL.as_posix()}  "
            f"({len(names)} theorems, timeout={timeout}s)",
            flush=True,
        )
    result = run_command(
        ["lake", "env", "lean", AUDIT_LEAN_REL.as_posix()],
        repo_root,
        timeout,
        repo_root / AUDIT_OUT_REL,
    )
    output: str = result["output"]  # type: ignore[assignment]
    parsed = parse_axiom_output(output, names)
    axioms_by_name: Dict[str, List[str]] = parsed["axioms"]  # type: ignore[assignment]
    raw_by_name: Dict[str, List[str]] = parsed["raw_axioms"]  # type: ignore[assignment]
    missing: List[str] = parsed["missing"]  # type: ignore[assignment]
    parse_errors: List[str] = parsed["parse_errors"]  # type: ignore[assignment]
    exit_code = result["exit_code"]
    timed_out = bool(result["timed_out"])

    audit_ok = (
        (not timed_out)
        and exit_code == 0
        and not missing
        and not parse_errors
        and len(axioms_by_name) == len(names)
    )

    if not quiet or not audit_ok:
        if audit_ok:
            print(
                f"Audit OK in {result['duration_seconds']}s (exit 0): "
                f"parsed {len(axioms_by_name)}/{len(names)} theorems",
                flush=True,
            )
        else:
            print(
                f"Audit FAILED in {result['duration_seconds']}s "
                f"(exit={exit_code}, timed_out={timed_out}): "
                f"parsed {len(axioms_by_name)}/{len(names)}; missing={len(missing)}; "
                f"parse_errors={len(parse_errors)}",
                flush=True,
            )
            for msg in parse_errors:
                print(f"  parse: {msg}", flush=True)
            for name in missing[:20]:
                print(f"  missing: {name}", flush=True)
            if len(missing) > 20:
                print(f"  ... and {len(missing) - 20} more missing", flush=True)
            if exit_code not in (0, None):
                for line in clean_output_lines(output, 25):
                    print(f"  | {line}", flush=True)

    return {
        "ok": audit_ok,
        "exit_code": exit_code,
        "timed_out": timed_out,
        "duration_seconds": result["duration_seconds"],
        "expected": len(names),
        "parsed": len(axioms_by_name),
        "missing": missing,
        "parse_errors": parse_errors,
        "lean_file": AUDIT_LEAN_REL.as_posix(),
        "output_file": AUDIT_OUT_REL.as_posix(),
        "axioms": axioms_by_name,
        "raw_axioms": raw_by_name,
        "skipped": False,
    }


# ---------------------------------------------------------------------------
# Main verification pipeline
# ---------------------------------------------------------------------------


def build_audit_json(
    static: Dict[str, object],
    build: Optional[Dict[str, object]],
    audit: Optional[Dict[str, object]],
    sources: List[SourceProblem],
    scanned_file_count: int,
) -> Dict[str, object]:
    """Assemble the deterministic deliverable ``data/lean_audit.json`` object."""
    # Map theorem -> source (first occurrence, sources are sorted by id).
    name_order: List[str] = []
    name_ref: Dict[str, SourceProblem] = {}
    for src in sources:
        for name in src.theorem_names:
            if name not in name_ref:
                name_ref[name] = src
                name_order.append(name)

    axioms_map: Dict[str, List[str]] = {}
    raw_map: Dict[str, List[str]] = {}
    if audit is not None:
        axioms_map = audit.get("axioms", {})  # type: ignore[assignment]
        raw_map = audit.get("raw_axioms", {})  # type: ignore[assignment]

    allowed_set = set(ALLOWED_AXIOMS)
    theorems: Dict[str, Dict[str, object]] = {}
    violations: List[str] = []
    axiom_counts: Dict[str, int] = {}

    static_issues: List[str] = list(static.get("issues", []))  # type: ignore[arg-type]
    # `issues` already contains cross-check failures; make sure nothing stale
    # leaked from internal keys.
    for issue in static_issues:
        if issue.startswith(("build:", "axiom audit:", "theorem ")):
            violations.append(issue)
        else:
            violations.append(issue)

    build_ok = False
    if build is not None:
        build_ok = bool(build.get("ok"))
        if not build_ok:
            if build.get("timed_out"):
                violations.append(
                    f"build: `lake build {BUILD_TARGET}` timed out after {build.get('duration_seconds')}s"
                )
            else:
                violations.append(
                    f"build: `lake build {BUILD_TARGET}` failed (exit_code={build.get('exit_code')})"
                )

    audit_ok = False
    if audit is not None:
        audit_ok = bool(audit.get("ok"))
        if not audit_ok:
            if audit.get("skipped"):
                violations.append("axiom audit: skipped (" + "; ".join(audit.get("parse_errors", [])) + ")")
            elif audit.get("timed_out"):
                violations.append("axiom audit: `lake env lean` timed out")
            elif audit.get("exit_code") not in (0, None):
                violations.append(f"axiom audit: `lake env lean` exited with code {audit.get('exit_code')}")
            for msg in audit.get("parse_errors", []):  # type: ignore[union-attr]
                if not str(msg).startswith("missing "):
                    violations.append(f"axiom audit: {msg}")

    for name in name_order:
        src = name_ref[name]
        entry: Dict[str, object] = {
            "lean_path": src.lean_path,
            "axioms": [],
            "ok": False,
        }
        if audit is not None and name in axioms_map:
            raw_list = list(raw_map.get(name, axioms_map[name]))
            norm_list = list(axioms_map[name])
            entry["axioms"] = norm_list
            if raw_list != norm_list:
                entry["axioms_raw"] = raw_list
            disallowed = [a for a in norm_list if a not in allowed_set]
            entry["ok"] = not disallowed
            if disallowed:
                violations.append(
                    f"theorem {name}: disallowed axiom(s): {', '.join(disallowed)}"
                )
            for ax in norm_list:
                axiom_counts[ax] = axiom_counts.get(ax, 0) + 1
        else:
            # Missing or unparsed theorem.
            entry["ok"] = False
            if audit is not None:
                if name in audit.get("missing", []):  # type: ignore[operator]
                    entry["error"] = "missing from #print axioms output"
                    violations.append(f"theorem {name}: missing from axiom audit output")
                else:
                    entry["error"] = "not audited"
                    violations.append(f"theorem {name}: not audited")
            else:
                entry["error"] = "axiom audit not run"
        theorems[name] = entry

    if audit is None:
        # build-only / static-only modes never produce a final deliverable.
        pass

    axioms_used = sorted(axiom_counts)
    files = int(static.get("files_scanned", scanned_file_count))
    all_ok = bool(
        static.get("ok")
        and build is not None
        and build_ok
        and audit is not None
        and audit_ok
        and audit.get("parsed") == len(theorems)
        and not violations
        and all(bool(t.get("ok")) for t in theorems.values())
        and len(theorems) == len(name_order)
    )

    out: Dict[str, object] = {
        "schema_version": SCHEMA_VERSION,
        "lean_toolchain": LEAN_TOOLCHAIN,
        "allowed_axioms": list(ALLOWED_AXIOMS),
        "build": {
            "target": BUILD_TARGET,
            "ok": build_ok,
            "exit_code": build.get("exit_code") if build is not None else None,
            "file_count": files,
            "tail": list(build.get("tail", [])) if build is not None else [],
        },
        "static_scan": public_static_report(static),
        "axiom_audit": {
            "ok": audit_ok,
            "exit_code": audit.get("exit_code") if audit is not None else None,
            "expected": audit.get("expected") if audit is not None else len(name_order),
            "parsed": audit.get("parsed") if audit is not None else 0,
            "missing": list(audit.get("missing", [])) if audit is not None else [],
            "parse_errors": list(audit.get("parse_errors", [])) if audit is not None else [],
            "lean_file": audit.get("lean_file") if audit is not None else AUDIT_LEAN_REL.as_posix(),
            "output_file": audit.get("output_file") if audit is not None else None,
        },
        "theorems": theorems,
        "summary": {
            "theorems": len(name_order),
            "files": files,
            "theorems_audited": int(audit.get("parsed", 0)) if audit is not None else 0,
            "axioms_used": axioms_used,
            "axiom_counts": {k: axiom_counts[k] for k in sorted(axiom_counts)},
            "violations": violations,
            "all_ok": all_ok,
        },
    }
    return out


def print_summary(audit_json: Dict[str, object]) -> None:
    summary: Dict[str, object] = audit_json["summary"]  # type: ignore[assignment]
    build: Dict[str, object] = audit_json["build"]  # type: ignore[assignment]
    static: Dict[str, object] = audit_json["static_scan"]  # type: ignore[assignment]
    ax_audit: Dict[str, object] = audit_json["axiom_audit"]  # type: ignore[assignment]

    print("\n== Summary ==", flush=True)
    print(
        f"static_scan: ok={static['ok']} files={static['files_scanned']} "
        f"theorems_expected={static['theorems_expected']} "
        f"sorry_admit_hits={len(static['sorry_admit_hits'])} "
        f"missing_files={len(static['missing_files'])} "
        f"missing_declarations={len(static['missing_declarations'])}",
        flush=True,
    )
    print(
        f"build: ok={build['ok']} exit_code={build['exit_code']} files={build['file_count']}",
        flush=True,
    )
    print(
        f"axiom_audit: ok={ax_audit['ok']} parsed={ax_audit['parsed']}/{ax_audit['expected']} "
        f"missing={len(ax_audit['missing'])}",
        flush=True,
    )
    counts: Dict[str, int] = summary.get("axiom_counts", {})  # type: ignore[assignment]
    if counts:
        print(
            "axioms_used: "
            + ", ".join(f"{k} ({v})" for k, v in sorted(counts.items())),
            flush=True,
        )
    else:
        print("axioms_used: (none)", flush=True)
    violations: List[str] = summary.get("violations", [])  # type: ignore[assignment]
    if violations:
        print(f"violations ({len(violations)}):", flush=True)
        for v in violations:
            print(f"  - {v}", flush=True)
    print(f"all_ok: {summary['all_ok']}", flush=True)


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Static Lean scan, `lake build Problems`, and #print axioms audit for the IMO dataset."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument(
        "--repo-root",
        default=str(Path(__file__).resolve().parent.parent),
        help="repository root (default: parent of the scripts/ directory)",
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--no-build",
        action="store_true",
        help="skip `lake build Problems` and audit the existing build artifacts",
    )
    group.add_argument(
        "--build-only",
        action="store_true",
        help="run the static scan and `lake build Problems`, then stop (no audit, no audit JSON written)",
    )
    group.add_argument(
        "--static-only",
        action="store_true",
        help="run only the static scan (fast; no build, no audit, no audit JSON written)",
    )
    parser.add_argument("--quiet", action="store_true", help="suppress per-file/progress output")
    parser.add_argument(
        "--build-timeout",
        type=int,
        default=3600,
        help="timeout in seconds for `lake build Problems` (default: 3600)",
    )
    parser.add_argument(
        "--audit-timeout",
        type=int,
        default=1800,
        help="timeout in seconds for `lake env lean` axiom audit (default: 1800)",
    )
    parser.add_argument(
        "--tail-lines",
        type=int,
        default=40,
        help="number of build output lines to keep in the audit JSON tail (default: 40)",
    )
    parser.add_argument(
        "--output",
        default="data/lean_audit.json",
        help="audit JSON output path, relative to repo root (default: data/lean_audit.json)",
    )
    return parser.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = parse_args(argv)
    repo_root = Path(args.repo_root).resolve()
    if not (repo_root / "problems").is_dir():
        print(f"error: {repo_root} does not look like the repo root (no problems/ directory)", file=sys.stderr)
        return 2

    try:
        sources = load_lean_sources(repo_root)
    except ConfigError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    print("== Lean static scan ==", flush=True)
    static = run_static_scan(repo_root, sources, quiet=bool(args.quiet))
    scanned_count = int(static["files_scanned"])

    if args.static_only:
        print_summary(
            build_audit_json(static, None, None, sources, scanned_count)
        )
        print("(--static-only: build/audit skipped; data/lean_audit.json not written)", flush=True)
        return 0 if static["ok"] else 1

    if args.build_only:
        build = run_build(repo_root, args.build_timeout, bool(args.quiet), args.tail_lines)
        temporary = build_audit_json(static, build, None, sources, scanned_count)
        print_summary(temporary)
        print("(--build-only: axiom audit skipped; data/lean_audit.json not written)", flush=True)
        ok = bool(static["ok"]) and bool(build["ok"])
        return 0 if ok else 1

    out_path = Path(args.output)
    if not out_path.is_absolute():
        out_path = repo_root / out_path

    # Full run or --no-build.
    if args.no_build:
        # Re-audit the existing build artifacts.  Reuse the build record from
        # the last successful audit JSON so --no-build does not turn a valid
        # deliverable into a false failure; refuse to run if there is no such
        # record (running --no-build without ever building would be meaningless).
        prior: Optional[dict] = None
        if out_path.is_file():
            try:
                loaded = json.loads(out_path.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    prior = loaded
            except (OSError, UnicodeDecodeError, json.JSONDecodeError):
                prior = None
        prior_build = prior.get("build") if isinstance(prior, dict) else None
        prior_ok = (
            isinstance(prior_build, dict)
            and prior_build.get("ok") is True
            and prior_build.get("exit_code") == 0
            and prior_build.get("target") == BUILD_TARGET
            and prior_build.get("file_count") == scanned_count
            and prior is not None
            and prior.get("lean_toolchain") == LEAN_TOOLCHAIN
        )
        if not prior_ok:
            print(
                f"error: --no-build needs an existing successful build record in "
                f"{out_path} (target={BUILD_TARGET}, file_count={scanned_count}); "
                "run verify_lean.py without --no-build first",
                file=sys.stderr,
            )
            return 2
        assert isinstance(prior_build, dict)
        build: Optional[Dict[str, object]] = dict(prior_build)
        print(
            f"\n== lake build {BUILD_TARGET} ==\n"
            f"--no-build: reusing build record from {out_path.name} "
            f"(ok=True, exit_code=0, file_count={scanned_count})",
            flush=True,
        )
    else:
        build = run_build(repo_root, args.build_timeout, bool(args.quiet), args.tail_lines)

    if build is not None and not build["ok"]:
        # Do not audit stale/incomplete build artifacts after a failed build.
        audit: Optional[Dict[str, object]] = {
            "ok": False,
            "exit_code": None,
            "timed_out": False,
            "duration_seconds": 0.0,
            "expected": len(static["theorem_names"]),  # type: ignore[arg-type]
            "parsed": 0,
            "missing": list(static["theorem_names"]),  # type: ignore[arg-type]
            "parse_errors": ["skipped: lake build Problems failed"],
            "lean_file": AUDIT_LEAN_REL.as_posix(),
            "output_file": None,
            "axioms": {},
            "raw_axioms": {},
            "skipped": True,
        }
        print("\n== Axiom audit ==\nSKIPPED: lake build Problems failed", flush=True)
    else:
        audit = run_axiom_audit(
            repo_root,
            list(static["theorem_names"]),  # type: ignore[arg-type]
            args.audit_timeout,
            bool(args.quiet),
        )

    audit_json = build_audit_json(static, build, audit, sources, scanned_count)

    # Deterministic JSON: sorted keys, fixed indentation, trailing newline.
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps(audit_json, indent=2, ensure_ascii=False, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print_summary(audit_json)
    print(f"wrote {out_path.relative_to(repo_root) if out_path.is_relative_to(repo_root) else out_path}", flush=True)

    return 0 if audit_json["summary"]["all_ok"] else 1  # type: ignore[index]


if __name__ == "__main__":
    sys.exit(main())
