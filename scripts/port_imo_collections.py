#!/usr/bin/env python3
"""Reproduce and verify the IMO-Collections port of the 80 extra IMO proofs.

Background
----------
``data/lean_sources.json`` records 404 proof files.  Of these, 324 were ported
from ``dwrensha/compfiles`` by ``scripts/collect_lean.py``.  The remaining 80
problems were missing there and were bulk-ported from the dataset author's
private companion repository ``vuhung16au/fpt-deekseek`` (path
``maths/IMO-Collections/lean4``), pinned at commit
``f20261750f660e80531de75f211f588a4eba8547``.

This script is the single source of truth for that second port.  For every
selected problem id it reproduces, from the pinned upstream file, both:

* the canonical proof file ``problems/YYYY/pN.lean`` -- a provenance header
  followed by the upstream body with:

  - namespaces renamed ``IMO<Y>P<N>`` -> ``Imo<Y>P<N>``;
  - ``public theorem main`` renamed to ``public theorem imo_<Y>_p<N>``;
  - a doc reference ``Imo<Y>P<N>.main`` -> ``Imo<Y>P<N>.imo_<Y>_p<N>``
    (currently needed for IMO 2000 P6);
  - for IMO 2006 P6 only, the Lean 4.37.1 portability edits described in
    ``apply_2006_p6_patches``: three ``rw [subdivPt]`` lines followed by
    ``have hv0`` become ``simp only [subdivPt]``, and ``subdivPt_hdir`` gets
    an explicit ``{m : ℕ}`` binder (the lakefile sets ``autoImplicit=false``);

* the matching provenance entry for ``data/lean_sources.json`` (source path,
  pinned URL, sha256 of the raw upstream bytes, theorem names, local-patch
  notes and ``origin``).

The 2006 P6 edits are the only changes to upstream proof text other than the
identifier/provenance renames; every other byte of the 80 upstream files is
carried over unchanged (verified byte-for-byte with ``--check``).

Usage
-----
    python3 scripts/port_imo_collections.py                    # same as --check
    python3 scripts/port_imo_collections.py --check            # read-only verify
    python3 scripts/port_imo_collections.py --apply            # write proof files
    python3 scripts/port_imo_collections.py --apply --update-sources
    python3 scripts/port_imo_collections.py --print-entries    # generated entries
    python3 scripts/port_imo_collections.py --ids 2006/p6 --check
    python3 scripts/port_imo_collections.py --fetch            # checkout recipe

The default source checkout is
``.cache/upstream/fpt-deekseek/maths/IMO-Collections/lean4`` under the
repository root.  ``--source-dir`` (or the ``IMO_COLLECTIONS_SOURCE_DIR``
environment variable, with ``--source-dir`` taking precedence) overrides it;
the pinned commit must already be checked out.  No network access is used.
``--root`` points all dataset paths at a different copy of the repository,
which is useful for testing ``--apply`` without touching the real files.

Read-only modes (the default, ``--check`` and ``--print-entries``) never write
anything.  ``--apply`` is the only mode that writes, and only to
``problems/YYYY/pN.lean`` (plus ``data/lean_sources.json`` when
``--update-sources`` is given).  ``--fetch`` never writes either; if the
source checkout is missing it prints a sparse-checkout / ``gh api`` recipe.

``--update-sources`` merges only the selected problem ids into ``entries``;
all other entries, the entry ordering (when already sorted, as in the current
file), every top-level key and the ``summary``/``upstream``/``build_shim``/
``additional_sources`` blocks are preserved untouched.  Use
``scripts/collect_lean.py`` or ``scripts/build_manifest.py`` to recompute those
aggregates.

Problem selection
-----------------
Without ``--ids`` the script uses every entry whose ``origin`` equals
``vuhung16au/fpt-deekseek/IMO-Collections`` (the current 80 files), plus any
canonical proof file that carries this port's provenance header (so an entry
accidentally dropped from the index is still detected and reported as
missing).  If neither exists it falls back to every source file not already
present in ``entries`` (e.g. the 80 files missing after a compfiles-only
rebuild).  ``--ids`` accepts space/comma separated ``imo_YYYY_pN``,
``YYYY_pN``, ``YYYY/pN``, ``YYYY-pN`` or ``IMOYYYYPN`` spellings.

Exit codes: 0 = exact match / success, 1 = check found differences,
2 = usage or input error (missing checkout, malformed id, patch assertion...).
"""

from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import os
import re
import shlex
import sys
from pathlib import Path
from typing import Any, Iterable, Mapping, Optional, Sequence

# ---------------------------------------------------------------------------
# Pinned upstream snapshot
# ---------------------------------------------------------------------------

REPO_ROOT = Path(__file__).resolve().parent.parent

UPSTREAM_REPO = "vuhung16au/fpt-deekseek"
UPSTREAM_COMMIT = "f20261750f660e80531de75f211f588a4eba8547"
UPSTREAM_DIR = "maths/IMO-Collections/lean4"
UPSTREAM_URL = f"https://github.com/{UPSTREAM_REPO}"
ORIGIN = "vuhung16au/fpt-deekseek/IMO-Collections"
SOURCE_DIR_ENV = "IMO_COLLECTIONS_SOURCE_DIR"
PROVENANCE_MARKER = "Ported from vuhung16au/fpt-deekseek (IMO-Collections),"

LEAN_SOURCES_REL = Path("data") / "lean_sources.json"
DEFAULT_SOURCE_DIR_REL = (
    Path(".cache") / "upstream" / "fpt-deekseek" / UPSTREAM_DIR
)

IMO_2006_P6 = "imo_2006_p6"
PROBLEM_ID_RE = re.compile(r"^imo_(?P<year>\d{4})_p(?P<number>\d+)$")

# IMO 2006 P6 portability edits for this repository's Lean 4.37.1 toolchain.
# (a) Three `rw [subdivPt]` sites unfold a `let`-bound `subdivPt` and are
#     immediately followed by `have hv0 ...`; `rw` cannot rewrite under those
#     let binders on this toolchain, while `simp only [subdivPt]` can.
# (b) `subdivPt_hdir` uses an implicit `m` that `autoImplicit=false` rejects.
P6_HDIR_BINDER_OLD = (
    "private lemma subdivPt_hdir {n : ℕ} {V : Fin (n + 1) → Plane}"
)
P6_HDIR_BINDER_NEW = (
    "private lemma subdivPt_hdir {n : ℕ} {m : ℕ} {V : Fin (n + 1) → Plane}"
)
P6_RW_SITE_COUNT = 3
P6_REWRITE = "rw [subdivPt]"
P6_REPLACEMENT = "simp only [subdivPt]"

P6_2006_EXTRA_PATCHES = (
    "Lean 4.37.1 build adaptation: at 3 sites `rw [subdivPt]` -> "
    "`simp only [subdivPt]` (let-binders block rw)",
    "Explicit `{m : ℕ}` binder added to `subdivPt_hdir` (lakefile sets "
    "autoImplicit=false)",
)

# How much mismatch detail --check prints unless --verbose is given.
MAX_DIFF_FILES = 5
MAX_DIFF_LINES = 12
MAX_ENTRY_REPORTS = 20


class PortError(RuntimeError):
    """A configuration, input or reproducibility error (exit code 2)."""


# ---------------------------------------------------------------------------
# Problem ids and names
# ---------------------------------------------------------------------------


def problem_id(year: str, number: int) -> str:
    """Return the canonical problem id for a year and problem number."""

    return f"imo_{year}_p{number}"


def parse_problem_id(pid: str) -> tuple[str, int]:
    """Split ``imo_YYYY_pN`` into ``(YYYY, N)``; reject anything else."""

    match = PROBLEM_ID_RE.fullmatch(pid)
    if match is None:
        raise PortError(f"not a canonical problem id: {pid!r}")
    return match.group("year"), int(match.group("number"))


def normalize_problem_spec(spec: str) -> str:
    """Normalize one user-supplied id spelling to ``imo_YYYY_pN``.

    Accepted forms: ``imo_1959_p4``, ``1959_p4``, ``1959/p4``, ``1959-p4``,
    ``IMO1959P4`` and ``Imo1959P4``.
    """

    text = spec.strip()
    patterns = (
        r"imo_(\d{4})_p(\d+)",
        r"(\d{4})[_-]p(\d+)",
        r"(\d{4})/p(\d+)",
        r"(?:IMO|Imo)(\d{4})P(\d+)",
    )
    for pattern in patterns:
        match = re.fullmatch(pattern, text)
        if match is not None:
            return problem_id(match.group(1), int(match.group(2)))
    raise PortError(
        f"unrecognized problem id {spec!r}; expected e.g. imo_1959_p4 or 1959/p4"
    )


def normalize_problem_specs(values: Iterable[str]) -> list[str]:
    """Normalize ``--ids`` tokens (space- or comma-separated) to sorted ids."""

    specs: list[str] = []
    for value in values:
        specs.extend(part for part in value.split(",") if part.strip())
    if not specs:
        raise PortError("--ids was given but no problem ids were supplied")
    return sorted({normalize_problem_spec(spec) for spec in specs})


def upstream_identifiers(pid: str) -> tuple[str, str, str]:
    """Return ``(old_namespace, new_namespace, new_theorem_name)`` for ``pid``."""

    year, number = parse_problem_id(pid)
    return f"IMO{year}P{number}", f"Imo{year}P{number}", f"imo_{year}_p{number}"


def upstream_source_relpath(pid: str) -> str:
    """Return the upstream path, relative to the repository root, of ``pid``."""

    year, number = parse_problem_id(pid)
    return f"{UPSTREAM_DIR}/IMO{year}/P{number}.lean"


def canonical_lean_path(pid: str) -> str:
    """Return the repository-relative canonical proof path of ``pid``."""

    year, number = parse_problem_id(pid)
    return f"problems/{year}/p{number}.lean"


def source_file(pid: str, source_dir: Path) -> Path:
    """Return the pinned upstream file for ``pid`` under ``source_dir``."""

    year, number = parse_problem_id(pid)
    return source_dir / f"IMO{year}" / f"P{number}.lean"


# ---------------------------------------------------------------------------
# Proof-file rendering
# ---------------------------------------------------------------------------


def provenance_header(pid: str) -> str:
    """Return the exact provenance comment block placed before the module.

    The block already ends in a newline; callers insert one blank line after it
    before the upstream body (see ``transform_source``).
    """

    year, number = parse_problem_id(pid)
    old_ns, new_ns, theorem = upstream_identifiers(pid)
    return (
        "/-\n"
        f"{PROVENANCE_MARKER}\n"
        f"`{UPSTREAM_DIR}/IMO{year}/P{number}.lean`, commit {UPSTREAM_COMMIT}.\n"
        "IMO-Collections is the dataset author's private companion formalization\n"
        "project; used here with the author's permission under the dataset's\n"
        "Apache-2.0 license.\n"
        "\n"
        f"Local edits: namespace `{old_ns}` -> `{new_ns}`; `public theorem main`\n"
        f"-> `public theorem {theorem}`; this provenance header added.\n"
        "-/\n"
    )


def apply_2006_p6_patches(text: str) -> str:
    """Apply the two narrowly-scoped Lean 4.37.1 edits to IMO 2006 P6.

    The result must be byte-identical to the canonical ``problems/2006/p6.lean``
    body.  Assertions on the number of matches make an unexpected upstream
    change fail loudly instead of being silently half-patched.
    """

    if text.count(P6_HDIR_BINDER_OLD) != 1:
        raise PortError(
            "IMO 2006 P6: expected exactly one `subdivPt_hdir` declaration "
            f"(found {text.count(P6_HDIR_BINDER_OLD)})"
        )
    text = text.replace(P6_HDIR_BINDER_OLD, P6_HDIR_BINDER_NEW, 1)

    lines = text.splitlines(keepends=True)
    patched: list[str] = []
    rewritten = 0
    for index, line in enumerate(lines):
        following = lines[index + 1].lstrip() if index + 1 < len(lines) else ""
        if line.strip() == P6_REWRITE and following.startswith("have hv0"):
            patched.append(line.replace(P6_REWRITE, P6_REPLACEMENT))
            rewritten += 1
        else:
            patched.append(line)
    if rewritten != P6_RW_SITE_COUNT:
        raise PortError(
            "IMO 2006 P6: expected to rewrite "
            f"{P6_RW_SITE_COUNT} `{P6_REWRITE}` sites followed by `have hv0` "
            f"(found {rewritten})"
        )
    return "".join(patched)


def transform_source(pid: str, source_text: str) -> str:
    """Return the full canonical proof file text for ``pid``.

    ``source_text`` is the decoded raw upstream file.  The transformation is
    purely textual and deterministic; it never touches the network.
    """

    old_ns, new_ns, theorem = upstream_identifiers(pid)

    # 1. Rename the namespace token everywhere (declaration, closing `end`, and
    #    any comment such as "Proof of `IMO2000P6.main`").  Word-boundary
    #    guards keep e.g. `IMO1959P4Extra` untouched.
    text, namespace_hits = re.subn(
        rf"(?<![A-Za-z0-9_']){re.escape(old_ns)}(?![A-Za-z0-9_'])",
        new_ns,
        source_text,
    )
    if namespace_hits < 2:
        raise PortError(
            f"{pid}: expected at least a `namespace {old_ns}` and `end {old_ns}` "
            f"(found {namespace_hits} occurrences)"
        )

    # 2. Rename the public theorem `main`.  Every source has exactly one.
    declaration = "public theorem main"
    if text.count(declaration) != 1:
        raise PortError(
            f"{pid}: expected exactly one `{declaration}` "
            f"(found {text.count(declaration)})"
        )
    text = text.replace(declaration, f"public theorem {theorem}", 1)

    # 3. Update doc references to the renamed theorem.  The upstream namespace
    #    has already been renamed above, so both `IMO<Y>P<N>.main` and
    #    `Imo<Y>P<N>.main` now appear as `<new_ns>.main`.
    text = text.replace(f"{new_ns}.main", f"{new_ns}.{theorem}")

    # 4. Only IMO 2006 P6 needs toolchain adaptations.
    if pid == IMO_2006_P6:
        text = apply_2006_p6_patches(text)

    # 5. Prepend the provenance header and the blank line before `module`.
    return provenance_header(pid) + "\n" + text


# ---------------------------------------------------------------------------
# Provenance entries
# ---------------------------------------------------------------------------


def build_entry(pid: str, source_bytes: bytes) -> dict[str, Any]:
    """Return the exact ``data/lean_sources.json`` entry for ``pid``."""

    old_ns, new_ns, theorem = upstream_identifiers(pid)
    source_path = upstream_source_relpath(pid)
    patches = [
        f"Renamed namespace {old_ns} -> {new_ns} and theorem main -> {theorem}"
    ]
    if pid == IMO_2006_P6:
        patches.extend(P6_2006_EXTRA_PATCHES)

    return {
        "lean_path": canonical_lean_path(pid),
        "source_path": source_path,
        "source_url": (
            f"{UPSTREAM_URL}/blob/{UPSTREAM_COMMIT}/{source_path}"
        ),
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "tags": [],
        "topic": None,
        "upstream_origins": [],
        "upstream_theorem_names": [f"{old_ns}.main"],
        "theorem_names": [f"{new_ns}.{theorem}"],
        "local_patches": patches,
        "also_in_mathlib_archive": False,
        "origin": ORIGIN,
    }


def describe_entry_diff(expected: Mapping[str, Any], actual: Any) -> str:
    """Describe field-level differences between a recomputed and recorded entry."""

    if not isinstance(actual, dict):
        return f"entry is not an object (got {type(actual).__name__})"
    parts: list[str] = []
    for key in expected:
        if key not in actual:
            parts.append(f"missing key {key!r}")
        elif actual[key] != expected[key]:
            parts.append(
                f"{key}: expected {_short_repr(expected[key])} "
                f"!= recorded {_short_repr(actual[key])}"
            )
    for key in actual:
        if key not in expected:
            parts.append(f"unexpected key {key!r}")
    return "; ".join(parts) if parts else "entries differ"


def _short_repr(value: Any, limit: int = 180) -> str:
    text = repr(value)
    if len(text) <= limit:
        return text
    return text[: limit - 3] + "..."


# ---------------------------------------------------------------------------
# Loading inputs and selecting problem ids
# ---------------------------------------------------------------------------


def load_lean_sources(path: Path) -> dict[str, Any]:
    """Load and minimally validate ``data/lean_sources.json``."""

    if not path.is_file():
        raise PortError(f"provenance index not found: {path}")
    try:
        document = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise PortError(f"cannot read {path}: {exc}") from exc
    if not isinstance(document, dict):
        raise PortError(f"{path}: top-level JSON value must be an object")
    entries = document.get("entries")
    if not isinstance(entries, dict):
        raise PortError(f"{path}: missing or non-object `entries` mapping")
    return document


def _header_problem_ids(root: Path) -> set[str]:
    """Return ids of canonical files carrying this port's provenance header."""

    found: set[str] = set()
    problems_dir = root / "problems"
    if not problems_dir.is_dir():
        return found
    for path in sorted(problems_dir.glob("*/p*.lean")):
        year_match = re.fullmatch(r"(\d{4})", path.parent.name)
        number_match = re.fullmatch(r"p(\d+)\.lean", path.name)
        if year_match is None or number_match is None or not path.is_file():
            continue
        try:
            with path.open("r", encoding="utf-8", errors="replace") as handle:
                head = handle.read(1024)
        except OSError:
            continue
        if PROVENANCE_MARKER in head:
            found.add(
                problem_id(year_match.group(1), int(number_match.group(1)))
            )
    return found


def discover_problem_ids(
    entries: Mapping[str, Any], source_dir: Path, root: Path
) -> list[str]:
    """Return the default set of ported problem ids, robustly and offline.

    Primary source of truth: entries tagged with our ``origin``, unioned with
    any canonical proof file that carries our provenance header (this catches
    an origin entry accidentally dropped from the index).  If neither exists
    (for example after a compfiles-only rebuild), fall back to every upstream
    source file whose id is not already present in ``entries``.
    """

    origin_ids = sorted(
        pid
        for pid, entry in entries.items()
        if isinstance(entry, dict) and entry.get("origin") == ORIGIN
    )
    header_ids = _header_problem_ids(root)
    if origin_ids or header_ids:
        return sorted(set(origin_ids) | header_ids)

    fallback: list[str] = []
    if source_dir.is_dir():
        for year_dir in sorted(source_dir.iterdir()):
            year_match = re.fullmatch(r"IMO(\d{4})", year_dir.name)
            if year_match is None or not year_dir.is_dir():
                continue
            for path in sorted(year_dir.glob("P*.lean")):
                number_match = re.fullmatch(r"P(\d+)\.lean", path.name)
                if number_match is None or not path.is_file():
                    continue
                pid = problem_id(year_match.group(1), int(number_match.group(1)))
                if pid not in entries:
                    fallback.append(pid)
    if fallback:
        print(
            "note: no entries with origin="
            f"{ORIGIN!r} found; deriving {len(fallback)} id(s) from "
            f"{source_dir} (source files missing from entries)",
            file=sys.stderr,
        )
        return sorted(set(fallback))

    raise PortError(
        "could not determine any IMO-Collections problem ids: "
        f"no entries have origin={ORIGIN!r} and no matching source files were "
        f"found under {source_dir}; pass --ids or --source-dir"
    )


def resolve_root(raw: Optional[str]) -> Path:
    """Resolve ``--root`` (default: the repository containing this script)."""

    if raw is None:
        return REPO_ROOT
    return Path(raw).expanduser().resolve()


def resolve_source_dir(args: argparse.Namespace, root: Path) -> Path:
    """Resolve the pinned checkout path: flag > env var > default under root."""

    raw: Optional[str] = args.source_dir
    if raw is None:
        env_value = os.environ.get(SOURCE_DIR_ENV, "").strip()
        if env_value:
            raw = env_value
    if raw is None:
        return (root / DEFAULT_SOURCE_DIR_REL).resolve()
    path = Path(raw).expanduser()
    if not path.is_absolute():
        path = Path.cwd() / path
    return path.resolve()


def read_source(pid: str, source_dir: Path) -> bytes:
    """Read the raw pinned upstream bytes for ``pid``."""

    path = source_file(pid, source_dir)
    try:
        return path.read_bytes()
    except OSError as exc:
        raise PortError(f"cannot read upstream source {path}: {exc}") from exc


def decode_source(pid: str, raw: bytes) -> str:
    """Decode upstream bytes as strict UTF-8 text."""

    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise PortError(f"{pid}: upstream source is not valid UTF-8: {exc}") from exc


def ensure_sources_present(
    ids: Sequence[str], source_dir: Path, fetch: bool
) -> None:
    """Fail cleanly when pinned source files are missing (optionally with recipe)."""

    missing = [
        f"IMO{parse_problem_id(pid)[0]}/P{parse_problem_id(pid)[1]}.lean"
        for pid in ids
        if not source_file(pid, source_dir).is_file()
    ]
    if not missing:
        return
    if fetch:
        print(fetch_instructions(source_dir))
    shown = ", ".join(missing[:3])
    if len(missing) > 3:
        shown += f", ... (+{len(missing) - 3} more)"
    raise PortError(
        f"missing {len(missing)} pinned IMO-Collections source file(s) under "
        f"{source_dir}: {shown}; pass --source-dir DIR "
        "(or --fetch for checkout instructions)"
    )


def fetch_instructions(source_dir: Path) -> str:
    """Return a ready-to-run recipe for the pinned sparse checkout (read-only mode)."""

    clone_url = f"https://github.com/{UPSTREAM_REPO}.git"
    checkout = shlex.quote(str(source_dir))
    return "\n".join(
        [
            f"Pinned IMO-Collections source checkout not found at: {source_dir}",
            "",
            "Fetch the private upstream repository with a sparse checkout at the",
            "pinned commit (requires access to vuhung16au/fpt-deekseek):",
            f"  git clone --filter=blob:none --no-checkout {clone_url} {checkout}",
            f"  git -C {checkout} sparse-checkout init --cone",
            f"  git -C {checkout} sparse-checkout set {UPSTREAM_DIR}",
            f"  git -C {checkout} checkout {UPSTREAM_COMMIT}",
            "",
            "Or fetch individual blobs through an authenticated GitHub CLI, e.g.:",
            f"  gh api 'repos/{UPSTREAM_REPO}/contents/{UPSTREAM_DIR}/IMO1959/P4.lean"
            f"?ref={UPSTREAM_COMMIT}' --jq .content | base64 --decode",
            "",
            "Then rerun this script, or pass --source-dir pointing at the checkout.",
        ]
    )


# ---------------------------------------------------------------------------
# Diff helpers
# ---------------------------------------------------------------------------


def _unified_diff_snippet(
    expected: str, actual: str, label: str, max_lines: Optional[int]
) -> str:
    """Return a compact unified diff of recomputed vs recorded proof text."""

    diff_lines = list(
        difflib.unified_diff(
            expected.splitlines(keepends=True),
            actual.splitlines(keepends=True),
            fromfile=f"recomputed/{label}",
            tofile=label,
            n=1,
        )
    )
    if not diff_lines:
        return (
            f"{label}: contents differ only in bytes not visible line-by-line "
            f"(recomputed {len(expected)} chars, recorded {len(actual)} chars)"
        )
    if max_lines is not None and len(diff_lines) > max_lines:
        omitted = len(diff_lines) - max_lines
        diff_lines = diff_lines[:max_lines] + [
            f"... ({omitted} more diff line(s) omitted; use --verbose)\n"
        ]
    return "".join(diff_lines).rstrip("\n")


def _atomic_write(path: Path, data: bytes) -> None:
    """Write ``data`` to ``path`` via a sibling temp file and ``os.replace``."""

    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(f".{path.name}.port-tmp")
    try:
        temp.write_bytes(data)
        os.replace(temp, path)
    finally:
        try:
            if temp.exists():
                temp.unlink()
        except OSError:
            pass


# ---------------------------------------------------------------------------
# Modes
# ---------------------------------------------------------------------------


def run_check(
    ids: Sequence[str],
    entries: Mapping[str, Any],
    root: Path,
    source_dir: Path,
    verbose: bool,
) -> int:
    """Verify canonical proof files and provenance entries; never writes."""

    file_mismatches: list[tuple[str, str, str]] = []  # (pid, relpath, recomputed)
    entry_problems: list[str] = []
    errors: list[str] = []

    for pid in ids:
        try:
            raw = read_source(pid, source_dir)
            source_text = decode_source(pid, raw)
            expected_text = transform_source(pid, source_text)
            expected_entry = build_entry(pid, raw)
        except PortError as exc:
            errors.append(str(exc))
            continue

        lean_rel = canonical_lean_path(pid)
        lean_path = root / lean_rel
        if not lean_path.is_file():
            errors.append(f"{pid}: canonical proof file is missing: {lean_rel}")
        else:
            try:
                actual_bytes = lean_path.read_bytes()
            except OSError as exc:
                errors.append(f"{pid}: cannot read {lean_rel}: {exc}")
            else:
                if actual_bytes != expected_text.encode("utf-8"):
                    file_mismatches.append((pid, lean_rel, expected_text))

        recorded_entry = entries.get(pid)
        if recorded_entry is None:
            entry_problems.append(
                f"{pid}: missing from {LEAN_SOURCES_REL.as_posix()}"
            )
        elif recorded_entry != expected_entry:
            entry_problems.append(
                f"{pid}: {describe_entry_diff(expected_entry, recorded_entry)}"
            )

    if file_mismatches:
        print(f"Proof file mismatches ({len(file_mismatches)}):")
        shown = file_mismatches if verbose else file_mismatches[:MAX_DIFF_FILES]
        for _pid, lean_rel, expected_text in shown:
            actual_text = (root / lean_rel).read_text(
                encoding="utf-8", errors="replace"
            )
            print(f"--- {lean_rel}")
            print(
                _unified_diff_snippet(
                    expected_text,
                    actual_text,
                    lean_rel,
                    None if verbose else MAX_DIFF_LINES,
                )
            )
        if len(file_mismatches) > len(shown):
            print(
                f"... {len(file_mismatches) - len(shown)} more mismatching "
                "file(s) omitted; rerun with --verbose for all diffs"
            )

    if entry_problems:
        print(f"Provenance entry mismatches ({len(entry_problems)}):")
        limit = len(entry_problems) if verbose else MAX_ENTRY_REPORTS
        for message in entry_problems[:limit]:
            print(f"  {message}")
        if len(entry_problems) > limit:
            print(f"  ... {len(entry_problems) - limit} more (use --verbose)")

    if errors:
        print(f"Errors ({len(errors)}):")
        for message in errors[:MAX_ENTRY_REPORTS]:
            print(f"  {message}")
        if len(errors) > MAX_ENTRY_REPORTS:
            print(f"  ... {len(errors) - MAX_ENTRY_REPORTS} more")

    failed = bool(file_mismatches or entry_problems or errors)
    if failed:
        print(
            "FAILED: "
            f"{len(file_mismatches)} proof file mismatch(es), "
            f"{len(entry_problems)} provenance entry mismatch(es), "
            f"{len(errors)} error(s); checked {len(ids)} problem(s)."
        )
        return 1

    print(
        f"OK: {len(ids)} IMO-Collections proof file(s) and provenance entry(ies) "
        "match the pinned upstream snapshot byte-for-byte."
    )
    return 0


def run_print_entries(ids: Sequence[str], source_dir: Path) -> int:
    """Print generated provenance entries as a JSON object; never writes."""

    generated: dict[str, Any] = {}
    for pid in ids:
        raw = read_source(pid, source_dir)
        generated[pid] = build_entry(pid, raw)
    print(json.dumps(generated, indent=2, ensure_ascii=False))
    return 0


def run_apply(
    ids: Sequence[str],
    document: dict[str, Any],
    root: Path,
    source_dir: Path,
    data_path: Path,
    update_sources: bool,
    verbose: bool,
) -> int:
    """Write transformed proofs (and optionally merge provenance entries).

    All inputs are transformed and validated in memory before the first write,
    so a failed patch assertion or unreadable source cannot leave a half-done
    tree.
    """

    planned: list[tuple[str, str, str, dict[str, Any]]] = []
    for pid in ids:
        raw = read_source(pid, source_dir)
        expected_text = transform_source(pid, decode_source(pid, raw))
        planned.append(
            (pid, canonical_lean_path(pid), expected_text, build_entry(pid, raw))
        )

    written: list[str] = []
    unchanged = 0
    for _pid, lean_rel, expected_text, _entry in planned:
        path = root / lean_rel
        expected_bytes = expected_text.encode("utf-8")
        if path.is_file():
            try:
                current_bytes = path.read_bytes()
            except OSError:
                current_bytes = None
        else:
            current_bytes = None
        if current_bytes == expected_bytes:
            unchanged += 1
            continue
        _atomic_write(path, expected_bytes)
        written.append(lean_rel)

    if written and verbose:
        for lean_rel in written:
            print(f"wrote {lean_rel}")
    print(
        f"proof files: wrote {len(written)}, already up to date {unchanged} "
        f"(selected {len(ids)})"
    )

    existing_entries = document["entries"]
    generated = {pid: entry for pid, _rel, _text, entry in planned}
    if not update_sources:
        stale = [
            pid for pid in ids if existing_entries.get(pid) != generated[pid]
        ]
        if stale:
            print(
                f"note: {len(stale)} provenance entry(ies) in "
                f"{LEAN_SOURCES_REL.as_posix()} are missing or stale; pass "
                "--update-sources to merge the generated entries"
            )
        return 0

    merged = dict(existing_entries)
    added = [pid for pid in ids if pid not in existing_entries]
    changed = [
        pid
        for pid in ids
        if pid in existing_entries and existing_entries[pid] != generated[pid]
    ]
    merged.update(generated)
    # Keep the canonical sorted key order when the file already uses it;
    # otherwise preserve existing order and append new ids at the end.
    if list(existing_entries) == sorted(existing_entries):
        merged = dict(sorted(merged.items()))
    new_document = dict(document)
    new_document["entries"] = merged

    rendered = json.dumps(new_document, indent=2, ensure_ascii=False) + "\n"
    new_bytes = rendered.encode("utf-8")
    try:
        old_bytes = data_path.read_bytes()
    except OSError:
        old_bytes = None
    if old_bytes == new_bytes:
        print(
            f"{LEAN_SOURCES_REL.as_posix()}: already up to date "
            f"(no entries added or changed; {len(ids)} selected)"
        )
    else:
        _atomic_write(data_path, new_bytes)
        print(
            f"{LEAN_SOURCES_REL.as_posix()}: added {len(added)}, changed "
            f"{len(changed)}, unchanged {len(ids) - len(added) - len(changed)}; "
            "all other entries and summary fields preserved"
        )
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=(
            "Verify or reproduce the IMO-Collections port of the 80 IMO Lean 4 "
            "proofs not sourced from compfiles.  Read-only by default."
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=(
            "Examples:\n"
            "  python3 scripts/port_imo_collections.py --check\n"
            "  python3 scripts/port_imo_collections.py --apply\n"
            "  python3 scripts/port_imo_collections.py --apply --update-sources\n"
            "  python3 scripts/port_imo_collections.py --ids 2006/p6 --check\n"
            "  python3 scripts/port_imo_collections.py --print-entries\n"
        ),
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--check",
        dest="mode",
        action="store_const",
        const="check",
        help=(
            "recompute all proof files and provenance entries and compare them "
            "with the working tree; write nothing (default)"
        ),
    )
    mode.add_argument(
        "--apply",
        "--write",
        dest="mode",
        action="store_const",
        const="apply",
        help="write the transformed proof files (and entries with --update-sources)",
    )
    mode.add_argument(
        "--print-entries",
        dest="mode",
        action="store_const",
        const="print-entries",
        help="print the generated provenance entries as JSON and exit",
    )
    parser.set_defaults(mode="check")

    parser.add_argument(
        "--root",
        metavar="DIR",
        default=None,
        help=(
            "repository root to operate on (default: the repository containing "
            "this script); --source-dir still overrides the checkout path"
        ),
    )
    parser.add_argument(
        "--source-dir",
        metavar="DIR",
        default=None,
        help=(
            "pinned IMO-Collections checkout (default: "
            f"$ROOT/.cache/upstream/fpt-deekseek/{UPSTREAM_DIR}; the "
            f"{SOURCE_DIR_ENV} env var is also honoured)"
        ),
    )
    parser.add_argument(
        "--ids",
        metavar="ID",
        nargs="+",
        action="extend",
        default=None,
        help=(
            "explicit problem ids, space- or comma-separated (default: entries "
            f"with origin={ORIGIN!r})"
        ),
    )
    parser.add_argument(
        "--update-sources",
        action="store_true",
        help=(
            "with --apply/--write, merge generated entries into "
            f"{LEAN_SOURCES_REL.as_posix()} (preserves all other entries and "
            "summary fields)"
        ),
    )
    parser.add_argument(
        "--fetch",
        action="store_true",
        help=(
            "if pinned source files are missing, print sparse-checkout / gh api "
            "instructions instead of only failing (never writes, never uses "
            "the network)"
        ),
    )
    parser.add_argument(
        "--verbose",
        "-v",
        action="store_true",
        help="show full diffs and list every written file",
    )
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)

    if args.update_sources and args.mode != "apply":
        parser.error("--update-sources requires --apply (or --write)")

    root = resolve_root(args.root)
    source_dir = resolve_source_dir(args, root)
    data_path = root / LEAN_SOURCES_REL

    try:
        document = load_lean_sources(data_path)
        entries = document["entries"]
        if args.ids is not None:
            ids = normalize_problem_specs(args.ids)
        else:
            ids = discover_problem_ids(entries, source_dir, root)
        ensure_sources_present(ids, source_dir, fetch=args.fetch)

        if args.mode == "check":
            return run_check(ids, entries, root, source_dir, verbose=args.verbose)
        if args.mode == "print-entries":
            return run_print_entries(ids, source_dir)
        return run_apply(
            ids,
            document,
            root,
            source_dir,
            data_path,
            update_sources=args.update_sources,
            verbose=args.verbose,
        )
    except PortError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
