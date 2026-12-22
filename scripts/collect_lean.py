"""Harvest sorry-free Lean 4 IMO proofs from dwrensha/compfiles and port them.

Source
------
`dwrensha/compfiles` (Apache-2.0) contains complete, sorry-free Lean 4
formalizations of 324 IMO problems, pinned here to a fixed commit.  Every
`Compfiles/ImoYYYYP#.lean` file is rewritten into a standalone proof file at
`problems/YYYY/p#.lean` with a small, purely syntactic set of edits:

* the `ProblemExtraction` import, `problem_file { ... }` metadata block and
  `snip begin` / `snip end` markers are removed;
* `problem` declarations become ordinary `theorem`s;
* `determine` declarations become ordinary `abbrev`s;
* theorem identifiers with upstream typos (two files) are normalized;
* a provenance comment is inserted after the original copyright header.

The original copyright/licence headers and the mathematical content are left
untouched.

Because Lean module names cannot start with a digit (`problems/2024/p1.lean`
cannot be a module), the script also generates the thin build shim that lets
`lake build Problems` check the whole corpus:

* `problems/Problems/Y####` -> symlink to `problems/####`;
* `problems/Problems.lean` -> imports every `Problems.Y####.p#` module.

Usage
-----
    python3 scripts/collect_lean.py            # harvest + write files + shim
    python3 scripts/collect_lean.py --check    # dry run, no writes
    python3 scripts/collect_lean.py --refresh  # re-fetch pinned upstream commit
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import CACHE_DIR, DATA_DIR, IMO_YEARS, PROBLEMS_DIR, problem_count

COMPFILES_URL = "https://github.com/dwrensha/compfiles.git"
COMPFILES_COMMIT = "9e1839b53139e6af90d2113e9c9ddb1eb0ab34c0"
COMPFILES_DIR = CACHE_DIR / "compfiles"
LEAN_SOURCES_PATH = DATA_DIR / "lean_sources.json"
SCHEMA_VERSION = "1.0.0"

# Upstream compfiles commits contain two misnamed `problem` declarations.
# `Imo2022P3.lean` declares `imo2023_p3` and `Imo2023P2.lean` declares
# `imo2023_p1`.  We rename just the declaration identifier so that every proof
# file exposes identifiers matching its own year/problem number.  No proof
# body or statement is changed.
THEOREM_RENAMES: Dict[str, Dict[str, str]] = {
    "Imo2022P3": {"imo2023_p3": "imo2022_p3"},
    "Imo2023P2": {"imo2023_p1": "imo2023_p2"},
}

# `mathlib4/Archive/Imo/ImoYYYYQ#.lean` proofs at mathlib v4.37.1 (55 files).
# All of them are also contained in compfiles at the pinned commit, but a few
# do not carry a `solutionImportedFrom` URL, so derive the overlap from this
# list rather than from that metadata.  A local checkout of mathlib is used
# to cross-check the list when available.
MATHLIB_ARCHIVE_IMO_IDS = frozenset({
    "imo_1959_p1", "imo_1959_p2", "imo_1960_p1", "imo_1960_p2", "imo_1961_p3",
    "imo_1962_p1", "imo_1962_p4", "imo_1963_p5", "imo_1964_p1", "imo_1969_p1",
    "imo_1972_p5", "imo_1975_p1", "imo_1977_p6", "imo_1981_p3", "imo_1982_p1",
    "imo_1982_p3", "imo_1985_p2", "imo_1986_p5", "imo_1987_p1", "imo_1988_p6",
    "imo_1994_p1", "imo_1997_p3", "imo_1998_p2", "imo_2000_p2", "imo_2001_p2",
    "imo_2001_p3", "imo_2001_p4", "imo_2001_p5", "imo_2001_p6", "imo_2002_p3",
    "imo_2005_p3", "imo_2005_p4", "imo_2006_p3", "imo_2006_p5", "imo_2008_p2",
    "imo_2008_p3", "imo_2008_p4", "imo_2010_p5", "imo_2011_p3", "imo_2011_p5",
    "imo_2013_p1", "imo_2013_p5", "imo_2015_p6", "imo_2019_p1", "imo_2019_p2",
    "imo_2019_p4", "imo_2020_p2", "imo_2021_p1", "imo_2024_p1", "imo_2024_p2",
    "imo_2024_p3", "imo_2024_p5", "imo_2024_p6", "imo_2025_p3", "imo_2026_p5",
})

# A handful of upstream proofs rely on behaviour that did not reproduce in
# this repository's build.  Each entry is ``(old, new, note)`` and is applied
# to the ported text after the generic ProblemExtraction rewrite.  These are
# the only edits to the mathematical content of upstream proofs.
LOCAL_PORT_PATCHES: Dict[str, List[Tuple[str, str, str]]] = {
    "Imo1965P4": [
        (
            "          · have count_eq : Multiset.count 2 (S.erase 0) = (S.erase 0).card := Multiset.count_eq_card.mpr (by grind)\n"
            "            simp [hy, count_eq]\n"
            "            grind +suggestions",
            "          · have count_eq : Multiset.count 2 (S.erase 0) = (S.erase 0).card := Multiset.count_eq_card.mpr (by grind)\n"
            "            have hcard3 : (S.erase 0).card = 3 := by\n"
            "              have h0 : (0 : ℝ) ∈ S := by simpa [hx_eq_zero] using hx\n"
            "              have := Multiset.card_erase_add_one h0\n"
            "              omega\n"
            "            simp [hy, count_eq, hcard3]",
            "Replace `grind +suggestions` (which exceeds the default grind thresholds on this build) "
            "with the explicit missing fact `(S.erase 0).card = 3`; the rest of the proof is unchanged.",
        )
    ],
}

TAG_TO_TOPIC = {
    "Algebra": "algebra",
    "NumberTheory": "number_theory",
    "Geometry": "geometry",
    "Combinatorics": "combinatorics",
    "Inequality": "algebra",
}


# ---------------------------------------------------------------------------
# Lean source masking
# ---------------------------------------------------------------------------


def mask_lean(text: str) -> str:
    """Return a copy of ``text`` with comments and string literals blanked out.

    The result has the same length and preserves newlines, so positions and
    line structure map 1:1 back to the original source.  This lets us find
    declarations and commands without being fooled by prose in docstrings.
    Block comments nest, as in Lean.
    """

    out = list(text)
    n = len(text)
    i = 0
    while i < n:
        c = text[i]
        if c == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            out[i] = out[i + 1] = " "
            i += 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth += 1
                    out[i] = out[i + 1] = " "
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    out[i] = out[i + 1] = " "
                    i += 2
                else:
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
        elif c == "-" and i + 1 < n and text[i + 1] == "-":
            while i < n and text[i] != "\n":
                out[i] = " "
                i += 1
        elif c == '"':
            out[i] = " "
            i += 1
            while i < n:
                if text[i] == "\\":
                    out[i] = " "
                    i += 1
                    if i < n:
                        out[i] = " "
                        i += 1
                elif text[i] == '"':
                    out[i] = " "
                    i += 1
                    break
                else:
                    if text[i] != "\n":
                        out[i] = " "
                    i += 1
        elif c == "'" and i + 2 < n and (
            text[i + 2] == "'" or text[i + 1] == "\\"
        ):
            # Character literal such as 'a' or '\\n'.  Identifier primes such
            # as `h'` do not match the lookahead pattern.
            j = i + 1
            if j < n and text[j] == "\\":
                j += 1
            j += 1
            if j < n and text[j] == "'":
                for k in range(i, j + 1):
                    if text[k] != "\n":
                        out[k] = " "
                i = j + 1
            else:
                i += 1
        else:
            i += 1
    return "".join(out)


def _brace_end(text: str, open_index: int) -> int:
    """Given masked ``text`` and index of ``{``, return index just after its ``}``."""
    depth = 0
    i = open_index
    while i < len(text):
        ch = text[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i + 1
        i += 1
    raise ValueError("unbalanced braces in problem_file block")


def _find_problem_file_block(text: str) -> Optional[Tuple[int, int, str]]:
    """Locate the ``problem_file { ... }`` block.

    Returns ``(start, end, inner)`` where ``[start, end)`` is the span to remove
    (including the trailing newline) and ``inner`` is the raw metadata body.
    """

    masked = mask_lean(text)
    m = re.search(r"(?m)^[ \t]*problem_file\b[^\n{]*\{", masked)
    if m is None:
        return None
    open_index = masked.index("{", m.start())
    close = _brace_end(masked, open_index)
    inner = text[open_index + 1 : close - 1]
    end = close
    if end < len(text) and text[end] == "\n":
        end += 1
    return m.start(), end, inner


def parse_problem_file_block(inner: str) -> Dict[str, Any]:
    """Parse the small Lean structure literal inside ``problem_file { ... }``.

    Only the handful of fields compfiles uses are recognized (`tags`,
    `videos`, `problemImportedFrom`, `solutionImportedFrom`); unknown fields
    are ignored.
    """

    fields: Dict[str, Any] = {}
    keys = list(re.finditer(r"(?m)^\s*(\w+)\s*:=", inner))
    for idx, match in enumerate(keys):
        key = match.group(1)
        chunk_end = keys[idx + 1].start() if idx + 1 < len(keys) else len(inner)
        chunk = inner[match.end() : chunk_end].strip()
        if chunk.startswith("["):
            close = chunk.find("]")
            items = chunk[1:close] if close != -1 else chunk[1:]
            if key == "videos":
                fields[key] = re.findall(r'"([^"]*)"', items)
            else:
                fields[key] = re.findall(r"\.(\w+)", items)
        elif chunk.startswith('"'):
            value_match = re.match(r'"([^"]*)"', chunk, re.S)
            if value_match:
                fields[key] = value_match.group(1)
    return fields


# ---------------------------------------------------------------------------
# Upstream checkout
# ---------------------------------------------------------------------------


def _git(args: List[str], cwd: Optional[Path] = None, check: bool = True) -> str:
    proc = subprocess.run(
        ["git", *args],
        cwd=str(cwd) if cwd else None,
        capture_output=True,
        text=True,
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} failed in {cwd or REPO_ROOT}:\n{proc.stderr}"
        )
    return proc.stdout.strip()


def ensure_compfiles_source(refresh: bool = False) -> Path:
    """Ensure ``.cache/compfiles`` exists at the pinned commit."""

    if COMPFILES_DIR.is_dir() and (COMPFILES_DIR / ".git").exists():
        head = _git(["rev-parse", "HEAD"], cwd=COMPFILES_DIR)
        if head == COMPFILES_COMMIT and not refresh:
            return COMPFILES_DIR
        if refresh:
            _git(["fetch", "--quiet", "origin", COMPFILES_COMMIT], cwd=COMPFILES_DIR, check=False)
        _git(["checkout", "--quiet", "--detach", COMPFILES_COMMIT], cwd=COMPFILES_DIR)
        head = _git(["rev-parse", "HEAD"], cwd=COMPFILES_DIR)
        if head != COMPFILES_COMMIT:
            raise RuntimeError(
                f"compfiles checkout is {head}, expected {COMPFILES_COMMIT}"
            )
        return COMPFILES_DIR

    if COMPFILES_DIR.exists():
        # Remove a partial/non-git directory before re-cloning.
        shutil.rmtree(COMPFILES_DIR)
    COMPFILES_DIR.parent.mkdir(parents=True, exist_ok=True)
    _git(["clone", "--quiet", COMPFILES_URL, str(COMPFILES_DIR)])
    _git(["checkout", "--quiet", "--detach", COMPFILES_COMMIT], cwd=COMPFILES_DIR)
    head = _git(["rev-parse", "HEAD"], cwd=COMPFILES_DIR)
    if head != COMPFILES_COMMIT:
        raise RuntimeError(f"compfiles checkout is {head}, expected {COMPFILES_COMMIT}")
    return COMPFILES_DIR


# ---------------------------------------------------------------------------
# Port a single compfiles file
# ---------------------------------------------------------------------------


def _insert_attribution(text: str, block: str) -> str:
    """Insert a provenance comment after the leading copyright block."""

    stripped = text.lstrip()
    if stripped.startswith("/-"):
        start = text.index("/-")
        end = text.find("-/", start + 2)
        if end != -1:
            end += 2
            return text[:end] + "\n\n" + block + text[end:]
    return block + "\n\n" + text


def _attribution_block(
    stem: str,
    rel_path: str,
    metadata: Dict[str, Any],
    patch_notes: Optional[List[str]] = None,
) -> str:
    lines = [
        "/-",
        f"Ported to the IMO-dataset from dwrensha/compfiles `{rel_path}`",
        f"at commit {COMPFILES_COMMIT} (Apache-2.0).",
        "Local edits: ProblemExtraction commands (`problem_file`, `problem`, `determine`, `snip`)",
        "were converted to standard Lean (`theorem`, `abbrev`); theorem identifiers were normalized",
        "where upstream had typos.  The mathematical content is otherwise unchanged.",
    ]
    problem_origin = metadata.get("problemImportedFrom")
    if problem_origin:
        lines.append(f"Upstream statement source: {problem_origin}")
    origins = metadata.get("solutionImportedFrom")
    if origins:
        lines.append(f"Upstream proof source: {origins}")
    videos = metadata.get("videos") or []
    if videos:
        lines.append("Videos: " + ", ".join(videos))
    if patch_notes:
        for note in patch_notes:
            lines.append(f"Local portability patch: {note}")
    lines.append("-/")
    return "\n".join(lines)


def port_source(
    source_text: str,
    stem: str,
    rel_path: str,
) -> Tuple[str, Dict[str, Any]]:
    """Transform one compfiles IMO source file into a standalone Lean proof file.

    Returns ``(new_text, info)`` where ``info`` contains parsed metadata and the
    (normalized) fully-qualified theorem names.
    """

    block = _find_problem_file_block(source_text)
    if block is None:
        raise ValueError(f"{rel_path}: no problem_file metadata block found")
    block_start, block_end, inner = block
    metadata = parse_problem_file_block(inner)

    text = source_text[:block_start] + source_text[block_end:]

    # Drop the ProblemExtraction import (either `import` or `public import`).
    text = re.sub(
        r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+ProblemExtraction[ \t]*(?:\n|$)",
        "",
        text,
    )

    # Drop the `snip begin` / `snip end` extraction markers.
    text = re.sub(
        r"(?m)^[ \t]*snip[ \t]+(?:begin|end)[ \t]*(?:\n|$)", "", text
    )

    # Walk the file line by line, tracking namespaces so that the `problem`
    # declarations can be recorded with fully-qualified names.
    masked = mask_lean(text)
    raw_lines = text.splitlines(keepends=True)
    mask_lines = masked.splitlines(keepends=True)
    if len(raw_lines) != len(mask_lines):  # pragma: no cover - defensive
        raise ValueError(f"{rel_path}: line-mask mismatch")

    stack: List[Tuple[str, Optional[str]]] = []
    new_lines: List[str] = []
    upstream_names: List[str] = []
    theorem_names: List[str] = []
    rename_map = THEOREM_RENAMES.get(stem, {})

    section_re = re.compile(
        r"^(?:@\[[^\n]*\]\s*)*(?:(?:public|private|noncomputable)\s+)*section\b(.*)$"
    )
    namespace_re = re.compile(r"^(?:(?:public|private)\s+)?namespace\s+(\S+)")
    for raw_line, mask_line in zip(raw_lines, mask_lines):
        stripped = mask_line.strip()
        ns_match = namespace_re.match(stripped)
        sec_match = section_re.match(stripped)
        if ns_match:
            stack.append(("ns", ns_match.group(1)))
        elif sec_match:
            rest = sec_match.group(1).strip()
            stack.append(("sec", rest.split()[0] if rest else None))
        elif re.match(r"^end\b", stripped):
            parts = stripped.split()
            if len(parts) > 1:
                name = parts[1]
                for idx in range(len(stack) - 1, -1, -1):
                    if stack[idx][1] == name:
                        del stack[idx:]
                        break
            elif stack:
                stack.pop()
        elif re.match(r"^problem[ \t]+\S", mask_line):
            name = stripped.split()[1]
            ns = [n for kind, n in stack if kind == "ns"]
            upstream_names.append(".".join([*ns, name]))
            new_name = rename_map.get(name, name)
            theorem_names.append(".".join([*ns, new_name]))
            new_line = re.sub(r"^problem\b", "theorem", raw_line, count=1)
            if new_name != name:
                new_line = new_line.replace(f"theorem {name}", f"theorem {new_name}", 1)
            new_lines.append(new_line)
            continue
        elif re.match(r"^(?:noncomputable[ \t]+)?determine\b", mask_line):
            new_lines.append(
                re.sub(
                    r"^((?:noncomputable[ \t]+)?)determine\b",
                    r"\1abbrev",
                    raw_line,
                    count=1,
                )
            )
            continue
        new_lines.append(raw_line)

    text = "".join(new_lines)

    # Apply the small, documented local portability patches.
    patch_notes: List[str] = []
    for old, new, note in LOCAL_PORT_PATCHES.get(stem, []):
        if old not in text:
            raise ValueError(f"{rel_path}: local patch target not found")
        text = text.replace(old, new, 1)
        patch_notes.append(note)

    # `grind +suggestions` needs Lean's built-in library-suggestion engine.  In
    # compfiles that engine comes in through `ProblemExtraction`; after dropping
    # that import we add the Lean module explicitly if a proof still uses it.
    if re.search(r"\+suggestions\b", mask_lean(text)):
        imports = list(re.finditer(r"(?m)^(?:public[ \t]+)?import[ \t]+[^\n]+$", text))
        if imports:
            insert_at = imports[-1].end()
            text = (
                text[:insert_at]
                + "\npublic import Lean.LibrarySuggestions.Default"
                + text[insert_at:]
            )
        else:
            raise ValueError(f"{rel_path}: +suggestions without imports")

    text = _insert_attribution(
        text, _attribution_block(stem, rel_path, metadata, patch_notes)
    )
    # Normalize trailing whitespace/newlines.
    text = text.rstrip() + "\n"

    # Conservative sanity checks on the ported source.
    masked_out = mask_lean(text)
    if re.search(r"\b(?:sorry|admit)\b", masked_out):
        raise ValueError(f"{rel_path}: ported source still contains sorry/admit")
    if re.search(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+ProblemExtraction\b", masked_out):
        raise ValueError(f"{rel_path}: ProblemExtraction import survived")
    if re.search(r"(?m)^[ \t]*snip[ \t]+(?:begin|end)\b", masked_out):
        raise ValueError(f"{rel_path}: snip marker survived")
    if re.search(r"(?m)^[ \t]*(?:noncomputable[ \t]+)?problem\b", masked_out):
        raise ValueError(f"{rel_path}: problem declaration survived")
    if re.search(r"(?m)^[ \t]*(?:noncomputable[ \t]+)?determine\b", masked_out):
        raise ValueError(f"{rel_path}: determine declaration survived")

    info = {
        "metadata": metadata,
        "tags": metadata.get("tags", []),
        "upstream_theorem_names": upstream_names,
        "theorem_names": theorem_names,
        "local_patches": patch_notes,
    }
    return text, info


# ---------------------------------------------------------------------------
# Build shim (problems/Problems.lean + problems/Problems/Y#### symlinks)
# ---------------------------------------------------------------------------


def write_build_shim(problem_ids: List[Tuple[int, int]], dry_run: bool = False) -> Dict[str, Any]:
    """Write the Lake shim and return summary info.

    ``problem_ids`` is a sorted list of ``(year, number)`` pairs.
    """

    shim_dir = PROBLEMS_DIR / "Problems"
    root_file = PROBLEMS_DIR / "Problems.lean"
    by_year: Dict[int, List[int]] = {}
    for year, num in problem_ids:
        by_year.setdefault(year, []).append(num)

    created_links: List[str] = []
    stale_links: List[str] = []
    expected_links = {f"Y{y}" for y in by_year}

    if not dry_run:
        shim_dir.mkdir(parents=True, exist_ok=True)
        for year in sorted(by_year):
            link = shim_dir / f"Y{year}"
            target = Path("..") / str(year)
            if link.is_symlink() or link.exists():
                if link.is_symlink() and Path(link.readlink()) == target:
                    pass
                else:
                    link.unlink()
                    link.symlink_to(target)
            else:
                link.symlink_to(target)
            created_links.append(str(link.relative_to(REPO_ROOT)))
        for entry in sorted(shim_dir.iterdir()):
            if entry.name.startswith("Y") and entry.name not in expected_links:
                stale_links.append(entry.name)
                if entry.is_symlink() or entry.is_file():
                    entry.unlink()
                elif entry.is_dir():
                    shutil.rmtree(entry)

        lines = [
            "/-",
            "Generated build shim for `lake build Problems` -- do not edit by hand.",
            "",
            "Canonical proof files live at `problems/YYYY/pX.lean`.  Lean module",
            "names cannot start with a digit, so `problems/Problems/Y####` symlinks",
            "to `problems/####` and this file imports every `Problems.Y####.pX`",
            "module.  Regenerate with `python3 scripts/collect_lean.py`.",
            "-/",
            "",
        ]
        for year in sorted(by_year):
            for num in sorted(by_year[year]):
                lines.append(f"import Problems.Y{year}.p{num}")
        lines.append("")
        root_file.write_text("\n".join(lines), encoding="utf-8")

    return {
        "shim_file": str(root_file.relative_to(REPO_ROOT)),
        "shim_dir": str(shim_dir.relative_to(REPO_ROOT)),
        "year_links": sorted(created_links),
        "stale_links_removed": sorted(stale_links),
        "imports": sum(len(v) for v in by_year.values()),
    }


# ---------------------------------------------------------------------------
# Main harvest
# ---------------------------------------------------------------------------


def harvest(dry_run: bool = False, write_shim: bool = True, refresh: bool = False) -> Dict[str, Any]:
    source_dir = ensure_compfiles_source(refresh=refresh)
    compfiles_dir = source_dir / "Compfiles"
    candidates = sorted(compfiles_dir.glob("Imo*.lean"))
    if not candidates:
        raise RuntimeError(f"no Imo*.lean files found under {compfiles_dir}")

    # Entries for proofs that are not from compfiles (earlier manual completions
    # or other upstream sources) must survive a re-harvest.
    prior_entries: Dict[str, Dict[str, Any]] = {}
    if LEAN_SOURCES_PATH.exists():
        try:
            prior_doc = json.loads(LEAN_SOURCES_PATH.read_text(encoding="utf-8"))
            if isinstance(prior_doc.get("entries"), dict):
                prior_entries = prior_doc["entries"]
        except (OSError, json.JSONDecodeError):
            prior_entries = {}

    entries: Dict[str, Dict[str, Any]] = {}
    problem_ids: List[Tuple[int, int]] = []
    names_seen: Dict[str, str] = {}
    skipped: List[str] = []
    total_theorems = 0
    mathlib_archive_ids = _mathlib_archive_ids()

    for path in candidates:
        stem = path.stem
        match = re.fullmatch(r"Imo(\d{4})P(\d+)", stem)
        if match is None:
            skipped.append(path.name)
            continue
        year, number = int(match.group(1)), int(match.group(2))
        if year not in IMO_YEARS:
            raise ValueError(f"{path.name}: invalid IMO year {year}")
        if not (1 <= number <= problem_count(year)):
            raise ValueError(f"{path.name}: invalid problem number {number}")
        problem_id = f"imo_{year}_p{number}"
        if problem_id in entries:
            raise ValueError(f"duplicate proof for {problem_id}: {path.name}")

        source_text = path.read_text(encoding="utf-8")
        rel_path = f"Compfiles/{path.name}"
        new_text, info = port_source(source_text, stem, rel_path)

        lean_rel = f"problems/{year}/p{number}.lean"
        lean_path = PROBLEMS_DIR / str(year) / f"p{number}.lean"

        for full_name in info["theorem_names"]:
            if full_name in names_seen:
                raise ValueError(
                    f"duplicate theorem name {full_name}: {path.name} and {names_seen[full_name]}"
                )
            names_seen[full_name] = path.name

        if not dry_run:
            lean_path.parent.mkdir(parents=True, exist_ok=True)
            lean_path.write_text(new_text, encoding="utf-8")

        sha = hashlib.sha256(source_text.encode("utf-8")).hexdigest()
        source_url = (
            f"https://github.com/dwrensha/compfiles/blob/{COMPFILES_COMMIT}/Compfiles/{path.name}"
        )
        origins = []
        if info["metadata"].get("problemImportedFrom"):
            origins.append(info["metadata"]["problemImportedFrom"])
        if info["metadata"].get("solutionImportedFrom"):
            origins.append(info["metadata"]["solutionImportedFrom"])
        entries[problem_id] = {
            "lean_path": lean_rel,
            "source_path": rel_path,
            "source_url": source_url,
            "source_sha256": sha,
            "tags": info["tags"],
            "topic": _topic_from_tags(info["tags"]),
            "upstream_origins": origins,
            "upstream_theorem_names": info["upstream_theorem_names"],
            "theorem_names": info["theorem_names"],
            "local_patches": info["local_patches"],
            "also_in_mathlib_archive": problem_id in mathlib_archive_ids,
        }
        problem_ids.append((year, number))
        total_theorems += len(info["theorem_names"])

    # Carry over any non-compfiles proof entries whose canonical file exists.
    for pid, prior_entry in prior_entries.items():
        if pid in entries or not isinstance(prior_entry, dict):
            continue
        lean_rel = prior_entry.get("lean_path") or ""
        if lean_rel and (REPO_ROOT / lean_rel).is_file():
            entries[pid] = prior_entry

    problem_ids.sort()
    disk_problem_ids: set[Tuple[int, int]] = set(problem_ids)
    for year in IMO_YEARS:
        year_dir = PROBLEMS_DIR / str(year)
        if not year_dir.is_dir():
            continue
        for path in year_dir.glob("p*.lean"):
            match = re.fullmatch(r"p(\d+)\.lean", path.name)
            if match and 1 <= int(match.group(1)) <= problem_count(year):
                disk_problem_ids.add((year, int(match.group(1))))
    all_problem_ids = sorted(disk_problem_ids)

    shim_info = (
        write_build_shim(all_problem_ids, dry_run=dry_run)
        if write_shim
        else {"skipped": True}
    )

    payload = {
        "schema_version": SCHEMA_VERSION,
        "upstream": {
            "name": "dwrensha/compfiles",
            "url": "https://github.com/dwrensha/compfiles",
            "commit": COMPFILES_COMMIT,
            "license": "Apache-2.0",
        },
        "entries": dict(sorted(entries.items())),
        "summary": {
            "proof_files": len(entries),
            "theorem_declarations": sum(
                len(e.get("theorem_names", [])) for e in entries.values()
            ),
            "compfiles_proof_files": len(problem_ids),
            "extra_proof_files": len(entries) - len(problem_ids),
            "source_candidates": len(candidates),
            "skipped_non_imo_files": skipped,
            "years_covered": sorted({y for y, _ in all_problem_ids}),
            "theorem_renames": _theorem_rename_summary(),
            "locally_patched_files": sorted(
                pid for pid, e in entries.items() if e["local_patches"]
            ),
            "local_patch_count": sum(len(e["local_patches"]) for e in entries.values()),
            "also_in_mathlib_archive": sum(
                1 for e in entries.values() if e["also_in_mathlib_archive"]
            ),
        },
        "build_shim": shim_info,
    }

    if not dry_run:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        LEAN_SOURCES_PATH.write_text(
            json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    return payload


def _topic_from_tags(tags: List[str]) -> Optional[str]:
    if not tags:
        return None
    return TAG_TO_TOPIC.get(tags[0])


def _mathlib_archive_ids() -> frozenset:
    """Return the mathlib Archive/Imo problem ids, cross-checking the local checkout."""

    archive = REPO_ROOT / ".lake" / "packages" / "mathlib" / "Archive" / "Imo"
    if archive.is_dir():
        found = set()
        for path in archive.glob("Imo*.lean"):
            match = re.fullmatch(r"Imo(\d{4})Q(\d+)\.lean", path.name)
            if match:
                found.add(f"imo_{match.group(1)}_p{match.group(2)}")
        if found and frozenset(found) != MATHLIB_ARCHIVE_IMO_IDS:
            raise ValueError(
                "mathlib Archive/Imo overlap differs from the pinned v4.37.1 list: "
                f"local={len(found)} pinned={len(MATHLIB_ARCHIVE_IMO_IDS)}"
            )
    return MATHLIB_ARCHIVE_IMO_IDS


def _theorem_rename_summary() -> Dict[str, Dict[str, str]]:
    """Return {problem_id: {upstream_name: normalized_name}} for renamed theorems."""

    summary: Dict[str, Dict[str, str]] = {}
    for stem, renames in sorted(THEOREM_RENAMES.items()):
        match = re.fullmatch(r"Imo(\d{4})P(\d+)", stem)
        if match is None:
            continue
        problem_id = f"imo_{match.group(1)}_p{match.group(2)}"
        summary[problem_id] = dict(renames)
    return summary


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Harvest and port compfiles IMO Lean 4 proofs."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Parse and transform in memory; do not write files.",
    )
    parser.add_argument(
        "--refresh",
        action="store_true",
        help="Re-fetch / re-checkout the pinned compfiles commit.",
    )
    parser.add_argument(
        "--no-shim",
        action="store_true",
        help="Do not regenerate problems/Problems.lean and symlinks.",
    )
    args = parser.parse_args()

    payload = harvest(
        dry_run=args.check,
        write_shim=not args.no_shim,
        refresh=args.refresh,
    )
    summary = payload["summary"]
    total = sum(problem_count(y) for y in IMO_YEARS)
    print(
        f"compfiles commit {COMPFILES_COMMIT[:12]}: "
        f"{summary['proof_files']} proof files, "
        f"{summary['theorem_declarations']} theorem declarations"
    )
    print(
        f"coverage: {summary['proof_files']}/{total} IMO problems "
        f"({100.0 * summary['proof_files'] / total:.2f}%)"
    )
    print(
        f"wrote {LEAN_SOURCES_PATH.relative_to(REPO_ROOT)}"
        if not args.check
        else "dry run: no files written"
    )
    if not args.no_shim and not args.check:
        print(
            "build shim: "
            f"{payload['build_shim'].get('imports', 0)} imports, "
            f"{len(payload['build_shim'].get('year_links', []))} year symlinks"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
