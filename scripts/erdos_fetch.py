#!/usr/bin/env python3
"""Fetch the two upstream snapshots used by the Erdős queue.

Sources
-------
- ``teorth/erdosproblems`` — the community database (``data/problems.yaml``):
  informal status, formal (Lean) status, formalized flag, prize, tags, OEIS.
- ``google-deepmind/formal-conjectures`` — the Lean 4 statements
  (``FormalConjectures/ErdosProblems/{N}.lean``): category attributes,
  theorem names, ``sorry`` count, ``formal_proof`` links.
- ``plby/lean-proofs`` — an external collection of Lean 4.33 proofs of Erdős
  problems (``src/latest/ErdosProblems/Erdos{N}.lean``).  The community DB's
  ``formal_status`` does not know about it: a file here (complete, no ``sorry``)
  means the problem is *not* a target — flag it for statement checking.

The script clones or updates shallow checkouts under ``.cache/upstream/``
(git-ignored) and writes deterministic, committed JSON snapshots to
``erdos/data/`` so the queue builder needs no network access:

    erdos/data/erdosproblems_snapshot.json
    erdos/data/formal_conjectures_index.json
    erdos/data/external_proofs.json
    erdos/data/sources.json

Usage::

    python3 scripts/erdos_fetch.py            # use existing clones, refresh
    python3 scripts/erdos_fetch.py --no-pull  # use checkouts as-is
    python3 scripts/erdos_fetch.py --offline  # do not touch checkouts at all

A YAML parser is needed for the community database. On macOS the system
``/usr/bin/python3`` ships PyYAML; otherwise ``pip install pyyaml``.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List, Optional

REPO_ROOT = Path(__file__).resolve().parent.parent
CACHE_UPSTREAM = REPO_ROOT / ".cache" / "upstream"
ERDOS_DB_DIR = CACHE_UPSTREAM / "erdosproblems"
FC_DIR = CACHE_UPSTREAM / "formal-conjectures"
PLBY_DIR = CACHE_UPSTREAM / "plby-lean-proofs"
OUT_DIR = REPO_ROOT / "erdos" / "data"

ERDOS_DB_URL = "https://github.com/teorth/erdosproblems"
FC_URL = "https://github.com/google-deepmind/formal-conjectures"
PLBY_URL = "https://github.com/plby/lean-proofs"
ERDOS_DB_YAML = "data/problems.yaml"
FC_ERDOS_DIR = "FormalConjectures/ErdosProblems"

# Attribute block (possibly multi-line) immediately followed by a theorem.
DECL_RE = re.compile(
    r"@\[([^\[\]]*?category[^\[\]]*?)\]\s*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)",
    re.S,
)
CATEGORY_RE = re.compile(r"category\s+(research\s+\w+|textbook|test|API)")
FORMAL_PROOF_RE = re.compile(r"formal_proof\s+using\s+(?:formal_conjectures|lean4|other_system)\s+at")


def _git(head: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(head), *args], check=True, capture_output=True, text=True
    ).stdout.strip()


def _ensure_repo(path: Path, url: str, do_pull: bool) -> Optional[str]:
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        print(f"[fetch] cloning {url} -> {path}")
        subprocess.run(["git", "clone", "--depth", "1", url, str(path)], check=True)
    elif do_pull:
        print(f"[fetch] refreshing {path}")
        try:
            _git(path, "fetch", "--depth", "1", "origin")
            branch = _git(path, "rev-parse", "--abbrev-ref", "HEAD")
            _git(path, "reset", "--hard", f"origin/{branch}")
        except subprocess.CalledProcessError as exc:  # offline / shallow oddities
            print(f"[fetch] WARNING: could not refresh {path}: {exc}", file=sys.stderr)
    try:
        return _git(path, "rev-parse", "HEAD")
    except subprocess.CalledProcessError:
        return None


def _ensure_plby(do_pull: bool) -> Optional[str]:
    """Sparse checkout of just the Erdős problems of plby/lean-proofs."""
    if not PLBY_DIR.exists():
        subprocess.run(
            ["git", "clone", "--depth", "1", "--filter=blob:none", "--sparse",
             PLBY_URL, str(PLBY_DIR)],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(PLBY_DIR), "sparse-checkout", "set",
             "src/latest/ErdosProblems"],
            check=True,
        )
    elif do_pull:
        try:
            _git(PLBY_DIR, "fetch", "--depth", "1", "origin")
            _git(PLBY_DIR, "reset", "--hard", "origin/main")
        except subprocess.CalledProcessError as exc:
            print(f"[fetch] WARNING: could not refresh {PLBY_DIR}: {exc}", file=sys.stderr)
    try:
        return _git(PLBY_DIR, "rev-parse", "HEAD")
    except subprocess.CalledProcessError:
        return None


def _strip_lean_comments(text: str) -> str:
    """Remove Lean line and block comments (nested) before scanning for `sorry`."""
    out: List[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def snapshot_external() -> Dict[str, Dict[str, Any]]:
    """Index plby/lean-proofs' Erdős problems (file names + real `sorry` usage)."""
    d = PLBY_DIR / "src/latest/ErdosProblems"
    out: Dict[str, Dict[str, Any]] = {}
    for p in sorted(d.glob("Erdos*.lean")):
        num = p.stem[len("Erdos"):]
        if not num.isdigit():
            continue
        text = _strip_lean_comments(p.read_text(encoding="utf-8", errors="ignore"))
        out[num] = {
            "path": f"src/latest/ErdosProblems/{p.name}",
            "lines": text.count("\n") + 1,
            "has_sorry": bool(re.search(r"\bsorry\b", text)),
        }
    return out


def load_erdos_problems() -> List[Dict[str, Any]]:
    """Return the community-database rows as plain JSON-able dicts."""
    try:
        import yaml  # type: ignore
    except ImportError:  # pragma: no cover
        sys.exit(
            "PyYAML is required to read data/problems.yaml.\n"
            "Try: /usr/bin/python3 scripts/erdos_fetch.py  (macOS system Python ships PyYAML)\n"
            "or:  python3 -m pip install pyyaml"
        )
    raw = yaml.safe_load((ERDOS_DB_DIR / ERDOS_DB_YAML).read_text())
    problems: List[Dict[str, Any]] = []
    for row in raw:
        problems.append(
            {
                "number": str(row["number"]),
                "prize": row.get("prize") or "",
                "tags": list(row.get("tags") or []),
                "oeis": list(row.get("oeis") or []),
                "informal_status": row.get("informal_status") or {},
                "formal_status": row.get("formal_status") or {},
                "status": row.get("status") or {},
                "formalized": row.get("formalized") or {},
                "forum": row.get("forum") or {},
            }
        )
    problems.sort(key=lambda p: int(p["number"]))
    return problems


def _statement_chars(text: str, name: str) -> int:
    """Rough size of a theorem's statement: chars after its name to ':= '."""
    idx = text.find(name)
    if idx < 0:
        return 0
    tail = text[idx + len(name):]
    stop = tail.find(":= ")
    if stop < 0:
        stop = tail.find(":=by")
    if stop < 0:
        stop = min(len(tail), 4000)
    return len(tail[:stop].strip())


def _has_sorry_in_block(text: str, start: int, next_start: int) -> bool:
    return bool(re.search(r"\bsorry\b", text[start:next_start]))


def index_fc_file(path: Path, number: str) -> Dict[str, Any]:
    """Parse one ``FormalConjectures/ErdosProblems/{N}.lean`` file."""
    text = path.read_text(encoding="utf-8")
    matches = list(DECL_RE.finditer(text))
    theorems: List[Dict[str, Any]] = []
    for i, m in enumerate(matches):
        block = m.group(1)
        cat_m = CATEGORY_RE.search(block)
        category = cat_m.group(1) if cat_m else "unknown"
        name = m.group(2)
        nxt = matches[i + 1].start() if i + 1 < len(matches) else len(text)
        tail_from_name = m.end()
        theorems.append(
            {
                "name": name,
                "category": category,
                "line": text[: m.start()].count("\n") + 1,
                "statement_chars": _statement_chars(text, name),
                "sorry": _has_sorry_in_block(text, m.start(), nxt),
            }
        )

    prefix = f"erdos_{number}"
    main_theorems = [
        t
        for t in theorems
        if (t["name"] == prefix or t["name"].startswith(prefix + ".") or t["name"].startswith(prefix + "_"))
        and ".variants." not in t["name"]
    ]
    exact = next((t for t in theorems if t["name"] == prefix), None)
    main = exact or (main_theorems[0] if main_theorems else None)
    if main is None:
        # Some files only carry a variant (e.g. 587: `erdos_587.variants.nguyen_vu`).
        # Fall back to the first theorem that still starts with the problem's prefix.
        any_prefixed = [t for t in theorems if t["name"].startswith(prefix)]
        main = any_prefixed[0] if any_prefixed else None

    cats = Counter(t["category"] for t in theorems)
    research_solved = [t for t in theorems if t["category"] == "research solved"]
    research_open = [t for t in theorems if t["category"] == "research open"]

    return {
        "number": number,
        "path": str(path.relative_to(FC_DIR)).replace("\\", "/"),
        "lines": text.count("\n") + 1,
        "theorem_count": len(theorems),
        "categories": dict(cats),
        "research_open_count": len(research_open),
        "research_solved_count": len(research_solved),
        "has_research_open": bool(research_open),
        "has_research_solved": bool(research_solved),
        "sorry_count": len(re.findall(r"\bsorry\b", text)),
        "has_formal_proof": bool(FORMAL_PROOF_RE.search(text)),
        "main": main,
        "main_sorry": (main or {}).get("sorry", None),
        "main_statement_chars": (main or {}).get("statement_chars", None),
        "theorems": theorems,
    }


def snapshot_fc() -> Dict[str, Any]:
    fc_dir = FC_DIR / FC_ERDOS_DIR
    files = sorted(fc_dir.glob("*.lean"), key=lambda p: int(p.stem) if p.stem.isdigit() else 0)
    out: Dict[str, Dict[str, Any]] = {}
    for p in files:
        if not p.stem.isdigit():
            print(f"[fetch] WARNING: non-numeric FC file ignored: {p}")
            continue
        out[p.stem] = index_fc_file(p, p.stem)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--no-pull", action="store_true", help="use existing checkouts unchanged")
    ap.add_argument("--offline", action="store_true", help="use checkouts, never run git fetch")
    args = ap.parse_args()

    pull = not (args.no_pull or args.offline)
    erdos_commit = _ensure_repo(ERDOS_DB_DIR, ERDOS_DB_URL, pull)
    fc_commit = _ensure_repo(FC_DIR, FC_URL, pull)

    plby_commit = _ensure_plby(pull)

    problems = load_erdos_problems()
    fc_index = snapshot_fc()
    external = snapshot_external()

    today = _dt.date.today().isoformat()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "erdosproblems_snapshot.json").write_text(
        json.dumps(
            {
                "source": "teorth/erdosproblems",
                "url": ERDOS_DB_URL,
                "commit": erdos_commit,
                "fetched": today,
                "count": len(problems),
                "problems": problems,
            },
            indent=1,
            ensure_ascii=False,
        )
        + "\n"
    )
    (OUT_DIR / "formal_conjectures_index.json").write_text(
        json.dumps(
            {
                "source": "google-deepmind/formal-conjectures",
                "url": FC_URL,
                "commit": fc_commit,
                "fetched": today,
                "count": len(fc_index),
                "files": fc_index,
            },
            indent=1,
            ensure_ascii=False,
        )
        + "\n"
    )
    (OUT_DIR / "external_proofs.json").write_text(
        json.dumps(
            {
                "source": "plby/lean-proofs",
                "url": PLBY_URL,
                "commit": plby_commit,
                "fetched": today,
                "note": (
                    "External Lean 4.33 formalizations of Erdos problems. Presence of "
                    "a file without a real `sorry` means a proof candidate exists: "
                    "statement match and a fresh build are NOT checked here. "
                    "The community DB's formal_status does not reflect this repo."
                ),
                "count": len(external),
                "files": external,
            },
            indent=1,
            ensure_ascii=False,
        )
        + "\n"
    )
    (OUT_DIR / "sources.json").write_text(
        json.dumps(
            {
                "fetched": today,
                "teorth/erdosproblems": {"url": ERDOS_DB_URL, "commit": erdos_commit},
                "google-deepmind/formal-conjectures": {"url": FC_URL, "commit": fc_commit},
                "plby/lean-proofs": {"url": PLBY_URL, "commit": plby_commit},
                "notes": "Shallow checkouts live in .cache/upstream/ (git-ignored).",
            },
            indent=1,
        )
        + "\n"
    )

    status = Counter(p["status"].get("state", "?") for p in problems)
    print(f"[fetch] wrote {len(problems)} erdos problems, {len(fc_index)} FC statements, "
          f"{len(external)} plby external proofs")
    for k, v in status.most_common():
        print(f"[fetch]   {v:4d}  {k}")


if __name__ == "__main__":
    main()
