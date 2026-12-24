#!/usr/bin/env python3
"""Join the Erdős community database with Formal Conjectures statements.

Reads the snapshots written by ``scripts/erdos_fetch.py``:

    erdos/data/erdosproblems_snapshot.json
    erdos/data/formal_conjectures_index.json
    erdos/data/external_proofs.json
    erdos/data/sources.json

and writes

    erdos/data/queue.json   -- one record per Erdős problem (1,221)
    erdos/queue.md          -- summary tables + ranked target list

Definitions (keep these straight; see erdos/PLAN.md "Traps"):

* ``informal_state``  -- literature status: proved / disproved / solved / open / ...
* ``formal_state``    -- machine-checked proof status: "Lean" or "unformalized"
* ``target``          -- informal_state settled AND formal_state == unformalized
                         (and no FC formal_proof link)
* ``batch``           -- "A": a Formal Conjectures statement exists (proof work);
                         "B": no FC statement yet (statement work first).
* ``formal_proof_linked`` -- DB still says unformalized but the FC file carries
                         a ``formal_proof`` link: a DB-status follow-up, not a
                         proving target.
* ``external-lean-proof`` -- DB still says unformalized but ``plby/lean-proofs``
                         has a Lean file with no real ``sorry`` (statement match
                         / build NOT checked): a candidate external proof.

The 132 "settled, no Lean proof" records split as 51 batch A + 61 batch B +
20 "formal_proof_linked".  The external-proof check removes 104 more
(42 batch A + all 61 batch B + 1? -- see queue.md), leaving a short
"true target" list.

Usage::

    python3 scripts/erdos_queue.py
    python3 scripts/erdos_queue.py --check   # fail if queue.md is stale
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional

REPO_ROOT = Path(__file__).resolve().parent.parent
ERDOS_DIR = REPO_ROOT / "erdos"
DATA_DIR = ERDOS_DIR / "data"

SETTLED = {"proved", "disproved", "solved"}
OPEN_STATES = {
    "open",
    "falsifiable",
    "verifiable",
    "decidable",
    "not provable",
    "not disprovable",
}
LEAN_FORMAL = {"Lean"}


def _load(name: str) -> Dict[str, Any]:
    return json.loads((DATA_DIR / name).read_text())


def _prize_usd(prize: str) -> int:
    """'$500' -> 500, '£25' -> (approx) 25, 'no' -> 0."""
    if not prize or prize.strip().lower() == "no":
        return 0
    digits = "".join(ch for ch in prize if ch.isdigit())
    return int(digits) if digits else 0


def score_target(p: Dict[str, Any], f: Dict[str, Any], fc: Dict[str, Any]) -> int:
    """Heuristic screening score for a batch-A target. Lower is better.

    Crude on purpose: it only orders the manual triage queue, it is not a
    measure of mathematical difficulty and never gates a human choice.
    """
    s = 0
    if _prize_usd(p.get("prize", "no")) > 0:
        s += 6
    chars = fc.get("main_statement_chars") or 0
    if chars > 300:
        s += 4
    elif chars > 150:
        s += 2
    elif chars > 60:
        s += 1
    s += min(3, max(0, (fc.get("theorem_count") or 0) - 2))
    s += min(3, (fc.get("lines") or 0) // 60)
    if fc.get("has_research_open"):
        s += 2
    if (fc.get("main") or {}).get("category") == "research open":
        s += 3
    tags = set(p.get("tags") or [])
    if tags & {"number theory", "combinatorics", "graph theory", "additive combinatorics"}:
        s -= 1
    if tags & {"analysis", "geometry", "probability", "set theory", "topology"}:
        s += 1
    if (fc.get("main_sorry") is False) and fc.get("main") is not None:
        s -= 2  # main theorem looks proved: check whether it is already done
    return s


def build() -> List[Dict[str, Any]]:
    db = _load("erdosproblems_snapshot.json")
    fci = _load("formal_conjectures_index.json")
    fc = fci["files"]
    ext = _load("external_proofs.json").get("files", {})

    rows: List[Dict[str, Any]] = []
    for p in db["problems"]:
        n = p["number"]
        f = fc.get(n)
        informal = p["informal_status"].get("state", "open")
        formal = p["formal_status"].get("state", "unformalized")
        row: Dict[str, Any] = {
            "number": n,
            "url": f"https://www.erdosproblems.com/{n}",
            "state": p["status"].get("state"),
            "informal_state": informal,
            "formal_state": formal,
            "formalized": p["formalized"].get("state"),
            "prize": p.get("prize") or "no",
            "prize_usd": _prize_usd(p.get("prize") or "no"),
            "tags": p.get("tags") or [],
            "oeis": p.get("oeis") or [],
            "forum_posts": (p.get("forum") or {}).get("posts", 0),
        }

        if f is None:
            row["fc"] = None
        else:
            main = f.get("main") or {}
            row["fc"] = {
                "path": f["path"],
                "lines": f["lines"],
                "theorem_count": f["theorem_count"],
                "sorry_count": f["sorry_count"],
                "has_formal_proof": f["has_formal_proof"],
                "has_research_open": f["has_research_open"],
                "main_name": main.get("name"),
                "main_category": main.get("category"),
                "main_sorry": f.get("main_sorry"),
                "main_statement_chars": f.get("main_statement_chars"),
            }

        ext_entry = ext.get(n)
        external_proved = bool(ext_entry) and not ext_entry.get("has_sorry", False)
        row["external_proof"] = (
            {"path": ext_entry["path"], "has_sorry": ext_entry["has_sorry"]}
            if ext_entry else None
        )

        settled = informal in SETTLED
        fc_proof = f is not None and f["has_formal_proof"]
        target = settled and formal not in LEAN_FORMAL and not fc_proof and not external_proved
        batch = None
        if target:
            batch = "A" if f is not None else "B"

        row["target"] = target
        row["batch"] = batch
        row["score"] = score_target(p, f or {}, f) if batch == "A" else None

        if not settled:
            row["classification"] = "open-or-undecided"
        elif formal in LEAN_FORMAL:
            row["classification"] = "lean-proved"
        elif fc_proof:
            row["classification"] = "formal_proof_linked"
        elif external_proved:
            row["classification"] = "external-lean-proof"
        elif target:
            row["classification"] = "target-A-statement-ready" if batch == "A" else "target-B-needs-statement"
        else:
            row["classification"] = "other"

        rows.append(row)
    return rows


def _fmt_int(x: Optional[int]) -> str:
    return "" if x is None else str(x)


def report(rows: List[Dict[str, Any]], sources: Dict[str, Any]) -> str:
    out: List[str] = []
    out.append("# Erdős–Formal Conjectures queue")
    out.append("")
    out.append("> Generated by `scripts/erdos_queue.py` from the snapshots in `erdos/data/`.")
    out.append("> Do not edit by hand; rerun the script.")
    out.append("")
    out.append(f"- Snapshot: {sources.get('fetched', '?')}")
    out.append(f"- Community DB commit: `{sources.get('teorth/erdosproblems', {}).get('commit', '?')}`")
    out.append(f"- Formal Conjectures commit: `{sources.get('google-deepmind/formal-conjectures', {}).get('commit', '?')}`")
    out.append(f"- Problems: **{len(rows)}**")
    out.append("")

    st = Counter(r["state"] for r in rows)
    out.append("## State table")
    out.append("")
    out.append("| state | count |")
    out.append("| --- | ---: |")
    for k, v in st.most_common():
        out.append(f"| {k} | {v} |")
    out.append("")

    cls = Counter(r["classification"] for r in rows)
    out.append("## Classification")
    out.append("")
    out.append("| classification | count |")
    out.append("| --- | ---: |")
    for k, v in cls.most_common():
        out.append(f"| {k} | {v} |")
    out.append("")
    out.append("| target | count |")
    out.append("| --- | ---: |")
    out.append(f"| batch A (FC statement exists, no formal_proof link) | {sum(1 for r in rows if r['batch'] == 'A')} |")
    out.append(f"| batch B (no FC statement yet) | {sum(1 for r in rows if r['batch'] == 'B')} |")
    out.append(f"| formal_proof_linked (DB stale) | {cls.get('formal_proof_linked', 0)} |")
    out.append(f"| external-lean-proof (plby/lean-proofs, DB stale) | {cls.get('external-lean-proof', 0)} |")
    out.append("")

    extn = sorted(
        [r for r in rows if r["classification"] == "external-lean-proof"],
        key=lambda r: int(r["number"]),
    )
    out.append("## External Lean proofs — `plby/lean-proofs` (not in the community DB `formal_status`)")
    out.append("")
    out.append(
        f"**{len(extn)}** problems the DB still calls `unformalized` have a Lean file in "
        "`plby/lean-proofs` with no real `sorry` (after comment stripping). "
        "Statement match and a fresh build are **not** checked here; treat these as "
        "external proof *candidates*, not as targets. "
        "See `erdos/data/external_proofs.json`."
    )
    out.append("")
    out.append("IDs: " + ", ".join(r["number"] for r in extn) + ".")
    out.append("")
    tru = sorted([r for r in rows if r["target"]], key=lambda r: (r["score"] if r["score"] is not None else 999, int(r["number"])))
    out.append("## True targets after the external-proof check")
    out.append("")
    out.append(f"**{len(tru)}** problems: " + ", ".join(r["number"] for r in tru) + ".")
    out.append("")
    out.append("| # | state | score | prize | tags | main cat | chars | thm | lines |")
    out.append("| ---: | --- | ---: | --- | --- | --- | ---: | ---: | ---: |")
    for r in tru:
        f = r["fc"]
        out.append(
            f"| {r['number']} | {r['informal_state']} | {r['score']} | {r['prize']} | "
            f"{', '.join(r['tags'])} | {f['main_category'] or '-'} | "
            f"{_fmt_int(f['main_statement_chars'])} | {f['theorem_count']} | {f['lines']} |"
        )
    out.append("")

    a = sorted([r for r in rows if r["batch"] == "A"], key=lambda r: (r["score"], int(r["number"])))
    out.append("## Batch A — statement exists, proof work only (ranked by screening score)")
    out.append("")
    out.append("Score is a crude screening heuristic only (lower = inspect earlier).")
    out.append("")
    out.append("| # | state | score | prize | tags | main cat | chars | thm | lines |")
    out.append("| ---: | --- | ---: | --- | --- | --- | ---: | ---: | ---: |")
    for r in a:
        f = r["fc"]
        out.append(
            f"| {r['number']} | {r['informal_state']} | {r['score']} | {r['prize']} | "
            f"{', '.join(r['tags'])} | {f['main_category'] or '-'} | "
            f"{_fmt_int(f['main_statement_chars'])} | {f['theorem_count']} | {f['lines']} |"
        )
    out.append("")

    b = sorted([r for r in rows if r["batch"] == "B"], key=lambda r: int(r["number"]))
    out.append("## Batch B — no FC statement yet (statement work first)")
    out.append("")
    out.append(f"{len(b)} problems. IDs: " + (", ".join(r["number"] for r in b) or "(none)"))
    out.append("")

    fl = [r for r in rows if r["classification"] == "formal_proof_linked"]
    out.append("## Follow-up: DB says unformalized but FC has a formal_proof link")
    out.append("")
    out.append(f"{len(fl)} problems. The community DB `formal_status` is stale for these")
    out.append("(FC carries a `formal_proof using …` attribute); they are **not** proving targets.")
    out.append("")
    out.append("IDs: " + ", ".join(r["number"] for r in sorted(fl, key=lambda r: int(r["number"])) ) + ".")
    out.append("")

    mis = [
        r
        for r in rows
        if r["fc"] and r["informal_state"] in SETTLED and r["fc"]["main_category"] == "research open"
    ]
    out.append("## Status mismatches (FC category says `research open`, DB says settled)")
    out.append("")
    out.append("Fix candidates for a statement/status PR. IDs: " + ", ".join(r["number"] for r in mis) + ".")
    out.append("")

    # topic breakdown of targets
    topics: Dict[str, int] = defaultdict(int)
    for r in rows:
        if r["target"]:
            for t in r["tags"] or ["(untagged)"]:
                topics[t] += 1
    out.append("## Target topics")
    out.append("")
    out.append("| tag | targets |")
    out.append("| --- | ---: |")
    for k, v in sorted(topics.items(), key=lambda kv: (-kv[1], kv[0]))[:25]:
        out.append(f"| {k} | {v} |")
    out.append("")
    return "\n".join(out) + "\n"


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="fail if erdos/queue.md is stale")
    args = ap.parse_args()

    rows = build()
    sources = _load("sources.json")
    md = report(rows, sources)
    md_path = ERDOS_DIR / "queue.md"

    if args.check:
        current = md_path.read_text() if md_path.exists() else ""
        if current != md:
            sys.exit("erdos/queue.md is stale; run python3 scripts/erdos_queue.py")
        print("erdos/queue.md is up to date")
        return

    DATA_DIR.mkdir(parents=True, exist_ok=True)
    (DATA_DIR / "queue.json").write_text(json.dumps(rows, indent=1, ensure_ascii=False) + "\n")
    md_path.write_text(md)
    a = sum(1 for r in rows if r["batch"] == "A")
    b = sum(1 for r in rows if r["batch"] == "B")
    print(f"[queue] wrote {len(rows)} rows -> erdos/data/queue.json")
    print(f"[queue] targets: batch A={a}, batch B={b}")


if __name__ == "__main__":
    main()
