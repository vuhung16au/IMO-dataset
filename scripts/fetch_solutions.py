"""Fetch raw IMO solution references into .cache/raw_solutions/ (never committed)."""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List
from urllib import error

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import (
    CACHE_DIR,
    IMO_YEARS,
    PoliteHttpClient,
    problem_count,
    problem_id,
)

RAW_SOLUTIONS_DIR = CACHE_DIR / "raw_solutions"
EVANCHEN_DIR = RAW_SOLUTIONS_DIR / "evanchen"
KALVA_DIR = RAW_SOLUTIONS_DIR / "kalva"
PROVENANCE_RAW_PATH = CACHE_DIR / "provenance_solutions_raw.json"


def evanchen_url(year: int) -> str:
    return f"https://web.evanchen.cc/exams/IMO-{year}-notes.tex"


def kalva_url(year: int, num: int) -> str:
    yy = f"{year % 100:02d}"
    return f"https://prase.cz/kalva/imo/isoln/isoln{yy}{num}.html"


def fetch_solutions(
    years: List[int],
    delay: float = 0.25,
    use_cache: bool = True,
) -> int:
    EVANCHEN_DIR.mkdir(parents=True, exist_ok=True)
    KALVA_DIR.mkdir(parents=True, exist_ok=True)

    client = PoliteHttpClient(delay_seconds=delay)
    provenance: Dict[str, Dict[str, Any]] = {}
    if PROVENANCE_RAW_PATH.exists():
        try:
            provenance = json.loads(PROVENANCE_RAW_PATH.read_text(encoding="utf-8"))
        except Exception:
            provenance = {}

    evanchen_ok: List[int] = []
    evanchen_missing: List[int] = []
    kalva_ok: List[str] = []
    kalva_missing: List[str] = []

    for year in years:
        if year >= 1997:
            url = evanchen_url(year)
            out_path = EVANCHEN_DIR / f"IMO-{year}-notes.tex"
            try:
                text = client.get_text(url, use_cache=use_cache)
                out_path.write_text(text, encoding="utf-8")
                evanchen_ok.append(year)
            except (error.HTTPError, PermissionError, RuntimeError) as exc:
                print(f"[evanchen] Missing {year} ({url}): {exc}")
                evanchen_missing.append(year)

        if 1959 <= year <= 2003:
            for num in range(1, problem_count(year) + 1):
                pid = problem_id(year, num)
                url = kalva_url(year, num)
                out_path = KALVA_DIR / f"{year}_p{num}.html"
                try:
                    html_text = client.get_text(url, encoding="latin-1", use_cache=use_cache)
                    out_path.write_text(html_text, encoding="utf-8")
                    kalva_ok.append(pid)
                except (error.HTTPError, PermissionError, RuntimeError) as exc:
                    print(f"[kalva] Missing {pid} ({url}): {exc}")
                    kalva_missing.append(pid)

    fetched_at = time.time()
    for year in years:
        for num in range(1, problem_count(year) + 1):
            pid = problem_id(year, num)
            ev_path = EVANCHEN_DIR / f"IMO-{year}-notes.tex"
            ka_path = KALVA_DIR / f"{year}_p{num}.html"
            provenance[pid] = {
                "year": year,
                "problem_number": num,
                "evanchen_raw": str(ev_path.relative_to(REPO_ROOT)) if ev_path.exists() else None,
                "kalva_raw": str(ka_path.relative_to(REPO_ROOT)) if ka_path.exists() else None,
                "fetched_at": fetched_at,
            }

    PROVENANCE_RAW_PATH.write_text(
        json.dumps(provenance, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    no_ref = [
        pid
        for pid, info in sorted(provenance.items())
        if not info.get("evanchen_raw") and not info.get("kalva_raw")
    ]
    print(
        f"Raw solutions fetched: evanchen={len(evanchen_ok)}/{len([y for y in years if y >= 1997])} years, "
        f"kalva={len(kalva_ok)}/{sum(problem_count(y) for y in years if 1959 <= y <= 2003)} problems, "
        f"no_raw_ref={len(no_ref)}"
    )
    if no_ref:
        print("Problems with no raw reference:", ", ".join(no_ref))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch raw IMO solution references.")
    parser.add_argument(
        "--years",
        nargs="*",
        type=int,
        default=None,
        help="Optional subset of IMO years to fetch.",
    )
    parser.add_argument(
        "--delay",
        type=float,
        default=0.25,
        help="Per-host delay in seconds (default: 0.25).",
    )
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="Bypass the local HTTP cache.",
    )
    args = parser.parse_args()
    target_years = args.years if args.years else IMO_YEARS
    for y in target_years:
        if y not in IMO_YEARS:
            raise SystemExit(f"Invalid IMO year: {y}")
    return fetch_solutions(target_years, delay=args.delay, use_cache=not args.no_cache)


if __name__ == "__main__":
    raise SystemExit(main())
