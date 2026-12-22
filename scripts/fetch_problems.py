"""Fetch IMO problem statements (1959–2026, excl. 1980) into problems/YYYY/pX.tex."""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import (
    CACHE_DIR,
    IMO_YEARS,
    PROBLEMS_DIR,
    PoliteHttpClient,
    problem_count,
    problem_id,
)

PYTHAGORAS_IMO_JSON_URL = (
    "https://raw.githubusercontent.com/Eisatopon/"
    "national-olympiads-bank/main/IMO-problems.json"
)
PROVENANCE_PATH = CACHE_DIR / "provenance_problems.json"


IMAGE_URL_RE = re.compile(
    r"^(https?://\S+\.(?:png|jpg|jpeg|svg|pdf))$", re.IGNORECASE | re.MULTILINE
)


def normalize_statement(
    text: str, year: int, num: int, year_dir: Path, client: PoliteHttpClient
) -> tuple[str, List[str]]:
    """Normalize whitespace and localize any embedded image URLs into assets/."""
    cleaned = text.replace("\r\n", "\n").replace("\r", "\n").strip()
    assets: List[str] = []

    def _replace_url(match: re.Match[str]) -> str:
        url = match.group(1)
        ext = url.rsplit(".", 1)[-1].lower()
        idx = len(assets) + 1
        rel_asset = f"assets/p{num}_fig{idx}.{ext}"
        asset_path = year_dir / rel_asset
        asset_path.parent.mkdir(parents=True, exist_ok=True)
        asset_path.write_bytes(client.get_bytes(url))
        assets.append(f"problems/{year}/{rel_asset}")
        return f"\\includegraphics{{{rel_asset}}}"

    cleaned = IMAGE_URL_RE.sub(_replace_url, cleaned)
    return f"{cleaned}\n", assets


def fetch_problems(use_cache: bool = True) -> int:
    client = PoliteHttpClient()
    raw_text = client.get_text(PYTHAGORAS_IMO_JSON_URL, use_cache=use_cache)
    payload: Dict[str, Any] = json.loads(raw_text)

    years_by_num: Dict[int, Dict[str, Any]] = {}
    for entry in payload.get("years", []):
        yr = int(entry["year"])
        years_by_num[yr] = entry

    provenance: Dict[str, Dict[str, Any]] = {}
    written = 0
    missing: list[str] = []
    unexpected: list[str] = []
    fetched_at = time.time()

    for year in IMO_YEARS:
        expected_count = problem_count(year)
        entry = years_by_num.get(year)
        if entry is None:
            for num in range(1, expected_count + 1):
                missing.append(problem_id(year, num))
            continue

        problems_by_num: Dict[int, Dict[str, Any]] = {}
        for p in entry.get("problems", []):
            num = int(p["number"])
            if num < 1 or num > expected_count:
                unexpected.append(f"imo_{year}_p{num}")
            else:
                problems_by_num[num] = p

        year_dir = PROBLEMS_DIR / str(year)
        year_dir.mkdir(parents=True, exist_ok=True)

        for num in range(1, expected_count + 1):
            pid = problem_id(year, num)
            p = problems_by_num.get(num)
            if p is None or not str(p.get("problem", "")).strip():
                missing.append(pid)
                continue

            out_path = year_dir / f"p{num}.tex"
            normalized_text, assets = normalize_statement(
                str(p["problem"]), year, num, year_dir, client
            )
            out_path.write_text(normalized_text, encoding="utf-8")
            written += 1

            provenance[pid] = {
                "year": year,
                "problem_number": num,
                "day": p.get("day"),
                "statement_path": f"problems/{year}/p{num}.tex",
                "statement_source": "pythagoras.eisatopon.gr",
                "statement_url": f"https://pythagoras.eisatopon.gr/?c=imo&y={year}",
                "assets": assets,
                "raw_url": PYTHAGORAS_IMO_JSON_URL,
                "fetched_at": fetched_at,
            }

    PROVENANCE_PATH.parent.mkdir(parents=True, exist_ok=True)
    PROVENANCE_PATH.write_text(
        json.dumps(provenance, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )

    print(
        f"Fetched IMO problems: {written} written across {len(IMO_YEARS)} years; "
        f"missing={len(missing)}, unexpected={len(unexpected)}"
    )
    if missing:
        print("Missing:", ", ".join(missing))
    if unexpected:
        print("Unexpected:", ", ".join(unexpected))
    return 0 if not missing and not unexpected else 1


def main() -> int:
    parser = argparse.ArgumentParser(description="Fetch IMO problem statements.")
    parser.add_argument(
        "--no-cache",
        action="store_true",
        help="Bypass the local HTTP cache and fetch fresh data.",
    )
    args = parser.parse_args()
    return fetch_problems(use_cache=not args.no_cache)


if __name__ == "__main__":
    raise SystemExit(main())
