"""Shared utilities for the IMO-dataset pipeline."""

from __future__ import annotations

import hashlib
import json
import time
from pathlib import Path
from typing import Dict, List, Optional
from urllib import error, parse, request, robotparser

REPO_ROOT = Path(__file__).resolve().parent.parent
PROBLEMS_DIR = REPO_ROOT / "problems"
DATA_DIR = REPO_ROOT / "data"
CACHE_DIR = REPO_ROOT / ".cache"
HTTP_CACHE_DIR = CACHE_DIR / "http"

# 1959..2026 excluding 1980 (67 editions total; 1980 IMO was cancelled).
IMO_YEARS: List[int] = [y for y in range(1959, 2027) if y != 1980]

DEFAULT_USER_AGENT = (
    "IMO-Dataset-Builder/1.0 (+https://github.com/vuhung16au/IMO-dataset)"
)


def problem_count(year: int) -> int:
    """Return the official number of problems for a given IMO year."""
    if year not in IMO_YEARS:
        raise ValueError(f"Invalid IMO year: {year}")
    return 7 if year in (1960, 1962) else 6


def problem_id(year: int, number: int) -> str:
    """Return canonical problem id, e.g. 'imo_1959_p1'."""
    return f"imo_{year}_p{number}"


def all_problem_ids() -> List[str]:
    """Return all 404 canonical problem IDs in chronological order."""
    ids: List[str] = []
    for year in IMO_YEARS:
        for num in range(1, problem_count(year) + 1):
            ids.append(problem_id(year, num))
    return ids


class PoliteHttpClient:
    """Rate-limited, disk-cached HTTP client that respects robots.txt."""

    def __init__(
        self,
        cache_dir: Path = HTTP_CACHE_DIR,
        delay_seconds: float = 1.0,
        user_agent: str = DEFAULT_USER_AGENT,
        timeout: int = 30,
        max_retries: int = 3,
    ) -> None:
        self.cache_dir = cache_dir
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        self.delay_seconds = delay_seconds
        self.user_agent = user_agent
        self.timeout = timeout
        self.max_retries = max_retries
        self._last_request_by_host: Dict[str, float] = {}
        self._robots_by_origin: Dict[str, Optional[robotparser.RobotFileParser]] = {}

    def _cache_paths(self, url: str) -> tuple[Path, Path]:
        key = hashlib.sha256(url.encode("utf-8")).hexdigest()
        return self.cache_dir / f"{key}.bin", self.cache_dir / f"{key}.meta.json"

    def _can_fetch(self, url: str) -> bool:
        parsed = parse.urlparse(url)
        origin = f"{parsed.scheme}://{parsed.netloc}"
        if origin not in self._robots_by_origin:
            rp = robotparser.RobotFileParser()
            robots_url = f"{origin}/robots.txt"
            try:
                req = request.Request(
                    robots_url, headers={"User-Agent": self.user_agent}
                )
                with request.urlopen(req, timeout=10) as resp:
                    lines = resp.read().decode("utf-8", errors="replace").splitlines()
                rp.parse(lines)
                self._robots_by_origin[origin] = rp
            except Exception:
                # If robots.txt is unavailable, allow fetch while still rate-limiting.
                self._robots_by_origin[origin] = None
        rp = self._robots_by_origin[origin]
        return True if rp is None else rp.can_fetch(self.user_agent, url)

    def _wait_rate_limit(self, host: str) -> None:
        last = self._last_request_by_host.get(host)
        if last is not None:
            elapsed = time.monotonic() - last
            if elapsed < self.delay_seconds:
                time.sleep(self.delay_seconds - elapsed)
        self._last_request_by_host[host] = time.monotonic()

    def get_bytes(self, url: str, use_cache: bool = True) -> bytes:
        """Fetch URL bytes with disk cache, robots.txt check, and backoff."""
        data_path, meta_path = self._cache_paths(url)
        if use_cache and data_path.exists():
            return data_path.read_bytes()

        if not self._can_fetch(url):
            raise PermissionError(f"Blocked by robots.txt: {url}")

        host = parse.urlparse(url).netloc
        last_exc: Optional[Exception] = None
        for attempt in range(self.max_retries):
            self._wait_rate_limit(host)
            req = request.Request(url, headers={"User-Agent": self.user_agent})
            try:
                with request.urlopen(req, timeout=self.timeout) as resp:
                    payload = resp.read()
                data_path.write_bytes(payload)
                meta_path.write_text(
                    json.dumps(
                        {
                            "url": url,
                            "status": getattr(resp, "status", 200),
                            "fetched_at": time.time(),
                        },
                        indent=2,
                    ),
                    encoding="utf-8",
                )
                return payload
            except (error.HTTPError, error.URLError, TimeoutError) as exc:
                last_exc = exc
                if isinstance(exc, error.HTTPError) and 400 <= exc.code < 500 and exc.code != 429:
                    raise
                time.sleep(min(2**attempt, 8))

        raise RuntimeError(f"Failed to fetch {url}: {last_exc}") from last_exc

    def get_text(
        self, url: str, encoding: str = "utf-8", use_cache: bool = True
    ) -> str:
        """Fetch URL decoded as text."""
        return self.get_bytes(url, use_cache=use_cache).decode(
            encoding, errors="replace"
        )
