"""Normalize raw solution references into .cache/normalized_solutions/ staging drafts."""

from __future__ import annotations

import argparse
import html
import re
import sys
from pathlib import Path
from typing import Dict, List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.common import CACHE_DIR, IMO_YEARS, problem_count

RAW_SOLUTIONS_DIR = CACHE_DIR / "raw_solutions"
EVANCHEN_DIR = RAW_SOLUTIONS_DIR / "evanchen"
KALVA_DIR = RAW_SOLUTIONS_DIR / "kalva"
NORMALIZED_DIR = CACHE_DIR / "normalized_solutions"

# Single-argument macros mapped to standard LaTeX wrappers.
ONE_ARG_MACRO_MAP: Dict[str, str] = {
    "vocab": r"\emph",
    "ol": r"\overline",
    "ul": r"\underline",
    "wt": r"\widetilde",
    "wh": r"\widehat",
    "arc": r"\widehat",
    "ray": r"\overrightarrow",
    "seg": r"\overline",
    "opname": r"\operatorname",
}

# Single-argument macros with custom prefix/suffix formatting.
CUSTOM_ONE_ARG_MACROS: Dict[str, Tuple[str, str]] = {
    "abs": ("|", "|"),
    "floor": (r"\lfloor ", r" \rfloor"),
    "ceiling": (r"\lceil ", r" \rceil"),
    "cbrt": (r"\sqrt[3]{", "}"),
}

# Zero-argument macros mapped to standard LaTeX.
ZERO_ARG_MACROS: Dict[str, str] = {
    "dg": r"^\circ",
    "dang": r"\measuredangle",
    "eps": r"\varepsilon",
    "half": r"\frac{1}{2}",
    "inv": r"^{-1}",
    "CC": r"\mathbb{C}",
    "RR": r"\mathbb{R}",
    "ZZ": r"\mathbb{Z}",
    "NN": r"\mathbb{N}",
    "QQ": r"\mathbb{Q}",
    "cycsum": r"\sum_{\mathrm{cyc}}",
    "symsum": r"\sum_{\mathrm{sym}}",
    "cycprod": r"\prod_{\mathrm{cyc}}",
    "symprod": r"\prod_{\mathrm{sym}}",
    "lcm": r"\operatorname{lcm}",
    "ord": r"\operatorname{ord}",
    "pow": r"\operatorname{Pow}",
    "ts": r"\textstyle",
    "ds": r"\displaystyle",
    "ii": r"\item",
}

COMMENTARY_ENV_RE = re.compile(
    r"\\begin\{(remark\*?|moral)\}.*?\\end\{\1\}", re.DOTALL
)
ASY_TIKZ_RE = re.compile(
    r"\\begin\{(asy|tikzpicture)\}(.*?)\\end\{\1\}", re.DOTALL
)


def _find_matching_brace(text: str, open_idx: int) -> int:
    """Return index of matching '}' for '{' at open_idx, or -1 if unbalanced."""
    depth = 0
    i = open_idx
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def _replace_one_arg_macro(text: str, macro: str, prefix: str, suffix: str) -> str:
    pattern = re.compile(rf"\\{macro}(?![A-Za-z])")
    out: List[str] = []
    pos = 0
    while True:
        m = pattern.search(text, pos)
        if not m:
            out.append(text[pos:])
            break
        out.append(text[pos : m.start()])
        j = m.end()
        while j < len(text) and text[j].isspace():
            j += 1
        if j < len(text) and text[j] == "{":
            end_brace = _find_matching_brace(text, j)
            if end_brace != -1:
                inner = text[j + 1 : end_brace]
                out.append(f"{prefix}{inner}{suffix}")
                pos = end_brace + 1
                continue
        out.append(text[m.start() : m.end()])
        pos = m.end()
    return "".join(out)


def expand_evan_macros(text: str) -> str:
    """Expand evan.sty custom macros into standard LaTeX / AMS-LaTeX."""
    # Run a couple of passes for nested macros like \ol{\arc{AB}}.
    for _ in range(3):
        prev = text
        for macro, target in ONE_ARG_MACRO_MAP.items():
            text = _replace_one_arg_macro(text, macro, f"{target}{{", "}")
        for macro, (pref, suff) in CUSTOM_ONE_ARG_MACROS.items():
            text = _replace_one_arg_macro(text, macro, pref, suff)
        if text == prev:
            break

    for macro, replacement in ZERO_ARG_MACROS.items():
        text = re.sub(
            rf"\\{macro}(?![A-Za-z])",
            lambda _m, rep=replacement: rep,
            text,
        )

    text = re.sub(r"\\begin\{claim\*?\}", r"\\paragraph{Claim.}", text)
    text = re.sub(r"\\end\{claim\*?\}", "", text)
    return text


def split_evanchen_solutions(tex: str, year: int) -> Dict[int, str]:
    """Split an Evan Chen IMO-YYYY-notes.tex file into {problem_number: body}."""
    # Start searching after the solutions section if present.
    sol_start = re.search(r"\\section\*?\{Solutions[^}]*\}", tex, re.IGNORECASE)
    body = tex[sol_start.start() :] if sol_start else tex

    # Match headings like \subsection{IMO 2024/1...} or \subsection{Problem 1...}
    header_re = re.compile(
        rf"^\\(?:sub)*section\*?\{{[^}}]*(?:IMO\s*{year}\s*/\s*|Problem\s*)([1-7])\b[^}}]*\}}",
        re.MULTILINE,
    )
    matches = list(header_re.finditer(body))
    if not matches:
        return {}

    sections: Dict[int, str] = {}
    for idx, m in enumerate(matches):
        num = int(m.group(1))
        start = m.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(body)
        chunk = body[start:end]
        # Trim trailing \section{...} (e.g., \section{Solutions to Day 2}) or \end{document}
        next_sec = re.search(r"^\\(?:section\*?\{|\\end\{document\})", chunk, re.MULTILINE)
        if next_sec:
            chunk = chunk[: next_sec.start()]
        sections[num] = chunk.strip()
    return sections


def normalize_evanchen_year(year: int) -> Tuple[int, int]:
    raw_path = EVANCHEN_DIR / f"IMO-{year}-notes.tex"
    if not raw_path.exists():
        return 0, 0
    tex = raw_path.read_text(encoding="utf-8")
    sections = split_evanchen_solutions(tex, year)
    out_year_dir = NORMALIZED_DIR / str(year)
    assets_dir = out_year_dir / "assets"
    out_year_dir.mkdir(parents=True, exist_ok=True)

    written = 0
    asset_count = 0
    for num, chunk in sorted(sections.items()):
        cleaned = COMMENTARY_ENV_RE.sub("", chunk)

        fig_idx = 0

        def _extract_fig(match: re.Match[str]) -> str:
            nonlocal fig_idx, asset_count
            fig_idx += 1
            asset_count += 1
            env_name = match.group(1)
            ext = "asy" if env_name == "asy" else "tex"
            assets_dir.mkdir(parents=True, exist_ok=True)
            asset_name = f"s{num}_fig{fig_idx}.{ext}"
            (assets_dir / asset_name).write_text(
                match.group(0).strip() + "\n", encoding="utf-8"
            )
            return f"% [figure: assets/{asset_name}]"

        cleaned = ASY_TIKZ_RE.sub(_extract_fig, cleaned)
        cleaned = expand_evan_macros(cleaned)
        cleaned = re.sub(r"\n{3,}", "\n\n", cleaned).strip() + "\n"
        (out_year_dir / f"s{num}_evanchen.tex").write_text(cleaned, encoding="utf-8")
        written += 1
    return written, asset_count


def normalize_kalva_problem(year: int, num: int) -> bool:
    raw_path = KALVA_DIR / f"{year}_p{num}.html"
    if not raw_path.exists():
        return False
    raw_html = raw_path.read_text(encoding="utf-8", errors="replace")
    m = re.search(r"<b>\s*Solution\s*</b>(.*)", raw_html, re.IGNORECASE | re.DOTALL)
    body = m.group(1) if m else raw_html

    # Cut trailing Kalva footer/navigation.
    footer = re.search(r"<hr\b|&copy;|John Scholes|</BODY>", body, re.IGNORECASE)
    if footer:
        body = body[: footer.start()]

    body = re.sub(r"<br\s*/?>", "\n", body, flags=re.IGNORECASE)
    body = re.sub(r"</?p\b[^>]*>", "\n\n", body, flags=re.IGNORECASE)
    body = re.sub(r"<sup>(.*?)</sup>", r"^{\1}", body, flags=re.IGNORECASE | re.DOTALL)
    body = re.sub(r"<sub>(.*?)</sub>", r"_{\1}", body, flags=re.IGNORECASE | re.DOTALL)
    body = re.sub(r"<[^>]+>", "", body)
    body = html.unescape(body)
    body = body.replace("\xa0", " ")
    body = re.sub(r"\n{3,}", "\n\n", body).strip() + "\n"

    out_year_dir = NORMALIZED_DIR / str(year)
    out_year_dir.mkdir(parents=True, exist_ok=True)
    (out_year_dir / f"s{num}_kalva.tex").write_text(body, encoding="utf-8")
    return True


def main() -> int:
    parser = argparse.ArgumentParser(description="Normalize raw IMO solutions into .cache/.")
    parser.add_argument("--years", nargs="*", type=int, default=None)
    args = parser.parse_args()
    years = args.years if args.years else IMO_YEARS

    ev_written = 0
    ev_assets = 0
    ev_failed_years: List[int] = []
    ka_written = 0

    for year in years:
        if year >= 1997 and (EVANCHEN_DIR / f"IMO-{year}-notes.tex").exists():
            w, a = normalize_evanchen_year(year)
            ev_written += w
            ev_assets += a
            if w != problem_count(year):
                ev_failed_years.append(year)

        if 1959 <= year <= 2003:
            for num in range(1, problem_count(year) + 1):
                if normalize_kalva_problem(year, num):
                    ka_written += 1

    print(
        f"Normalized solutions: evanchen={ev_written} problems ({ev_assets} diagrams), "
        f"kalva={ka_written} problems"
    )
    if ev_failed_years:
        print("Evan Chen years with incomplete split:", ev_failed_years)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
