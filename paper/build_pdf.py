#!/usr/bin/env python3
"""
Build the print-ready Dense-Plates Archival PDF for softspace-math v1.0.1.
Zero assert statements (safe under `python3 -B -O`).
"""

from __future__ import annotations

import base64
import html
import re
import shutil
import subprocess
import sys
from pathlib import Path

PAPER_DIR = Path(__file__).resolve().parent
CSS_PATH = PAPER_DIR / "dense_plates_preprint.css"
MD_PATH = PAPER_DIR / "SOFTSPACE_MATH_PREPRINT.md"
COVER_SVG = PAPER_DIR / "plates" / "cover_centerpiece.svg"
HTML_OUT = PAPER_DIR / "softspace_math_preprint_v1.0.1.html"
PDF_OUT = PAPER_DIR / "softspace_math_preprint_v1.0.1.pdf"


def data_uri_for(path: Path) -> str:
    raw = path.read_bytes()
    b64 = base64.b64encode(raw).decode("ascii")
    mime = "image/svg+xml" if path.suffix.lower() == ".svg" else "image/png"
    return f"data:{mime};base64,{b64}"


def render_inline_math(expr: str) -> str:
    s = expr.strip()
    rep = [
        (r"\mathbb{Z}", "ℤ"),
        (r"\mathbb{F}", "𝔽"),
        (r"\mathbb{C}", "ℂ"),
        (r"\mathbb{N}", "ℕ"),
        (r"\mathbb{O}", "𝕆"),
        (r"\mathcal{M}^\#", "ℳ#"),
        (r"\mathcal{M}", "ℳ"),
        (r"\langle", "⟨"),
        (r"\rangle", "⟩"),
        (r"\forall", "∀"),
        (r"\exists", "∃"),
        (r"\implies", "⇒"),
        (r"\mapsto", "↦"),
        (r"\to", "→"),
        (r"\times", "×"),
        (r"\cdot", "·"),
        (r"\quad", "\u2003"),
        (r"\text{and}", "and"),
        (r"\text{ and }", " and "),
        (r"\rtimes", "⋊"),
        (r"\le", "≤"),
        (r"\ge", "≥"),
        (r"\ne", "≠"),
        (r"\sim", "∼"),
        (r"\tau", "τ"),
        (r"\sigma", "σ"),
        (r"\rho", "ρ"),
        (r"\alpha", "α"),
        (r"\beta", "β"),
        (r"\Delta", "Δ"),
        (r"\partial", "∂"),
        (r"\bmod", " mod "),
        (r"\operatorname{Tr}", "Tr"),
        (r"\mathrm{PH}", "PH"),
        (r"\mathrm{sgn}", "sgn"),
        (r"\mathrm{softmax}", "softmax"),
        (r"\mathrm{tropical}", "tropical"),
        (r"\mathrm{lb}", "lb"),
        (r"\mathrm{pre}", "pre"),
        (r"\text{ on }", " on "),
        (r"\log", "log"),
        (r"\max", "max"),
    ]
    s = re.sub(r"\\mathbf\{([^}]+)\}", r"<strong>\1</strong>", s)
    for a, b in rep:
        s = s.replace(a, b)
    s = re.sub(r"\^\{([^}]+)\}", r"<sup>\1</sup>", s)
    s = re.sub(r"\^([A-Za-z0-9#+σ-]+)", r"<sup>\1</sup>", s)
    s = re.sub(r"_\{([^}]+)\}", r"<sub>\1</sub>", s)
    s = re.sub(r"_([A-Za-z0-9σ]+)", r"<sub>\1</sub>", s)
    s = s.replace("{", "").replace("}", "")
    return f'<span class="math">{s}</span>'


def inline_md(text: str) -> str:
    tokens = []

    def stash(html_frag: str) -> str:
        idx = len(tokens)
        tokens.append(html_frag)
        return f"\x00T{idx}\x00"

    text = re.sub(r"`([^`]+)`", lambda m: stash(f"<code>{html.escape(m.group(1))}</code>"), text)
    text = re.sub(r"\$([^$]+)\$", lambda m: stash(render_inline_math(m.group(1))), text)
    text = re.sub(
        r"\[([^\]]+)\]\((https?://[^)]+)\)",
        lambda m: stash(f'<a href="{html.escape(m.group(2))}">{html.escape(m.group(1))}</a>'),
        text,
    )
    text = html.escape(text)
    text = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", text)
    text = re.sub(r"\*([^*]+)\*", r"<em>\1</em>", text)
    for i, frag in enumerate(tokens):
        text = text.replace(f"\x00T{i}\x00", frag)
    return text


def md_to_html(md_text: str) -> str:
    lines = md_text.splitlines()
    out = []
    i = 0
    in_ul = False
    in_ol = False
    in_abstract = False
    in_refs = False
    skip_title = True

    def close_lists():
        nonlocal in_ul, in_ol
        if in_ul:
            out.append("</ul>")
            in_ul = False
        if in_ol:
            out.append("</ol>")
            in_ol = False

    while i < len(lines):
        line = lines[i]
        stripped = line.strip()

        if skip_title:
            if stripped == "## abstract":
                skip_title = False
                in_abstract = True
                out.append('<section class="abstract">')
                out.append("<h2>abstract</h2>")
            i += 1
            continue

        if stripped == "---":
            close_lists()
            if in_abstract:
                out.append("</section>")
                in_abstract = False
            i += 1
            continue

        if stripped.startswith("<figure"):
            close_lists()
            fig_lines = [line]
            while i + 1 < len(lines) and "</figure>" not in lines[i]:
                i += 1
                fig_lines.append(lines[i])
            fig_html = "\n".join(fig_lines)
            fig_html = re.sub(
                r'src="([^"]+)"',
                lambda m: f'src="{data_uri_for(PAPER_DIR / m.group(1))}"',
                fig_html,
            )
            out.append(fig_html)
            i += 1
            continue

        if stripped.startswith("$$") and stripped.endswith("$$") and len(stripped) > 4:
            close_lists()
            inner = stripped[2:-2].strip()
            out.append(f'<div class="math-display">{render_inline_math(inner)}</div>')
            i += 1
            continue

        if stripped.startswith("## "):
            close_lists()
            if in_abstract:
                out.append("</section>")
                in_abstract = False
            heading = stripped[3:].strip()
            if heading.lower() == "references":
                in_refs = True
                out.append('<section class="references">')
                out.append(f"<h2>{inline_md(heading)}</h2>")
            else:
                out.append(f"<h2>{inline_md(heading)}</h2>")
            i += 1
            continue

        if stripped.startswith("### "):
            close_lists()
            out.append(f"<h3>{inline_md(stripped[4:].strip())}</h3>")
            i += 1
            continue

        if stripped.startswith("|") and i + 1 < len(lines) and lines[i + 1].strip().startswith("|"):
            close_lists()
            hdr = [c.strip() for c in stripped.strip("|").split("|")]
            aligns = [c.strip() for c in lines[i + 1].strip().strip("|").split("|")]
            col_cls = [
                ' class="num"' if a.endswith(":") and not a.startswith(":") else ""
                for a in aligns
            ]
            out.append('<table class="keep"><thead><tr>')
            for idx, h in enumerate(hdr):
                cls = col_cls[idx] if idx < len(col_cls) else ""
                out.append(f"<th{cls}>{inline_md(h)}</th>")
            out.append("</tr></thead><tbody>")
            i += 2
            while i < len(lines) and lines[i].strip().startswith("|"):
                row = [c.strip() for c in lines[i].strip().strip("|").split("|")]
                out.append("<tr>")
                for idx, cell in enumerate(row):
                    cls = col_cls[idx] if idx < len(col_cls) else ""
                    out.append(f"<td{cls}>{inline_md(cell)}</td>")
                out.append("</tr>")
                i += 1
            out.append("</tbody></table>")
            continue

        if stripped.startswith("- "):
            if in_ol:
                out.append("</ol>")
                in_ol = False
            if not in_ul:
                out.append("<ul>")
                in_ul = True
            out.append(f"<li>{inline_md(stripped[2:].strip())}</li>")
            i += 1
            continue

        m_ol = re.match(r"^(\d+)\.\s+(.*)$", stripped)
        if m_ol:
            if in_ul:
                out.append("</ul>")
                in_ul = False
            if not in_ol:
                out.append("<ol>")
                in_ol = True
            out.append(f"<li>{inline_md(m_ol.group(2).strip())}</li>")
            i += 1
            continue

        if not stripped:
            close_lists()
            i += 1
            continue

        close_lists()
        if in_abstract and stripped.startswith("**keywords:**"):
            out.append(f'<p class="keywords">{inline_md(stripped)}</p>')
        else:
            out.append(f"<p>{inline_md(stripped)}</p>")
        i += 1

    close_lists()
    if in_refs:
        out.append("</section>")
    return "\n".join(out)


def build_html() -> str:
    css = CSS_PATH.read_text(encoding="utf-8")
    cover_uri = data_uri_for(COVER_SVG)
    body_html = md_to_html(MD_PATH.read_text(encoding="utf-8"))

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>softspace-math — aquarius lab · merlin numa</title>
<style>
{css}
</style>
</head>
<body>

<section class="cover-page">
  <div class="cover-parchment">
    <div class="cover-frame-outer">
      <div class="cover-frame-inner">
        <div class="cover-header">
          <p class="cover-kicker">aquarius lab &middot; research monograph</p>
          <h1 class="cover-title">softspace-math</h1>
          <div class="cover-rule"></div>
          <p class="cover-subtitle">computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates across group theory, ramsey theory, bilinear rank, quantum error correction, and discrete geometry</p>
        </div>

        <div class="cover-artwork-wrap">
          <img class="cover-artwork" src="{cover_uri}" alt="softspace-math geometric plate">
        </div>

        <div class="cover-footer">
          <div class="cover-byline">
            <p class="cover-author">merlin numa</p>
            <p class="cover-org">aquarius lab</p>
          </div>
          <div class="cover-epigraph-block">
            <p class="cover-epigraph">May I remind you again this is a dream, and in dreams you can do anything you darn please.</p>
          </div>
          <div class="cover-links">
            <div class="cover-links-row">
              <a href="https://aquariuslab.org/">aquariuslab.org</a>
              <span>&middot;</span>
              <a href="https://github.com/aquariuslab">github.com/aquariuslab</a>
              <span>&middot;</span>
              <a href="https://github.com/colonytech/softspace-math">github.com/colonytech/softspace-math</a>
            </div>
            <div class="cover-links-row">
              <a href="https://github.com/libdense/softspace-math">github.com/libdense/softspace-math</a>
              <span>&middot;</span>
              <a href="https://x.com/merlin_numa">@merlin_numa</a>
              <span>&middot;</span>
              <a href="https://x.com/aquariuslab">@aquariuslab</a>
            </div>
          </div>
        </div>
      </div>
    </div>
  </div>
</section>

<article class="preprint">
  <header class="title-banner">
    <p class="kicker">aquarius lab research monograph &middot; v1.0.1</p>
    <h1>softspace-math: computer-assisted proofs, constructive bounds, and pure-kernel lean 4.37.1 certificates</h1>
    <p class="subtitle">49 standalone lean 4.37.1 proof modules (1,635 declarations, 0 sorry, 0 custom axioms) and 60 independently replayed constructive witnesses</p>
    <p class="authors"><strong>aquarius lab</strong> &middot; <strong>merlin numa</strong> (aquarius lab)</p>
    <div class="meta-links">
      <a href="https://aquariuslab.org/">aquariuslab.org</a>
      <a href="https://github.com/aquariuslab">github.com/aquariuslab</a>
      <a href="https://github.com/colonytech/softspace-math">github.com/colonytech/softspace-math</a>
      <a href="https://github.com/libdense/softspace-math">github.com/libdense/softspace-math</a>
      <a href="https://github.com/libdense/hyperfactored-ipr">github.com/libdense/hyperfactored-ipr</a>
      <a href="https://github.com/libdense/softspace-local-ai">github.com/libdense/softspace-local-ai</a>
      <a href="https://x.com/merlin_numa">@merlin_numa</a>
      <a href="https://x.com/aquariuslab">@aquariuslab</a>
      <span>apache-2.0 license &middot; december 2026</span>
    </div>
  </header>

  {body_html}

  <footer class="colophon">
    published by <strong>aquarius lab</strong> (<a href="https://aquariuslab.org/">https://aquariuslab.org/</a> &middot; <a href="https://github.com/aquariuslab">https://github.com/aquariuslab</a> &middot; <a href="https://x.com/aquariuslab">@aquariuslab</a>) &middot; merlin numa (<a href="https://x.com/merlin_numa">@merlin_numa</a>) &middot; source &amp; proof archive: <a href="https://github.com/libdense/softspace-math">https://github.com/libdense/softspace-math</a> &middot; paired monographs: <a href="https://github.com/libdense/hyperfactored-ipr">hyperfactor-ipr</a> &middot; <a href="https://github.com/libdense/softspace-local-ai">softspace-local-ai</a> &middot; licensed under the <strong>apache license, version 2.0</strong>. reproducible via <code>python3 -B -O scripts/verify_all.py</code>.
  </footer>
</article>

</body>
</html>
"""


def find_browser() -> str:
    for cand in ("chromium", "chromium-browser", "google-chrome", "google-chrome-stable"):
        p = shutil.which(cand)
        if p:
            return p
    raise RuntimeError("No Chromium/Chrome binary found for PDF rendering")


def main() -> int:
    html_str = build_html()
    HTML_OUT.write_text(html_str, encoding="utf-8")
    print(f"Wrote {HTML_OUT}")

    browser = find_browser()
    cmd = [
        browser,
        "--headless",
        "--disable-gpu",
        "--no-sandbox",
        "--no-pdf-header-footer",
        f"--print-to-pdf={PDF_OUT}",
        str(HTML_OUT),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not PDF_OUT.exists():
        print(res.stderr, file=sys.stderr)
        return 1

    pdf_bytes = PDF_OUT.read_bytes()
    required = [
        b"https://aquariuslab.org/",
        b"https://github.com/libdense/softspace-math",
        b"https://github.com/libdense/hyperfactored-ipr",
        b"https://github.com/libdense/softspace-local-ai",
        b"https://www.amazon.com/dp/B0H86L5Y1B",
        b"https://x.com/merlin_numa",
    ]
    for url in required:
        if url not in pdf_bytes:
            print(f"ERROR: missing link annotation {url!r} in PDF", file=sys.stderr)
            return 2

    print(f"Wrote {PDF_OUT} ({len(pdf_bytes)} bytes)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
