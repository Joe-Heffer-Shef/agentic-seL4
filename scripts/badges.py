"""Draw the badges at the top of the README as SVG files.

scripts/progress.py calls this with the project's headline figures. The badges
are files in the repository, so showing them needs no badge service.
"""

from __future__ import annotations

import math
from html import escape

WIDTH, HEIGHT = 264, 68
GOOD, LIMIT, BAD, TRACK = "#2dd4a7", "#f5b041", "#ff6b6b", "#2b3a55"
FONT = "-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans',Helvetica,Arial,sans-serif"


def ring(radius: float, parts: list[tuple[float, str]]) -> str:
    """A ring whose arcs cover the given shares of the circle, in order from the top."""
    length = 2 * math.pi * radius
    circle = f'<circle cx="36" cy="34" r="{radius:g}" fill="none" stroke-width="5"'
    out = [f'{circle} stroke="{TRACK}"/>']
    start = 0.0
    for share, colour in parts:
        if share > 0:
            out.append(f'{circle} stroke="{colour}" stroke-dasharray="{share * length:.2f} {length:.2f}" '
                       f'stroke-dashoffset="{-start * length:.2f}" transform="rotate(-90 36 34)"/>')
        start += share
    return "\n".join(out)


def badge(rings: list[list[tuple[float, str]]], figure: str, label: str, detail: str) -> str:
    """One badge: a ring for each result, the figure, what it counts, and what limits it."""
    drawn = "\n".join(ring(22 - 7 * i, parts) for i, parts in enumerate(rings))
    figure, label, detail = escape(figure), escape(label), escape(detail)
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{HEIGHT}" viewBox="0 0 {WIDTH} {HEIGHT}" role="img" aria-label="{figure} {label}, {detail}">
<title>{figure} {label}, {detail}</title>
<rect x="0.5" y="0.5" width="{WIDTH - 1}" height="{HEIGHT - 1}" rx="10" fill="#111c33" stroke="{TRACK}"/>
{drawn}
<g font-family="{FONT}">
<text x="72" y="27" font-size="20" font-weight="700" fill="#ffffff">{figure}</text>
<text x="72" y="43" font-size="12" font-weight="600" fill="#dbe4f5">{label}</text>
<text x="72" y="58" font-size="11" fill="#9fb0cf">{detail}</text>
</g>
</svg>
"""
