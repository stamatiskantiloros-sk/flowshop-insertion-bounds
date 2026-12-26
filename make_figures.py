#!/usr/bin/env python3
"""Generate clean vector SVG figures for flowshop-insertion-bounds.typ.

Zero external dependencies (Python 3.10+ standard library only).
Outputs:
  - fig1_layer_cake.svg: Side-by-side FMD vs RMD layer-cake weight-shift mechanism
  - fig2_prop2_landscape.svg: Four-parameter Proposition 2 escape-rise profile
  - fig3_regime_scaling.svg: Exact worst-case F/F* scaling across regimes (n = 2..20)
"""
from __future__ import annotations

from pathlib import Path

OUT = Path(__file__).resolve().parent / "figures"
OUT.mkdir(exist_ok=True)

FONT_SANS = "Helvetica Neue, Helvetica, Arial, sans-serif"
FONT_SERIF = "STIX Two Text, Georgia, serif"

# Refined academic print palette (high contrast, colorblind-safe)
INK = "#1a202c"
MUTED = "#4a5568"
LIGHT_GRID = "#e2e8f0"
BORDER = "#cbd5e0"
BLUE = "#1d4ed8"
BLUE_SOFT = "#dbeafe"
RED = "#b91c1c"
RED_SOFT = "#fee2e2"
TEAL = "#0f766e"
TEAL_SOFT = "#ccfbf1"
AMBER = "#b45309"
AMBER_SOFT = "#fef3c7"
BG = "#ffffff"


def write_fig1_layer_cake() -> None:
    """Side-by-side layer-cake weight comparison: FMD (bounded 7/5) vs RMD (unbounded n/2)."""
    w, h = 760, 290
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f'<rect width="{w}" height="{h}" fill="{BG}"/>',
        '<defs>',
        f'  <marker id="arr-red" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">',
        f'    <path d="M 0 1 L 10 5 L 0 9 z" fill="{RED}"/>',
        '  </marker>',
        f'  <marker id="arr-blue" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">',
        f'    <path d="M 0 1 L 10 5 L 0 9 z" fill="{BLUE}"/>',
        '  </marker>',
        '</defs>',
    ]

    # Divider between left (FMD) and right (RMD)
    svg.append(f'<line x1="380" y1="16" x2="380" y2="274" stroke="{BORDER}" stroke-width="1" stroke-dasharray="4,4"/>')

    # ---------------- LEFT PANEL: FMD (min a >= max b) ----------------
    svg.append(f'<text x="190" y="24" text-anchor="middle" font-family="{FONT_SANS}" font-size="12.5" font-weight="700" fill="{INK}">A. First-Machine Dominant (min a ≥ max b)</text>')
    svg.append(f'<text x="190" y="40" text-anchor="middle" font-family="{FONT_SANS}" font-size="10.2" fill="{MUTED}">Near-extremal shape: two large jobs (A and ≈2A) before tiny last job B</text>')

    # Horizontal bar chart of a-values in local min pi = (..., A, a_max, B) vs opt pi* = (..., B, a_max, A)
    # Show u-axis horizontally from 0 to 2A+delta, showing the three layer intervals (0,B], (B,A], (A, a_max]
    x0, y0 = 42, 212
    # u coordinates: 0 -> 42, B -> 64, A -> 188, a_max -> 312
    xB, xA, xMax = 64, 188, 312

    # Shaded layer bands
    svg.append(f'<rect x="{x0}" y="62" width="{xB - x0}" height="{y0 - 62}" fill="#f1f5f9"/>')
    svg.append(f'<rect x="{xB}" y="62" width="{xA - xB}" height="{y0 - 62}" fill="{RED_SOFT}" opacity="0.55"/>')
    svg.append(f'<rect x="{xA}" y="62" width="{xMax - xA}" height="{y0 - 62}" fill="{BLUE_SOFT}" opacity="0.55"/>')

    # Axes
    svg.append(f'<line x1="{x0}" y1="{y0}" x2="362" y2="{y0}" stroke="{INK}" stroke-width="1.2"/>')
    svg.append(f'<line x1="{x0}" y1="{y0}" x2="{x0}" y2="56" stroke="{INK}" stroke-width="1.2"/>')

    # Step curve of r(u) = #{i : a_i >= u}: n on (0,B], 2 on (B,A], 1 on (A,a_max]
    # y scale: r=0 -> 212, r=1 -> 180, r=2 -> 148, r=n -> 82
    y_r1, y_r2, y_rn = 180, 148, 82
    svg.append(
        f'<path d="M {x0} {y_rn} L {xB} {y_rn} L {xB} {y_r2} L {xA} {y_r2} L {xA} {y_r1} L {xMax} {y_r1} L {xMax} {y0}" '
        f'fill="none" stroke="{INK}" stroke-width="2.2"/>'
    )

    # Vertical dashed markers
    for xv, lbl in [
        (xB, "B"),
        (xA, "A"),
        (xMax, 'a<tspan dy="3" font-size="7.8" font-style="normal">max</tspan><tspan dy="-3"> ≈ 2A</tspan>'),
    ]:
        svg.append(f'<line x1="{xv}" y1="62" x2="{xv}" y2="{y0}" stroke="{MUTED}" stroke-width="0.9" stroke-dasharray="3,3"/>')
        svg.append(f'<text x="{xv}" y="{y0 + 15}" text-anchor="middle" font-family="{FONT_SERIF}" font-size="10.8" font-style="italic" fill="{INK}">{lbl}</text>')
    svg.append(f'<text x="{x0}" y="{y0 + 15}" text-anchor="middle" font-family="{FONT_SERIF}" font-size="10.8" fill="{INK}">0</text>')
    svg.append(f'<text x="364" y="{y0 + 4}" text-anchor="start" font-family="{FONT_SERIF}" font-size="10.8" font-style="italic" fill="{INK}">u</text>')

    # Y-axis ticks
    for yv, lbl in [(y_r1, "1"), (y_r2, "2"), (y_rn, "n")]:
        svg.append(f'<line x1="{x0 - 4}" y1="{yv}" x2="{x0}" y2="{yv}" stroke="{INK}" stroke-width="1"/>')
        svg.append(f'<text x="{x0 - 8}" y="{yv + 3.5}" text-anchor="end" font-family="{FONT_SERIF}" font-size="10.5" fill="{INK}">{lbl}</text>')
    svg.append(f'<text x="15" y="136" text-anchor="middle" transform="rotate(-90 15 136)" font-family="{FONT_SERIF}" font-size="11" font-style="italic" fill="{INK}">r(u)</text>')

    # Annotations inside FMD bands
    svg.append(f'<text x="{(xB + xA)/2:.0f}" y="82" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.8" font-weight="700" fill="{RED}">Gap band (B, A]</text>')
    svg.append(f'<text x="{(xB + xA)/2:.0f}" y="96" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{RED}">r(u) = 2: weight 5 vs 3</text>')
    svg.append(f'<text x="{(xB + xA)/2:.0f}" y="110" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{RED}">excess = +r(u) = +2</text>')

    svg.append(f'<text x="{(xA + xMax)/2:.0f}" y="82" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.8" font-weight="700" fill="{BLUE}">Barrier band (A, ∞)</text>')
    svg.append(f'<text x="{(xA + xMax)/2:.0f}" y="96" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{BLUE}">r(u) = 1: weight 2 in both</text>')
    svg.append(f'<text x="{(xA + xMax)/2:.0f}" y="110" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{BLUE}">local min ⇒ width ≥ A − B</text>')

    # Bottom takeaway FMD
    svg.append(f'<rect x="34" y="236" width="322" height="42" rx="4" fill="#f8fafc" stroke="{BORDER}" stroke-width="0.9"/>')
    svg.append(f'<text x="195" y="252" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.8" font-weight="700" fill="{INK}">Barrier job itself costs ≥ 2(A − B) inside F*</text>')
    svg.append(f'<text x="195" y="268" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.5" fill="{MUTED}">F / F* ≈ (5 + 2) / (3 + 2) = 7/5   (constant for all n)</text>')

    # ---------------- RIGHT PANEL: RMD (min b >= max a) ----------------
    rx0 = 422
    svg.append(f'<text x="570" y="24" text-anchor="middle" font-family="{FONT_SANS}" font-size="12.5" font-weight="700" fill="{INK}">B. Second-Machine Dominant (min b ≥ max a)</text>')
    svg.append(f'<text x="570" y="40" text-anchor="middle" font-family="{FONT_SANS}" font-size="10.2" fill="{MUTED}">Near-extremal shape: n − 2 tiny jobs block B* from displacing B₁ ≈ (n−1)B*</text>')

    # u coordinates: 0 -> 422, eps -> 432, B* -> 488, B1 -> 686
    rxE, rxBs, rxB1 = 432, 488, 686
    svg.append(f'<rect x="{rx0}" y="62" width="{rxBs - rx0}" height="{y0 - 62}" fill="{BLUE_SOFT}" opacity="0.55"/>')
    svg.append(f'<rect x="{rxBs}" y="62" width="{rxB1 - rxBs}" height="{y0 - 62}" fill="{RED_SOFT}" opacity="0.55"/>')

    # Axes
    svg.append(f'<line x1="{rx0}" y1="{y0}" x2="736" y2="{y0}" stroke="{INK}" stroke-width="1.2"/>')
    svg.append(f'<line x1="{rx0}" y1="{y0}" x2="{rx0}" y2="56" stroke="{INK}" stroke-width="1.2"/>')

    # Step curve of r(u) = #{i : b_i >= u}: n on (0, eps], 2 on (eps, B*], 1 on (B*, B1]
    svg.append(
        f'<path d="M {rx0} {y_rn} L {rxE} {y_rn} L {rxE} {y_r2} L {rxBs} {y_r2} L {rxBs} {y_r1} L {rxB1} {y_r1} L {rxB1} {y0}" '
        f'fill="none" stroke="{INK}" stroke-width="2.2"/>'
    )

    for xv, lbl in [
        (rxBs, "B*"),
        (rxB1, 'B<tspan dy="3" font-size="7.8" font-style="normal">1</tspan><tspan dy="-3"> ≈ (n−1)B*</tspan>'),
    ]:
        svg.append(f'<line x1="{xv}" y1="62" x2="{xv}" y2="{y0}" stroke="{MUTED}" stroke-width="0.9" stroke-dasharray="3,3"/>')
        svg.append(f'<text x="{xv}" y="{y0 + 15}" text-anchor="middle" font-family="{FONT_SERIF}" font-size="10.8" font-style="italic" fill="{INK}">{lbl}</text>')
    svg.append(f'<text x="{rx0}" y="{y0 + 15}" text-anchor="middle" font-family="{FONT_SERIF}" font-size="10.8" fill="{INK}">0</text>')
    svg.append(f'<text x="740" y="{y0 + 4}" text-anchor="start" font-family="{FONT_SERIF}" font-size="10.8" font-style="italic" fill="{INK}">u</text>')

    for yv, lbl in [(y_r1, "1"), (y_r2, "2"), (y_rn, "n")]:
        svg.append(f'<line x1="{rx0 - 4}" y1="{yv}" x2="{rx0}" y2="{yv}" stroke="{INK}" stroke-width="1"/>')
        svg.append(f'<text x="{rx0 - 8}" y="{yv + 3.5}" text-anchor="end" font-family="{FONT_SERIF}" font-size="10.5" fill="{INK}">{lbl}</text>')
    svg.append(f'<text x="395" y="136" text-anchor="middle" transform="rotate(-90 395 136)" font-family="{FONT_SERIF}" font-size="11" font-style="italic" fill="{INK}">r(u)</text>')

    # Annotations inside RMD bands
    svg.append(f'<text x="{(rx0 + rxBs)/2:.0f}" y="82" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.5" font-weight="700" fill="{BLUE}">Barrier</text>')
    svg.append(f'<text x="{(rx0 + rxBs)/2:.0f}" y="96" text-anchor="middle" font-family="{FONT_SANS}" font-size="8.8" fill="{BLUE}">(0, B*]</text>')
    svg.append(f'<text x="{(rx0 + rxBs)/2:.0f}" y="110" text-anchor="middle" font-family="{FONT_SANS}" font-size="8.8" fill="{BLUE}">n − r = n−2</text>')
    svg.append(f'<text x="{(rx0 + rxBs)/2:.0f}" y="123" text-anchor="middle" font-family="{FONT_SANS}" font-size="8.8" fill="{BLUE}">cost n+1</text>')

    svg.append(f'<text x="{(rxBs + rxB1)/2:.0f}" y="82" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.8" font-weight="700" fill="{RED}">Gap band (B*, B₁]  (width up to (n − 2)B*)</text>')
    svg.append(f'<text x="{(rxBs + rxB1)/2:.0f}" y="97" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{RED}">r(u) = 1: weight n in π vs weight 1 in π*</text>')
    svg.append(f'<text x="{(rxBs + rxB1)/2:.0f}" y="112" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" fill="{RED}">excess = +(n − 1) per unit, paid only 1 in F*</text>')

    svg.append(f'<rect x="414" y="236" width="322" height="42" rx="4" fill="#f8fafc" stroke="{BORDER}" stroke-width="0.9"/>')
    svg.append(f'<text x="575" y="252" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.8" font-weight="700" fill="{INK}">n − 2 tiny barrier jobs cost ≈ 0 inside F*</text>')
    svg.append(f'<text x="575" y="268" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.5" fill="{MUTED}">F / F* → (n² − n + 1) / (2n − 1) ~ n/2   (unbounded)</text>')

    svg.append('</svg>')
    (OUT / "fig1_layer_cake.svg").write_text("\n".join(svg), encoding="utf-8")


def write_fig2_prop2_landscape() -> None:
    """Schematic of the 4-parameter Proposition 2 landscape: Johnson descent, trap, barrier, swap, and tie reversal."""
    w, h = 720, 260
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f'<rect width="{w}" height="{h}" fill="{BG}"/>',
        '<defs>',
        f'  <marker id="a-ink" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 1 L10 5 L0 9z" fill="{INK}"/></marker>',
        f'  <marker id="a-red" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 1 L10 5 L0 9z" fill="{RED}"/></marker>',
        f'  <marker id="a-teal" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 1 L10 5 L0 9z" fill="{TEAL}"/></marker>',
        f'  <marker id="a-blue" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto"><path d="M0 1 L10 5 L0 9z" fill="{BLUE}"/></marker>',
        '</defs>',
    ]

    # Coordinates of 5 key orders (clean non-overlapping geometry)
    y_1324, y_1342, y_3142, y_3214, y_3412 = 46, 74, 126, 170, 220

    # Baseline dashed line at F(3214)
    svg.append(f'<line x1="48" y1="{y_3214}" x2="652" y2="{y_3214}" stroke="{BORDER}" stroke-width="1.1" stroke-dasharray="5,4"/>')
    svg.append(f'<text x="44" y="{y_3214 + 3.5}" text-anchor="end" font-family="{FONT_SERIF}" font-size="10" fill="{MUTED}">0</text>')

    # Y-axis
    svg.append(f'<line x1="48" y1="22" x2="48" y2="244" stroke="{INK}" stroke-width="1.1"/>')
    svg.append(f'<text x="16" y="132" text-anchor="middle" transform="rotate(-90 16 132)" font-family="{FONT_SANS}" font-size="10.2" fill="{INK}">Cost relative to trap: F(π) − F(3214)</text>')

    p1324 = (106, y_1324)
    p3214 = (256, y_3214)
    p3142 = (420, y_3142)
    p3412 = (584, y_3412)
    p1342 = (430, y_1342)

    # Greedy descent 1324 -> 3214
    svg.append(f'<line x1="{p1324[0]+18}" y1="{p1324[1]+14}" x2="{p3214[0]-18}" y2="{p3214[1]-14}" stroke="{INK}" stroke-width="2.2" marker-end="url(#a-ink)"/>')
    svg.append(f'<text x="128" y="128" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.4" font-weight="700" fill="{INK}">Unique best insertion</text>')
    svg.append(f'<text x="128" y="141" text-anchor="middle" font-family="{FONT_SERIF}" font-size="9.6" fill="{MUTED}">−(g + h + 2m)</text>')

    # Non-greedy monotone path 1324 -> 1342 -> 3412
    svg.append(f'<line x1="{p1324[0]+27}" y1="{p1324[1]+2}" x2="{p1342[0]-28}" y2="{p1342[1]-2}" stroke="{BLUE}" stroke-width="1.5" stroke-dasharray="5,3" marker-end="url(#a-blue)"/>')
    svg.append(f'<text x="278" y="42" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.1" fill="{BLUE}">Non-greedy insertion (−h)  /  reversed Johnson tie starts at 1342</text>')

    svg.append(f'<line x1="{p1342[0]+19}" y1="{p1342[1]+15}" x2="{p3412[0]-15}" y2="{p3412[1]-17}" stroke="{BLUE}" stroke-width="1.5" stroke-dasharray="5,3" marker-end="url(#a-blue)"/>')
    svg.append(f'<text x="536" y="114" text-anchor="start" font-family="{FONT_SANS}" font-size="9.1" fill="{BLUE}">1 insertion</text>')
    svg.append(f'<text x="536" y="127" text-anchor="start" font-family="{FONT_SERIF}" font-size="9.4" fill="{BLUE}">−(g + 2h + 2m)</text>')

    # Minimax escape path 3214 -> 3142 -> 3412
    svg.append(f'<line x1="{p3214[0]+24}" y1="{p3214[1]-7}" x2="{p3142[0]-27}" y2="{p3142[1]+7}" stroke="{RED}" stroke-width="2.0" marker-end="url(#a-red)"/>')
    svg.append(f'<line x1="{p3142[0]+22}" y1="{p3142[1]+13}" x2="{p3412[0]-22}" y2="{p3412[1]-13}" stroke="{RED}" stroke-width="2.0" marker-end="url(#a-red)"/>')
    svg.append(f'<text x="312" y="128" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.2" font-weight="700" fill="{RED}">Minimax rise +(m − h)</text>')

    # Direct pair exchange 3214 -> 3412
    svg.append(f'<line x1="{p3214[0]+26}" y1="{p3214[1]+4}" x2="{p3412[0]-28}" y2="{p3412[1]-4}" stroke="{TEAL}" stroke-width="2.1" marker-end="url(#a-teal)"/>')
    svg.append(f'<text x="394" y="219" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.4" font-weight="700" fill="{TEAL}">1 pair exchange (swap pos 2 &amp; 4): saves 2h</text>')

    # Vertical bracket indicators on right edge for m-h and 2h
    bx = 648
    svg.append(f'<line x1="{bx}" y1="{y_3142}" x2="{bx}" y2="{y_3214}" stroke="{RED}" stroke-width="1.3"/>')
    svg.append(f'<line x1="{bx-4}" y1="{y_3142}" x2="{bx+4}" y2="{y_3142}" stroke="{RED}" stroke-width="1.3"/>')
    svg.append(f'<line x1="{bx-4}" y1="{y_3214}" x2="{bx+4}" y2="{y_3214}" stroke="{RED}" stroke-width="1.3"/>')
    svg.append(f'<text x="{bx+8}" y="{(y_3142+y_3214)/2 + 3.5:.1f}" font-family="{FONT_SERIF}" font-size="10.5" font-weight="700" fill="{RED}">m − h</text>')

    svg.append(f'<line x1="{bx}" y1="{y_3214}" x2="{bx}" y2="{y_3412}" stroke="{TEAL}" stroke-width="1.3"/>')
    svg.append(f'<line x1="{bx-4}" y1="{y_3412}" x2="{bx+4}" y2="{y_3412}" stroke="{TEAL}" stroke-width="1.3"/>')
    svg.append(f'<text x="{bx+8}" y="{(y_3214+y_3412)/2 + 3.5:.1f}" font-family="{FONT_SERIF}" font-size="10.5" font-weight="700" fill="{TEAL}">2h</text>')

    # Nodes (drawn last on top)
    def node(pt, title, sub, fill, stroke, text_col, sub_pos="below"):
        cx, cy = pt
        svg.append(f'<rect x="{cx-26}" y="{cy-14}" width="52" height="28" rx="5" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>')
        svg.append(f'<text x="{cx}" y="{cy+4}" text-anchor="middle" font-family="Menlo, monospace" font-size="11.5" font-weight="700" fill="{text_col}">{title}</text>')
        if sub:
            dy = -19 if sub_pos == "above" else 24
            svg.append(f'<text x="{cx}" y="{cy+dy}" text-anchor="middle" font-family="{FONT_SANS}" font-size="8.9" fill="{MUTED}">{sub}</text>')

    node(p1324, "1324", "Johnson start", "#f8fafc", INK, INK, "above")
    node(p3214, "3214", "Strict trap (m &gt; h)", RED_SOFT, RED, RED, "below")
    node(p3142, "3142", "Cheapest exit", AMBER_SOFT, AMBER, AMBER, "below")
    node(p1342, "1342", "Reversed tie", BLUE_SOFT, BLUE, BLUE, "above")
    node(p3412, "3412", "Unique optimum", TEAL_SOFT, TEAL, TEAL, "below")

    svg.append('</svg>')
    (OUT / "fig2_prop2_landscape.svg").write_text("\n".join(svg), encoding="utf-8")


def write_fig3_regime_scaling() -> None:
    """Plot exact worst-case F/F* vs n (n = 2..20) comparing all regimes."""
    w, h = 720, 310
    ml, mr, mt, mb = 60, 225, 24, 46
    pw, ph = w - ml - mr, h - mt - mb

    n_min, n_max = 2, 20
    y_min, y_max = 1.0, 10.2

    def sx(n: float) -> float:
        return ml + (n - n_min) / (n_max - n_min) * pw

    def sy(y: float) -> float:
        return mt + ph - (y - y_min) / (y_max - y_min) * ph

    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">',
        f'<rect width="{w}" height="{h}" fill="{BG}"/>',
    ]

    # Grid lines
    for yv in [1, 2, 3, 4, 6, 8, 10]:
        yy = sy(yv)
        svg.append(f'<line x1="{ml}" y1="{yy:.1f}" x2="{ml+pw}" y2="{yy:.1f}" stroke="{LIGHT_GRID}" stroke-width="1"/>')
        svg.append(f'<text x="{ml-8}" y="{yy+3.5:.1f}" text-anchor="end" font-family="{FONT_SANS}" font-size="9.5" fill="{MUTED}">{yv}</text>')

    # Special tick at 7/5 = 1.4
    y75 = sy(1.4)
    svg.append(f'<line x1="{ml}" y1="{y75:.1f}" x2="{ml+pw}" y2="{y75:.1f}" stroke="{TEAL}" stroke-width="1" stroke-dasharray="2,3" opacity="0.5"/>')
    svg.append(f'<text x="{ml-8}" y="{y75+3.5:.1f}" text-anchor="end" font-family="{FONT_SERIF}" font-size="9.5" font-weight="700" fill="{TEAL}">7/5</text>')

    for nv in [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20]:
        xx = sx(nv)
        svg.append(f'<line x1="{xx:.1f}" y1="{mt}" x2="{xx:.1f}" y2="{mt+ph}" stroke="{LIGHT_GRID}" stroke-width="0.8"/>')
        svg.append(f'<text x="{xx:.1f}" y="{mt+ph+16}" text-anchor="middle" font-family="{FONT_SANS}" font-size="9.5" fill="{MUTED}">{nv}</text>')

    # Axes
    svg.append(f'<line x1="{ml}" y1="{mt+ph}" x2="{ml+pw}" y2="{mt+ph}" stroke="{INK}" stroke-width="1.2"/>')
    svg.append(f'<line x1="{ml}" y1="{mt}" x2="{ml}" y2="{mt+ph}" stroke="{INK}" stroke-width="1.2"/>')
    svg.append(f'<text x="{ml+pw/2:.1f}" y="{h-8}" text-anchor="middle" font-family="{FONT_SANS}" font-size="10.5" fill="{INK}">Number of jobs n</text>')
    svg.append(f'<text x="18" y="{mt+ph/2:.1f}" text-anchor="middle" transform="rotate(-90 18 {mt+ph/2:.1f})" font-family="{FONT_SANS}" font-size="10.5" fill="{INK}">Worst-case ratio  F / F*</text>')

    # Shaded band between 2 and 3 for RMD Johnson (|E1|=2)
    svg.append(f'<rect x="{sx(6):.1f}" y="{sy(3.0):.1f}" width="{sx(20)-sx(6):.1f}" height="{sy(2.0)-sy(3.0):.1f}" fill="{AMBER_SOFT}" opacity="0.35"/>')

    # Curve 1: RMD arbitrary local min supremum (n^2 - n + 1)/(2n - 1) for n = 2..20
    pts_rmd = [(n, (n * n - n + 1) / (2 * n - 1)) for n in range(2, 21)]
    d_rmd = " ".join(f"{'M' if i == 0 else 'L'} {sx(n):.1f} {sy(v):.1f}" for i, (n, v) in enumerate(pts_rmd))
    svg.append(f'<path d="{d_rmd}" fill="none" stroke="{RED}" stroke-width="2.2"/>')
    for n, v in pts_rmd:
        if n in (2, 3, 4, 5, 6, 10, 15, 20):
            svg.append(f'<circle cx="{sx(n):.1f}" cy="{sy(v):.1f}" r="3.2" fill="{RED}"/>')

    # Curve 2: RMD Johnson |E1|=2 upper bound = 3 (horizontal dashed from n=4..20)
    svg.append(f'<line x1="{sx(4):.1f}" y1="{sy(3.0):.1f}" x2="{sx(20):.1f}" y2="{sy(3.0):.1f}" stroke="{AMBER}" stroke-width="1.8" stroke-dasharray="6,4"/>')

    # Curve 3: RMD Johnson 2-move lower-bound family (2n-3)/n for n=6..20
    pts_rj = [(n, (2 * n - 3) / n) for n in range(6, 21)]
    d_rj = " ".join(f"{'M' if i == 0 else 'L'} {sx(n):.1f} {sy(v):.1f}" for i, (n, v) in enumerate(pts_rj))
    svg.append(f'<path d="{d_rj}" fill="none" stroke="{BLUE}" stroke-width="2.1"/>')
    for n, v in pts_rj:
        if n in (6, 8, 10, 13, 16, 20):
            svg.append(f'<circle cx="{sx(n):.1f}" cy="{sy(v):.1f}" r="3.0" fill="{BLUE}"/>')
    # Verified 6-job witness 1355/939 = 1.4430
    svg.append(f'<rect x="{sx(6)-3.5:.1f}" y="{sy(1355/939)-3.5:.1f}" width="7" height="7" fill="{BG}" stroke="{BLUE}" stroke-width="1.8"/>')

    # Curve 4: FMD supremum: 1 for n=2, 7/5 for n=3..20 (local min) / n=4..20 (Johnson)
    svg.append(f'<path d="M {sx(2):.1f} {sy(1.0):.1f} L {sx(3):.1f} {sy(1.4):.1f} L {sx(20):.1f} {sy(1.4):.1f}" fill="none" stroke="{TEAL}" stroke-width="2.2"/>')
    for n, v in [(2, 1.0), (3, 1.4), (4, 1.4), (10, 1.4), (20, 1.4)]:
        svg.append(f'<circle cx="{sx(n):.1f}" cy="{sy(v):.1f}" r="3.1" fill="{TEAL}"/>')

    # Direct right-hand legend (outside plot area, no overlap!)
    lx = ml + pw + 14
    def leg_item(y_pos, color, style, line1, line2=""):
        if style == "solid":
            svg.append(f'<line x1="{lx}" y1="{y_pos}" x2="{lx+20}" y2="{y_pos}" stroke="{color}" stroke-width="2.2"/>')
            svg.append(f'<circle cx="{lx+10}" cy="{y_pos}" r="2.8" fill="{color}"/>')
        elif style == "dashed":
            svg.append(f'<line x1="{lx}" y1="{y_pos}" x2="{lx+20}" y2="{y_pos}" stroke="{color}" stroke-width="1.8" stroke-dasharray="5,3"/>')
        else:
            svg.append(f'<rect x="{lx+6.5}" y="{y_pos-3.5}" width="7" height="7" fill="{BG}" stroke="{color}" stroke-width="1.8"/>')
        svg.append(f'<text x="{lx+26}" y="{y_pos+3.5}" font-family="{FONT_SANS}" font-size="9.5" font-weight="700" fill="{INK}">{line1}</text>')
        if line2:
            svg.append(f'<text x="{lx+26}" y="{y_pos+15.5}" font-family="{FONT_SANS}" font-size="8.7" fill="{MUTED}">{line2}</text>')

    leg_item(sy(9.5), RED, "solid", "RMD: any local min", "sup = (n²−n+1)/(2n−1) ~ n/2")
    leg_item(sy(6.8), AMBER, "dashed", "RMD Johnson (|E₁| = 2)", "proved upper bound &lt; 3")
    leg_item(sy(4.6), BLUE, "solid", "RMD Johnson (2 moves)", "family → (2n−3)/n → 2 (n ≥ 6)")
    leg_item(sy(2.8), BLUE, "square", "n = 6 integer witness", "1355/939 ≈ 1.443 &gt; 7/5")
    leg_item(sy(1.4), TEAL, "solid", "FMD: local min &amp; Johnson", "tight strict sup = 7/5 (n ≥ 4)")

    svg.append('</svg>')
    (OUT / "fig3_regime_scaling.svg").write_text("\n".join(svg), encoding="utf-8")


if __name__ == "__main__":
    write_fig1_layer_cake()
    write_fig2_prop2_landscape()
    write_fig3_regime_scaling()
    print("Generated 3 SVG figures in", OUT)
