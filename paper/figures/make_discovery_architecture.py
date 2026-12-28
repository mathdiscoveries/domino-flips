#!/usr/bin/env python3
"""Generate the proof and verification schematic, Figure 1.

The canvas is 11.2 x 3.65 in; the PNG is cropped to its content at 300 DPI.

Run: python3 figures/make_discovery_architecture.py (Matplotlib only; no board data).

Uses flat borderless status tags (never outlined clickable-looking pills or 'Open' buttons).
"""
import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.image import imread
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Rectangle

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
GOLD = "#9A6F0A"
AMBER_BG = "#FDF6E7"
MUTED = "#4A5568"
RULE = "#A6BCCB"
INK = "#1A1A1A"


def draw_card(ax, x, y, w, h, title, lines, accent, bg="#FFFFFF"):
    box = FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0.008,rounding_size=0.018",
                         facecolor=bg, edgecolor=accent, linewidth=0.95)
    ax.add_patch(box)
    ax.add_patch(Rectangle((x + 0.001, y + 0.002), 0.007, h - 0.004,
                           facecolor=accent, edgecolor="none"))
    ax.text(x + 0.016, y + h - 0.025, title, fontsize=8.4, fontweight="bold",
            color=accent, va="top", ha="left")
    yy = y + h - 0.090
    step = (h - 0.115) / max(len(lines), 1)
    for line in lines:
        ax.text(x + 0.016, yy, line, fontsize=7.6, color=INK, va="top", ha="left")
        yy -= step


def draw_tag(ax, x, y, w, h, text, fg, bg):
    # Flat borderless tag (no border, no clickable button styling)
    ax.add_patch(Rectangle((x, y), w, h, facecolor=bg, edgecolor="none"))
    ax.text(x + w / 2, y + h / 2, text, fontsize=7.4, fontweight="bold",
            color=fg, va="center", ha="center")


def main(argv=None):
    parser = argparse.ArgumentParser(description="Build discovery_architecture.png")
    parser.add_argument("-o", "--outfile",
                        default=str(Path(__file__).resolve().parent / "discovery_architecture.png"),
                        help="Output PNG path")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    })

    fig, ax = plt.subplots(figsize=(11.2, 3.65), dpi=300, facecolor="white")
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")

    headers = [
        (0.010, 0.275, "1. Problem & Contrast"),
        (0.315, 0.365, "2. Proof & Verification Routes"),
        (0.710, 0.280, "3. Status by Width & Scope"),
    ]
    for x, w, label in headers:
        ax.add_patch(Rectangle((x, 0.905), w, 0.080, facecolor=DARK_NAVY, edgecolor="none"))
        ax.text(x + w / 2, 0.945, label, fontsize=8.8, fontweight="bold",
                color="white", va="center", ha="center")

    # Column 1
    draw_card(ax, 0.010, 0.485, 0.275, 0.380, "Flip Lattice $L(m, n)$", [
        "Domino tilings of $m\\times n$ ($mn$ even)",
        "$2\\times 2$ flips by chessboard rule",
        "Rank $k$ = up-flips above bottom",
        "Question: is $(r_0, \\dots, r_R)$ unimodal?",
    ], NAVY, bg=TINT)

    draw_card(ax, 0.010, 0.045, 0.275, 0.380, "Non-Rectangular Failures", [
        "40-sq. staircase $(8,7,6,6,6,6,1)$:",
        "580 tilings; dip $49, 48, 49$ (Lean 4)",
        "76-sq. staircase: dips $77, 76, 77$ (replay)",
        "Archived: 1,194 of 2,173,011 shapes dip",
    ], MUTED, bg="#FAFBFD")

    # Column 2
    draw_card(ax, 0.315, 0.595, 0.365, 0.270, "Route A: Pure-Kernel Lean 4 (326 decls)", [
        "Prop. 2: $L(3,2k) \\cong L_k \\cong J(P_k)$; $D_k = u V_{k-1}(c)$",
        "Lem. 3: UM-words, $\\Phi$, $f_{k,j} \\geq 0$; Thm. 1: $3\\times 2k, 2k\\times 3$",
        "Props. 4–5: palindromy, obstructions, worked & 40-sq.",
    ], GREEN, bg=GREEN_BG)

    draw_card(ax, 0.315, 0.305, 0.365, 0.250, "Route B: Exact Replay (compute.py)", [
        "40,544 tilings ($3\\times 2$..$3\\times 16$); 29,678 words ($2\\leq k\\leq 8$)",
        "DP to $k = 60$; 44 companions; 76-sq. staircase",
        "Sylvester, Stanton, Proctor; 3/3 controls caught",
    ], DARK_NAVY, bg="#FFFFFF")

    draw_card(ax, 0.315, 0.045, 0.365, 0.220, "Route C: Archived Multi-Program Census", [
        "Sweeps 1\u20133: 376 distinct boards ($16\\times 16$ A004003)",
        "Blind re-review: 5,097 boards, $m,n\\geq 4$, to $4\\times 2000$",
    ], GOLD, bg=AMBER_BG)

    # Column 3: aligned rows with flat borderless tags (right-aligned, generous gap)
    rows = [
        (0.700, "Width $m = 2$ (fences)", "In print", NAVY, TINT, "Kantarcı Oğuz–Ravichandran (2023)"),
        (0.485, "Width $m = 3$ & Core", "Lean 4", GREEN, GREEN_BG, "5/5 main: Thm. 1, Props. 2,4,5, Lem. 3"),
        (0.270, "Replay & census", "External", GOLD, AMBER_BG, "Prop. 7: no dip in tested rectangles"),
        (0.055, "Widths $m \\geq 4$", "Unsettled", MUTED, PANEL, "Conj. 6 (not counted in Lean claim share)"),
    ]
    for y, title, tag, fg, bg, sub in rows:
        ax.add_patch(FancyBboxPatch((0.710, y), 0.280, 0.175,
                                    boxstyle="round,pad=0.006,rounding_size=0.015",
                                    facecolor="white", edgecolor=RULE, linewidth=0.8))
        ax.text(0.720, y + 0.125, title, fontsize=8.0, fontweight="bold", color=INK, va="center", ha="left")
        ax.text(0.720, y + 0.048, sub, fontsize=7.2, color=MUTED, va="center", ha="left")
        draw_tag(ax, 0.903, y + 0.095, 0.080, 0.062, tag, fg, bg)

    arrow_kw = dict(arrowstyle="-|>,head_length=5,head_width=3", color=RULE, lw=1.15)
    for y0, y1 in [(0.68, 0.73), (0.58, 0.44), (0.24, 0.65), (0.22, 0.39)]:
        ax.add_patch(FancyArrowPatch((0.292, y0), (0.310, y1), **arrow_kw))
    for y0, y1 in [(0.73, 0.57), (0.43, 0.36), (0.17, 0.33), (0.14, 0.14)]:
        ax.add_patch(FancyArrowPatch((0.687, y0), (0.705, y1), **arrow_kw))

    out = Path(args.outfile)
    fig.savefig(out, dpi=300, facecolor="white", bbox_inches="tight", pad_inches=0.04)
    plt.close(fig)
    height, width = imread(out).shape[:2]
    print(f"wrote {out.name} ({width} x {height} px, {width / 300:.2f} x {height / 300:.2f} in at 300 DPI, "
          "cropped from a canvas of 11.2 x 3.65 in)")
    print("tiers shown: In print (width 2), Lean 4 (5/5 main: width 3, obstructions, worked & 40-sq. staircase), External (Prop. 7 replay and archived census, no dip in tested rectangles), Unsettled (width >= 4)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
