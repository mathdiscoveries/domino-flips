#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero graphic (source canvas: 6.50in x 1.80in, 300 DPI).

Board data come from ../compute.py through figdata.py (run: python3 figures/make_hero.py).

Panels:
  A: 3 x 4 domino flip lattice (11 tilings, 14 flips, ranks 0..6: 1,1,2,3,2,1,1)
  B: 3 x 6 centered flat-row stack (41 tilings, widths 11,9,7,5,5,3,1)
  C: 40-square staircase dip (49, 48, 49 at ranks 12..14)
"""
import argparse
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

sys.dont_write_bytecode = True  # keep the paper folder free of caches
sys.path.insert(0, str(Path(__file__).resolve().parent))
from figdata import flip_graph, mults, rectangle, row, transfer_counts, width3_rows, young  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
BLUE_MID = "#3A7CA5"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"


def arrange_lattice(rank_dict, ts, edges):
    rows = {}
    for i, t in enumerate(ts):
        rows.setdefault(rank_dict[t], []).append(i)
    nbrs = {i: [] for i in range(len(ts))}
    for a, b in edges:
        nbrs[a].append(b)
        nbrs[b].append(a)
    width = max(len(v) for v in rows.values())
    for _ in range(8):
        pos = {}
        for row in rows.values():
            off = (width - len(row)) / 2.0
            for slot, i in enumerate(row):
                pos[i] = off + slot
        for row in rows.values():
            row.sort(key=lambda i: sum(pos[j] for j in nbrs[i]) / max(1, len(nbrs[i])))
    pos = {}
    for row in rows.values():
        off = (width - len(row)) / 2.0
        for slot, i in enumerate(row):
            pos[i] = off + slot
    return rows, pos


def main(argv=None):
    parser = argparse.ArgumentParser(description="Build hero_domino_flips.png")
    parser.add_argument("-o", "--outfile", default=str(Path(__file__).resolve().parent / "hero_domino_flips.png"),
                        help="Output PNG path")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.6,
    })

    # source canvas: 6.50in x 1.80in (~3.61:1) at 300 DPI
    fig = plt.figure(figsize=(6.50, 1.80), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, width_ratios=[1.02, 1.24, 1.24], left=0.025, right=0.985,
                          top=0.86, bottom=0.19, wspace=0.27)

    # --- Panel A: 3 x 4 flip lattice (11 tilings, 14 flips) ---
    axA = fig.add_subplot(gs[0, 0])
    ts, rdict, edges, counts34 = flip_graph(rectangle(3, 4))
    rows, pos = arrange_lattice(rdict, ts, edges)
    for a, b in edges:
        axA.plot([pos[a], pos[b]], [rdict[ts[a]], rdict[ts[b]]],
                 color="#7FA6C2", lw=0.95, zorder=1)
    for i, t in enumerate(ts):
        r = rdict[t]
        col = NAVY if r == 3 else (DARK_NAVY if r in (0, 6) else BLUE_MID)
        axA.scatter([pos[i]], [r], s=26, color=col, edgecolor="white", linewidth=0.6, zorder=3)
    for r in range(7):
        axA.text(2.45, r, f"{counts34[r]}", fontsize=8.0, color=INK,
                 fontweight="bold" if r == 3 else "normal", va="center", ha="left")
    axA.text(2.45, 6.65, "$r_k$", fontsize=8.0, color=MUTED, va="bottom", ha="left", fontweight="bold")
    axA.text(-0.38, 0.0, "0", fontsize=8.0, color=MUTED, va="center", ha="right")
    axA.text(-0.38, 3.0, "3", fontsize=8.0, color=MUTED, va="center", ha="right")
    axA.text(-0.38, 6.0, "6", fontsize=8.0, color=MUTED, va="center", ha="right")
    axA.text(-0.68, 3.0, "rank", fontsize=8.0, color=MUTED, rotation=90, va="center", ha="center")
    axA.set_xlim(-0.85, 2.95)
    axA.set_ylim(-0.65, 7.15)
    axA.axis("off")
    axA.set_title("A. $3\\times 4$ lattice (11 tilings)", fontsize=8.1,
                  fontweight="bold", color=DARK_NAVY, loc="left", pad=4)

    # --- Panel B: 3 x 6 centered flat-row stack (41 tilings) ---
    axB = fig.add_subplot(gs[0, 1])
    S = width3_rows(3)
    F3 = mults(S[3], 3)
    blocks = [j for j in range(len(F3) - 1, -1, -1) for _ in range(F3[j])]
    palette = ["#163A54", "#1B4F72", "#28668F", "#3A7CA5", "#5D96B8", "#8AB4CF"]
    centre = 5
    for lvl, j in enumerate(blocks):
        col = palette[min(j, len(palette) - 1)]
        for x in range(centre - j, centre + j + 1):
            axB.add_patch(Rectangle((x - 0.44, lvl + 0.06), 0.88, 0.86,
                                    facecolor=col, edgecolor="white", lw=0.45))
    c36 = row(S[3], 3)
    for x in (0, 2, 5, 8, 10):
        axB.text(x, c36[x] + 0.25, str(c36[x]), ha="center", va="bottom",
                 fontsize=8.0, fontweight="bold", color=INK)
    axB.set_xlim(-0.7, 10.7)
    axB.set_ylim(0, 8.9)
    axB.set_xticks([0, 2, 5, 8, 10])
    axB.set_yticks([0, 4, 7])
    axB.tick_params(axis="both", labelsize=8.0, length=2.5, pad=2, colors=INK)
    axB.set_xlabel("rank $k$", fontsize=8.0, color=INK, labelpad=2)
    axB.spines["top"].set_visible(False)
    axB.spines["right"].set_visible(False)
    axB.set_title("B. $3\\times 6$ flat rows (width 3)", fontsize=8.1,
                  fontweight="bold", color=DARK_NAVY, loc="left", pad=4)

    # --- Panel C: 40-square staircase dip (49, 48, 49) ---
    axC = fig.add_subplot(gs[0, 2])
    stair = (8, 7, 6, 6, 6, 6, 1)
    seq_bad = transfer_counts(young(stair))
    ks = list(range(9, 18))
    vals = [seq_bad[k] for k in ks]
    cols = [RED if k in (12, 13, 14) else "#8FA8BC" for k in ks]
    axC.bar(ks, vals, width=0.78, color=cols, edgecolor="none")
    for k, v in zip((12, 13, 14), (49, 48, 49)):
        axC.text(k, v + 0.7, str(v), ha="center", va="bottom",
                 fontsize=8.0, fontweight="bold", color=RED)
    axC.annotate("dip", xy=(13, 51.6), xytext=(13, 57.2),
                 fontsize=8.0, fontweight="bold", color=RED, ha="center", va="center",
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.9, shrinkA=2, shrinkB=1))
    axC.set_xlim(8.3, 17.7)
    axC.set_ylim(30, 61)
    axC.set_xticks([9, 11, 13, 15, 17])
    axC.set_yticks([30, 40, 50])
    axC.tick_params(axis="both", labelsize=8.0, length=2.5, pad=2, colors=INK)
    axC.set_xlabel("rank $k$ (40-sq. staircase)", fontsize=8.0, color=INK, labelpad=2)
    axC.spines["top"].set_visible(False)
    axC.spines["right"].set_visible(False)
    axC.set_title("C. Staircase dip (49, 48, 49)", fontsize=8.1,
                  fontweight="bold", color=RED, loc="left", pad=4)

    out = Path(args.outfile)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (source canvas 6.50 x 1.80 in, 300 DPI)")
    print(f"Panel A: 3x4 counts = {counts34} (11 tilings, 14 flips)")
    print(f"Panel B: 3x6 counts = {c36}, F_(3,j) = {F3}")
    print(f"Panel C: staircase (8,7,6,6,6,6,1) ranks 9..17 = {vals}, dip 12..14 = {seq_bad[12:15]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
