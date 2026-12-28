#!/usr/bin/env python3
"""Generate Figure 2: 3 x 4 flip lattice (11 tilings, 14 flips) and centered flat-row stacks for 3 x 6 and 3 x 8.

Output: lattice_and_flat_rows.png (7.0in x 2.6in, 300 DPI), three panels in one row.
Board data come from ../compute.py through figdata.py
(run: python3 figures/make_lattice_and_flat_rows.py).
"""
import argparse
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from matplotlib.ticker import MaxNLocator

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True  # keep the paper folder free of caches
sys.path.insert(0, str(HERE))
from figdata import flip_graph, mults, rectangle, row, width3_rows  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
BLUE_H = "#A9CCE3"
BLUE_V = "#1B4F72"
EDGE_C = "#85A9C4"
INK = "#1A1A1A"
MUTED = "#4A5568"


def draw_tiling(ax, tiling, x0, y0, scale=1.0, gap=0.08):
    for (r1, c1), (r2, c2) in tiling:
        x = x0 + min(c1, c2) * scale + gap * scale
        y = y0 + min(r1, r2) * scale + gap * scale
        w = (abs(c2 - c1) + 1 - 2 * gap) * scale
        h = (abs(r2 - r1) + 1 - 2 * gap) * scale
        face = BLUE_H if r1 == r2 else BLUE_V
        ax.add_patch(Rectangle((x, y), w, h, facecolor=face, edgecolor="white", lw=0.45, zorder=2))
    # Outer board frame
    ax.add_patch(Rectangle((x0, y0), 4 * scale, 3 * scale, facecolor="none", edgecolor=DARK_NAVY, lw=0.65, zorder=3))


def arrange(rdict, ts, edges):
    rows = {}
    for i, t in enumerate(ts):
        rows.setdefault(rdict[t], []).append(i)
    nbrs = {i: [] for i in range(len(ts))}
    for a, b in edges:
        nbrs[a].append(b)
        nbrs[b].append(a)
    width = max(len(v) for v in rows.values())
    for _ in range(10):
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
    return rows, pos, width


def draw_flat_stack(ax, k, S, title_str, show_widths=False):
    F = mults(S[k], k)
    blocks = [j for j in range(len(F) - 1, -1, -1) for _ in range(F[j])]
    centre = 2 * k - 1
    pal = ["#163A54", "#1B4F72", "#246088", "#3578A2", "#5191B7", "#74AACB", "#98C3DC", "#BDD9EA"]
    n_j = max(1, len(F) - 1)
    for lvl, j in enumerate(blocks):
        cidx = round((len(pal) - 1) * (1.0 - j / n_j))
        col = pal[cidx]
        for x in range(centre - j, centre + j + 1):
            ax.add_patch(Rectangle((x - 0.44, lvl + 0.05), 0.88, 0.88,
                                   facecolor=col, edgecolor="white", lw=0.45))
        if show_widths:
            ax.text(centre - j, lvl + 0.49, str(2 * j + 1), fontsize=6.4,
                    color="white" if cidx < 5 else INK, ha="center", va="center", fontweight="bold")
    counts = row(S[k], k)
    for x, v in enumerate(counts):
        ax.text(x, v + (0.28 if k == 3 else 0.5), str(v), ha="center", va="bottom",
                fontsize=7.0 if k == 3 else 6.6, fontweight="bold", color=INK)
    ax.set_xlim(-0.75, 4 * k - 1.25)
    ax.set_ylim(0, max(counts) + (1.6 if k == 3 else 3.2))
    ax.set_xticks(range(0, 4 * k - 1, 1 if k == 3 else 2))
    ax.yaxis.set_major_locator(MaxNLocator(integer=True, nbins=5))
    ax.tick_params(axis="both", labelsize=7.2, colors=INK, length=2.5)
    ax.set_ylabel("tilings $r_k$", fontsize=7.6, color=INK, labelpad=2)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)
    ax.set_title(title_str, fontsize=8.0, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)
    return counts, F


def main(argv=None):
    parser = argparse.ArgumentParser(description="Build lattice_and_flat_rows.png")
    parser.add_argument("-o", "--outfile",
                        default=str(Path(__file__).resolve().parent / "lattice_and_flat_rows.png"),
                        help="Output PNG path")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.65,
    })

    fig = plt.figure(figsize=(7.0, 2.6), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 3, width_ratios=[0.62, 1.0, 1.28],
                          left=0.005, right=0.995, top=0.875, bottom=0.155, wspace=0.17)

    # Panel A (left): full 3 x 4 flip lattice
    axA = fig.add_subplot(gs[0, 0])
    ts, rdict, edges, counts34 = flip_graph(rectangle(3, 4))
    rows, pos, width = arrange(rdict, ts, edges)
    sx, sy = 5.4, 4.6
    for a, b in edges:
        xa, ya = pos[a] * sx + 2.0, rdict[ts[a]] * sy + 3.0
        xb, yb = pos[b] * sx + 2.0, rdict[ts[b]] * sy
        axA.plot([xa, xb], [ya + 0.08, yb - 0.08], color=EDGE_C, lw=1.0, zorder=1)
    for i, t in enumerate(ts):
        draw_tiling(axA, t, pos[i] * sx, rdict[t] * sy, scale=1.0, gap=0.09)
    right = width * sx - 0.5
    for r in range(7):
        axA.text(right, r * sy + 1.5, f"$r_{r} = {counts34[r]}$", fontsize=7.2,
                 color=INK, fontweight="bold" if r == 3 else "normal", va="center", ha="left")
    # Legend swatches at bottom-left with clean spacing
    axA.add_patch(Rectangle((-0.2, -2.5), 1.3, 0.9, facecolor=BLUE_H, edgecolor=DARK_NAVY, lw=0.5))
    axA.text(1.4, -2.05, "horizontal", fontsize=6.8, color=INK, va="center")
    axA.add_patch(Rectangle((12.4, -2.5), 1.3, 0.9, facecolor=BLUE_V, edgecolor=DARK_NAVY, lw=0.5))
    axA.text(14.0, -2.05, "vertical", fontsize=6.8, color=INK, va="center")

    axA.set_xlim(-0.5, right + 6.2)
    axA.set_ylim(-3.2, 7 * sy - 0.8)
    axA.set_aspect("equal")
    axA.axis("off")
    axA.set_title("A. $3\\times 4$ flip lattice\n(11 tilings, 14 flips)",
                  fontsize=8.0, fontweight="bold", color=DARK_NAVY, loc="left", pad=3)

    # Panel B (top right): 3 x 6 centered flat-row stack
    S = width3_rows(4)
    axB = fig.add_subplot(gs[0, 1])
    c36, F3 = draw_flat_stack(axB, 3, S,
                              "B. $3\\times 6$ (41 tilings):\nrow widths 11, 9, 7, 5, 5, 3, 1",
                              show_widths=True)
    axB.set_xlabel("rank $k$", fontsize=7.6, color=INK, labelpad=2)

    # Panel C (bottom right): 3 x 8 centered flat-row stack
    axC = fig.add_subplot(gs[0, 2])
    c38, F4 = draw_flat_stack(axC, 4, S,
                              "C. $3\\times 8$ (153 tilings):\n21 centered flat rows",
                              show_widths=False)
    axC.set_xlabel("rank $k$ (up-flips above the lowest tiling)", fontsize=7.6, color=INK, labelpad=2)

    out = Path(args.outfile)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.0 x 2.6 in, 300 DPI)")
    print(f"Panel A: 3x4 counts = {counts34} (11 tilings, 14 flips)")
    print(f"Panel B: 3x6 counts = {c36}, F_(3,j) = {F3}")
    print(f"Panel C: 3x8 counts = {c38}, F_(4,j) = {F4}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
