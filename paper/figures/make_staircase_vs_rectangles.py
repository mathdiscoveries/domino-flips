#!/usr/bin/env python3
"""Generate Figure 3: 40-square staircase dip vs unimodal 5 x 6 and bulk log-concavity curvature.

Output: staircase_vs_rectangles.png (7.0in x 2.85in, 300 DPI). Board data come from
../compute.py through figdata.py (run: python3 figures/make_staircase_vs_rectangles.py).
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
from figdata import rect_counts, transfer_counts, young  # noqa: E402

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
BLUE_MID = "#3A7CA5"
GOLD = "#C28B0C"
GREEN = "#1E6B45"
RED = "#A62626"
MUTED = "#4A5568"
INK = "#1A1A1A"


def draw_shape_inset(ax, cells, bounds):
    sub = ax.inset_axes(bounds)
    for r, c in cells:
        face = "#A9CCE3" if (r + c) % 2 == 0 else "white"
        sub.add_patch(Rectangle((c, r), 1, 1, facecolor=face, edgecolor=DARK_NAVY, lw=0.45))
    w = max(c for _, c in cells) + 1
    h = max(r for r, _ in cells) + 1
    sub.set_xlim(-0.25, w + 0.25)
    sub.set_ylim(-0.25, h + 0.25)
    sub.set_aspect("equal")
    sub.axis("off")


def main(argv=None):
    parser = argparse.ArgumentParser(description="Build staircase_vs_rectangles.png")
    parser.add_argument("-o", "--outfile",
                        default=str(Path(__file__).resolve().parent / "staircase_vs_rectangles.png"),
                        help="Output PNG path")
    args = parser.parse_args(argv)

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": MUTED,
        "axes.linewidth": 0.65,
    })

    fig, (axA, axB) = plt.subplots(1, 2, figsize=(7.0, 2.85), dpi=300, facecolor="white",
                                   gridspec_kw={"width_ratios": [1.05, 1.05], "wspace": 0.28,
                                                "left": 0.08, "right": 0.972, "top": 0.87, "bottom": 0.17})

    # --- Panel A: Staircase (8,7,6,6,6,6,1) central dip vs unimodal 5 x 6 ---
    stair = (8, 7, 6, 6, 6, 6, 1)
    cells_stair = young(stair)
    seq_stair = transfer_counts(cells_stair)
    seq_56 = rect_counts(5, 6)

    ks = list(range(len(seq_stair)))
    cols = [RED if k in (12, 13, 14) else "#8EA8BE" for k in ks]
    axA.bar(ks, seq_stair, width=0.82, color=cols, edgecolor="none", label="staircase (8,7,6,6,6,6,1)")
    axA.set_xlim(-0.8, 26.8)
    axA.set_ylim(0, 62)
    axA.set_xticks(range(0, 27, 4))
    axA.set_yticks([0, 20, 40, 60])
    axA.tick_params(axis="both", labelsize=7.8, colors=INK)
    axA.set_xlabel("rank $k$ (580 tilings, ranks 0–26)", fontsize=8.2, color=INK)
    axA.set_ylabel("tilings $r_k$", fontsize=8.2, color=INK)
    axA.spines["top"].set_visible(False)
    axA.spines["right"].set_visible(False)
    axA.set_title("A. 40-square staircase: dip 49, 48, 49",
                  fontsize=8.4, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)

    # Annotate central dip cleanly above bars 12..14
    axA.annotate("ranks 12–14:\n49, 48, 49", xy=(13, 48.8), xytext=(19.0, 55.2),
                 fontsize=7.6, fontweight="bold", color=RED, ha="center", va="center",
                 arrowprops=dict(arrowstyle="->", color=RED, lw=0.9, shrinkA=2, shrinkB=2,
                                 connectionstyle="arc3,rad=0.16"))
    axA.text(26.2, 16.0, "$5\\times 6$ has same\nmax rank 26,\npeaks at 119\n(0 dips)",
             fontsize=7.0, color=NAVY, ha="right", va="bottom",
             bbox=dict(boxstyle="round,pad=0.25", facecolor="#EDF3F7", edgecolor="#A6BCCB", lw=0.6))
    draw_shape_inset(axA, cells_stair, [0.02, 0.56, 0.27, 0.40])

    # --- Panel B: Curvature ratio r_k^2 / (r_{k-1} r_{k+1}) for 6x6, 8x8, 10x10 ---
    boards = [
        (6, NAVY, "-", "6×6 (min bulk 1.0186)"),
        (8, BLUE_MID, "--", "8×8 (min bulk 1.0144)"),
        (10, GOLD, "-.", "10×10 (min bulk 1.0064)"),
    ]
    axB.axhline(1.0, color=RED, linestyle=":", linewidth=0.95, zorder=1)
    axB.text(0.50, 0.992, "log-concave threshold = 1.0", fontsize=7.0, color=RED,
             ha="center", va="top")

    receipt_lines = []
    all_ys = []
    for side, col, ls, lbl in boards:
        seq = rect_counts(side, side)
        R = len(seq) - 1
        mx = max(seq)
        xs = [k / R for k in range(1, R)]
        ys = [(seq[k] * seq[k]) / (seq[k - 1] * seq[k + 1]) for k in range(1, R)]
        bulk_ratios = [ys[i] for i in range(len(ys)) if seq[i + 1] >= mx / 4]
        min_bulk = min(bulk_ratios)
        receipt_lines.append(f"{side}x{side}: R={R}, min_bulk={min_bulk:.5f}, "
                             f"ratio range {min(ys):.4f}..{max(ys):.4f}")
        all_ys.extend(ys)
        axB.plot(xs, ys, color=col, linestyle=ls, linewidth=1.35, label=lbl, zorder=3)

    y_lo, y_hi = 0.92, 1.12
    axB.set_xlim(0.0, 1.0)
    axB.set_ylim(y_lo, y_hi)
    # Label the zoom so the display window is not read as the data range.
    axB.text(0.50, 0.9265,
             f"axis zoomed to {y_lo:.2f}\u2013{y_hi:.2f}\n"
             f"data span {min(all_ys):.2f}\u2013{max(all_ys):.2f}, ends clipped",
             fontsize=6.4, color=MUTED, ha="center", va="bottom", linespacing=1.15,
             bbox=dict(boxstyle="round,pad=0.2", facecolor="white", edgecolor="#D6DEE5", lw=0.5))
    axB.set_xticks([0.0, 0.25, 0.50, 0.75, 1.0])
    axB.set_yticks([0.92, 0.96, 1.00, 1.04, 1.08, 1.12])
    axB.tick_params(axis="both", labelsize=7.8, colors=INK)
    axB.set_xlabel("normalized rank $k / R$", fontsize=8.2, color=INK)
    axB.set_ylabel("curvature $r_k^2 / (r_{k-1} r_{k+1})$", fontsize=8.2, color=INK)
    axB.spines["top"].set_visible(False)
    axB.spines["right"].set_visible(False)
    axB.legend(loc="upper center", frameon=True, facecolor="white", edgecolor="#D6DEE5",
               fontsize=7.0, handlelength=2.1, borderpad=0.35)
    axB.set_title("B. Square boards: log-concave in bulk",
                  fontsize=8.4, fontweight="bold", color=DARK_NAVY, loc="left", pad=6)

    out = Path(args.outfile)
    fig.savefig(out, dpi=300, facecolor="white")
    plt.close(fig)
    print(f"wrote {out.name} (7.0 x 2.85 in, 300 DPI)")
    print(f"Panel A: staircase (8,7,6,6,6,6,1) sum={sum(seq_stair)}, ranks 12..14={seq_stair[12:15]}; 5x6 max={max(seq_56)}")
    for line in receipt_lines:
        print(f"Panel B: {line}")
    print(f"Panel B: y-axis zoomed to {y_lo:.2f}..{y_hi:.2f}; data range {min(all_ys):.4f}..{max(all_ys):.4f}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
