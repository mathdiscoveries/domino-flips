"""Board data for the three data figures, taken from the bundled checker.

``make_hero.py`` (banner), ``make_lattice_and_flat_rows.py`` (Figure 2)
and ``make_staircase_vs_rectangles.py`` (Figure 3) import their board data
from ``../compute.py`` (the hermetic replay of Section 4.1) through this
module, so they need no file outside ``paper/`` and
no ``PYTHONPATH``. ``make_discovery_architecture.py`` (Figure 1) does not
import this module: it is standalone and prints the archived census
totals of Table 2 and Section 4.3 as literals.
Bytecode caches are not written, keeping the paper folder clean.
"""

# Standard Library
import sys
from pathlib import Path

sys.dont_write_bytecode = True
PAPER_DIR = Path(__file__).resolve().parent.parent
if str(PAPER_DIR) not in sys.path:
    sys.path.insert(0, str(PAPER_DIR))

# First Party
from compute import closed_form  # noqa: E402
from compute import flip_lattice  # noqa: E402
from compute import lattice_counts  # noqa: E402
from compute import mults  # noqa: E402
from compute import rect_counts  # noqa: E402
from compute import rectangle  # noqa: E402
from compute import row  # noqa: E402
from compute import transfer_counts  # noqa: E402
from compute import young  # noqa: E402

__all__ = [
    'flip_graph', 'mults', 'rect_counts', 'rectangle', 'row',
    'transfer_counts', 'width3_rows', 'young',
]


def flip_graph(cells):
    """Tilings, ranks, upward flip edges and rank counts of a board.

    Each tiling is a frozenset of dominoes ``((r1, c1), (r2, c2))``; the
    rank is keyed by tiling and the edges are index pairs into the list.
    Raises if the brute-force lattice is not graded from a unique bottom.
    """
    lat = flip_lattice(cells)
    counts, graded = lattice_counts(lat)
    if len(lat['bottoms']) != 1 or not graded:
        raise AssertionError('flip lattice is not graded from one bottom')
    order = lat['order']
    tilings = [
        frozenset((order[i], order[j]) for i, j in enumerate(t) if i < j)
        for t in lat['tilings']
    ]
    rank = {t: lat['rank'][i] for i, t in enumerate(tilings)}
    return tilings, rank, list(lat['edges']), counts


def width3_rows(kmax):
    """Laurent polynomials S_0 .. S_kmax of the width-3 boards."""
    out, _, _ = closed_form(kmax)
    return out
