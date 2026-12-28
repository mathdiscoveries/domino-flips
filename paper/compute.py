"""Exact finite checks for domino flips on rectangles and Young diagrams.

Hermetic replay for Draft 5 of the domino-flips manuscript. The script
reads no manuscript file and no network resource. It rebuilds every worked
flip lattice by brute force and by a column-sweep transfer matrix, checks
the width-3 slice bijection, the generating function and the hexagon poset,
exhausts the signed-matching and reflection-involution arguments on small
sizes, runs the event-free dynamic program, replays the companion
rectangles, the Sylvester and Stanton benchmarks, the code in Box 1 and
three negative-mutation controls. Through `ouropen_emit.Emitter` it writes
the values that the manuscript prints with these checks, the rows of Table 1
and the result of every check to `numbers.json`, and it prints one summary
line. The archived census counts of the manuscript are not recomputed here.
"""

from __future__ import annotations

# Standard Library
from collections import deque
from decimal import ROUND_HALF_EVEN, Decimal
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd

# First Party
from ouropen_emit import Emitter

# Search parameters (not results).
KMAX = 60            # width-3 closed form, DP and log-concavity range
K_BIJECTION = 8      # brute-force slice bijection on 3 x 2 .. 3 x 2K
K_MATRIX = 10        # transfer matrix vs closed form on 3 x 2 .. 3 x 2K
K_MATCHINGS = 5      # exhaustive signed matchings, k = 1 .. K
K_WORDS = 8          # exhaustive reflection involution, k = 2 .. K
K_TABLE = 7          # rows of the f_{k,j} table, k = 2 .. K
K_POSET = 6          # order ideals of P_k against L_k, k = 1 .. K
K_PAIRS = 4          # pairwise lattice and order checks, k = 1 .. K
K_PROCTOR = 5        # vertex-labelling equations of P_k, k = 2 .. K
COMPANION_M = (2, 8)     # companion rectangles 2 <= m <= 8, m <= n <= 12
COMPANION_N = 12
SQUARES = (2, 4, 6, 8, 10, 12)
BULK_SQUARES = (6, 8, 10, 12)
BULK_FRACTION = Fraction(1, 4)
STAIR40 = (8, 7, 6, 6, 6, 6, 1)
STAIR76 = (9, 8, 7, 6, 6, 6, 6, 6, 6, 5, 5, 3, 2, 1)
STANTON = (8, 8, 4, 4)
WORKED = ((2, 3), (3, 2), (3, 4), (4, 4), (3, 6), (3, 8), (4, 6))
TABLE_BOARDS = ((2, 3), (3, 4), (3, 6), (3, 8), (4, 4), (4, 5), (4, 6),
                (5, 6), (6, 6), (8, 8))


# Values recorded in numbers.json for the replay log but not typeset in the
# manuscript; the numbers audit treats them as auxiliary.
AUXILIARY = frozenset({
    'S3_blocks', 'S4_blocks', 'bulk_fail_boards', 'k_matrix',
    'idx_top_minus1_4x6', 'k_table', 'mid_3x4', 'square_tops',
    'st40_rows', 'st40_seq',
    'st76_bottom_row', 'st76_dip_low', 'st76_dip_mid', 'st76_dip_peak',
    'st76_rows', 'st76_seq', 'st76_top', 'st76_top_row',
    *(f'f_row_{k}' for k in range(2, K_TABLE + 1)),
    *(f'lc_{x}_{k}' for x in ('a', 'b', 'left') for k in (2, 3, 4)),
    *(f'{x}_{m}x{n}' for x in ('flips', 'seq', 'tilings', 'top')
      for m, n in WORKED
      if (x, m, n) not in {('flips', 3, 4), ('seq', 3, 4), ('seq', 3, 6),
                           ('seq', 3, 8), ('tilings', 3, 4),
                           ('tilings', 3, 6), ('tilings', 3, 8),
                           ('top', 4, 4), ('top', 4, 6)}),
})


class PaperEmitter(Emitter):
    """Emitter that flags the AUXILIARY replay-record values."""

    def emit(self, key, value, **kw):
        kw.setdefault('auxiliary', key in AUXILIARY)
        return super().emit(key, value, **kw)


# ---------------------------------------------------------------------------
# Boards, tilings and flip lattices
# ---------------------------------------------------------------------------

def rectangle(m, n):
    """Cells (r, c) of the m x n rectangle (m rows, n columns)."""
    return frozenset((r, c) for r in range(m) for c in range(n))


def young(parts):
    """Young diagram with parts[r] cells in row r, counted bottom-up."""
    return frozenset((r, c) for r, p in enumerate(parts) for c in range(p))


def is_blue(r, c):
    """Chessboard colouring with the bottom-left cell (0, 0) blue."""
    return (r + c) % 2 == 0


def enumerate_tilings(cells):
    """All domino tilings of a finite cell set as partner tuples.

    Cells are taken in column-major order; a profile (first free cell,
    covered cells beyond it) that cannot be completed is remembered so
    that no dead end is explored twice.
    """
    order = sorted(cells, key=lambda x: (x[1], x[0]))
    index = {cell: i for i, cell in enumerate(order)}
    up_nb = [index.get((r + 1, c), -1) for r, c in order]
    right_nb = [index.get((r, c + 1), -1) for r, c in order]
    size = len(order)
    mate = [-1] * size
    out, dead = [], set()

    def rec(i, covered):
        while i < size and covered >> i & 1:
            i += 1
        if i == size:
            out.append(tuple(mate))
            return True
        key = (i, covered >> i)
        if key in dead:
            return False
        found = False
        for j in (up_nb[i], right_nb[i]):
            if j >= 0 and not covered >> j & 1:
                mate[i], mate[j] = j, i
                found |= rec(i + 1, covered | 1 << i | 1 << j)
                mate[i] = mate[j] = -1
        if not found:
            dead.add(key)
        return found

    rec(0, 0)
    return order, index, out


def flip_lattice(cells, corrupt=None):
    """Brute-force flip lattice of a board.

    Returns the cell order, the tilings, the linear score psi of each
    tiling, the upward flip edges, the bottom tilings (no downward flip)
    and BFS ranks from the bottom. `corrupt` reverses the orientation of
    the 2 x 2 block with that lower-left cell (a negative control).
    """
    order, index, tilings = enumerate_tilings(cells)
    pos = {t: i for i, t in enumerate(tilings)}
    blocks = []
    for (r, c), a in index.items():
        b, cc, d = (r, c + 1), (r + 1, c), (r + 1, c + 1)
        if b in index and cc in index and d in index:
            up_hv = is_blue(r, c) != (corrupt == (r, c))
            blocks.append((a, index[b], index[cc], index[d], up_hv))
    psi = []
    for t in tilings:
        score = 0
        for i, j in enumerate(t):
            r, c = order[i]
            if order[j] == (r + 1, c):
                score += -c if is_blue(r, c) else c
        psi.append(score)
    up_edges, has_down = [], [False] * len(tilings)
    psi_ok = True
    for ti, t in enumerate(tilings):
        for a, b, cc, d, up_hv in blocks:
            if t[a] == b and t[cc] == d:
                new, up = list(t), up_hv
                new[a], new[cc], new[b], new[d] = cc, a, d, b
            elif t[a] == cc and t[b] == d:
                new, up = list(t), not up_hv
                new[a], new[b], new[cc], new[d] = b, a, d, cc
            else:
                continue
            tj = pos[tuple(new)]
            if up:
                up_edges.append((ti, tj))
                psi_ok &= psi[tj] - psi[ti] == 1
            else:
                has_down[ti] = True
    bottoms = [i for i, flag in enumerate(has_down) if not flag]
    rank = {}
    if len(bottoms) == 1:
        nbrs = [[] for _ in tilings]
        for a, b in up_edges:
            nbrs[a].append(b)
        rank[bottoms[0]] = 0
        queue = deque(bottoms)
        while queue:
            a = queue.popleft()
            for b in nbrs[a]:
                if b not in rank:
                    rank[b] = rank[a] + 1
                    queue.append(b)
    return {
        'order': order, 'tilings': tilings, 'psi': psi, 'edges': up_edges,
        'bottoms': bottoms, 'rank': rank, 'psi_ok': psi_ok,
    }


def lattice_counts(lat):
    """Rank counts of a graded flip lattice, checking BFS against psi."""
    base = lat['psi'][lat['bottoms'][0]]
    counts = [0] * (max(lat['psi']) - base + 1)
    for i, p in enumerate(lat['psi']):
        counts[p - base] += 1
    graded = (len(lat['rank']) == len(lat['tilings']) and all(
        lat['rank'][i] == p - base for i, p in enumerate(lat['psi'])))
    return counts, graded


BITS = 96   # bits per packed coefficient (any tiling count here < 2^80)


def transfer_counts(cells):
    """Rank counts by a column-sweep transfer matrix on psi.

    A state is the set of later cells already covered (a bitmask over
    the column-major cell order). Its weight polynomial sum_T q^psi(T)
    is packed into one integer, BITS bits per exponent, after shifting
    exponents by the bound `off` on |psi| of a partial tiling, so that
    multiplying by q^s is a bit shift and adding polynomials is integer
    addition.
    """
    order = sorted(cells, key=lambda x: (x[1], x[0]))
    index = {cell: i for i, cell in enumerate(order)}
    off = sum(c for r, c in order)
    states = {0: 1 << (BITS * off)}
    for i, (r, c) in enumerate(order):
        up = index.get((r + 1, c), -1)
        right = index.get((r, c + 1), -1)
        bit = 1 << i
        shift = BITS * c
        nxt = {}
        for state, poly in states.items():
            if state & bit:
                key = state ^ bit
                nxt[key] = nxt.get(key, 0) + poly
                continue
            if up >= 0 and not state >> up & 1:
                key = state | 1 << up
                moved = poly >> shift if is_blue(r, c) else poly << shift
                nxt[key] = nxt.get(key, 0) + moved
            if right >= 0:
                key = state | 1 << right
                nxt[key] = nxt.get(key, 0) + poly
        states = nxt
    poly = states.get(0, 0)
    mask = (1 << BITS) - 1
    coeffs = []
    while poly:
        coeffs.append(poly & mask)
        poly >>= BITS
    lo = next(e for e, v in enumerate(coeffs) if v)
    return coeffs[lo:]


@lru_cache(maxsize=None)
def rect_counts(m, n):
    """Rank counts of m x n, sweeping columns of the shorter height."""
    if m > n:
        return tuple(rect_counts(n, m)[::-1])
    return tuple(transfer_counts(rectangle(m, n)))


def is_unimodal(seq):
    k = 0
    while k + 1 < len(seq) and seq[k] <= seq[k + 1]:
        k += 1
    while k + 1 < len(seq) and seq[k] >= seq[k + 1]:
        k += 1
    return k + 1 >= len(seq)


def dips(seq):
    """Indices k at which seq rises again after having fallen."""
    out, fallen = [], False
    for k in range(1, len(seq)):
        if seq[k] < seq[k - 1]:
            fallen = True
        elif seq[k] > seq[k - 1] and fallen:
            out.append(k)
    return out


def is_log_concave(seq):
    return all(seq[i] ** 2 >= seq[i - 1] * seq[i + 1]
               for i in range(1, len(seq) - 1))


# ---------------------------------------------------------------------------
# Width-3 algebra: Laurent polynomials, closed form, slice code, poset
# ---------------------------------------------------------------------------

def lp_mul(a, b):
    out = {}
    for e1, v1 in a.items():
        for e2, v2 in b.items():
            out[e1 + e2] = out.get(e1 + e2, 0) + v1 * v2
    return {e: v for e, v in out.items() if v}


def lp_add(a, b, sign=1):
    out = dict(a)
    for e, v in b.items():
        out[e] = out.get(e, 0) + sign * v
    return {e: v for e, v in out.items() if v}


def flat_row(j):
    """The centred flat row [2j + 1] = q^-j + ... + q^j."""
    return {e: 1 for e in range(-j, j + 1)}


U = {1: 1, -1: 1}
C = {2: 1, 1: 1, -1: 1, -2: 1}
FIVE = flat_row(2)


def closed_form(kmax):
    """S_0..S_kmax and D_0..D_kmax with D_k = u V_{k-1}(c)."""
    V = [{0: 1}, dict(C)]
    while len(V) < kmax:
        V.append(lp_add(lp_mul(C, V[-1]), V[-2], -1))
    S, D = [{0: 1}], [{0: 1}]
    for k in range(1, kmax + 1):
        D.append(lp_mul(U, V[k - 1]))
        S.append(lp_add(S[-1], D[-1]))
    return S, D, V


def row(poly, k):
    return [poly.get(e, 0) for e in range(-(2 * k - 1), 2 * k)]


def mults(poly, k):
    """Flat-row multiplicities a_j - a_{j+1} for j = 0 .. 2k - 1."""
    return [poly.get(j, 0) - poly.get(j + 1, 0) for j in range(2 * k)]


def block_sum(m):
    out = {}
    for j, x in enumerate(m):
        out = lp_add(out, {e: x * v for e, v in flat_row(j).items()})
    return out


def matrix_states(kmax):
    """(S_k^0, S_k^+, S_k^-) = T^k (1, 0, 0)^T for k = 0 .. kmax."""
    s0, sp, sm = {0: 1}, {}, {}
    out = [(s0, sp, sm)]
    for _ in range(kmax):
        tot = lp_add(lp_add(s0, sp), sm)
        s0, sp, sm = (tot, lp_add(lp_mul({1: 1}, tot), lp_mul({2: 1}, sp)),
                      lp_add(lp_mul({-1: 1}, tot), lp_mul({-2: 1}, sm)))
        out.append((s0, sp, sm))
    return out


ODD_CODE = {0b111: 0, 0b001: -1, 0b100: 1}
EVEN_CODE = {0b000: 0, 0b110: -1, 0b011: 1}


def code_reader(order, k):
    """Return a function sending a 3 x 2k tiling to its crossing code.

    Line x separates column x - 1 from column x; the rows in which it is
    crossed by horizontal dominoes form a bit pattern (bit r = row r).
    """
    index = {cell: i for i, cell in enumerate(order)}
    pairs = [[(index[(r, x - 1)], index[(r, x)], 1 << r) for r in range(3)]
             for x in range(1, 2 * k)]
    tables = [ODD_CODE if x % 2 else EVEN_CODE for x in range(1, 2 * k)]

    def read(mate):
        return tuple(tables[x].get(
            sum(bit for i, j, bit in line if mate[i] == j), None)
            for x, line in enumerate(pairs))

    return read


def slice_lattice(k):
    """L_k: v_p != 0 at even p forces v_{p-1} = v_p = v_{p+1}."""
    n = 2 * k - 1
    out = set()

    def rec(prefix):
        p = len(prefix) + 1
        if p > n:
            out.add(tuple(prefix))
            return
        if p % 2:
            vals = (prefix[-1],) if p > 1 and prefix[-1] else (-1, 0, 1)
        else:
            vals = (0,) if prefix[-1] == 0 else (0, prefix[-1])
        for x in vals:
            rec(prefix + [x])

    rec([])
    return out


def hexagon_poset(k):
    """Cover relations of P_k on elements ('b', p), ('t', p)."""
    n = 2 * k - 1
    less = set()
    for p in range(1, n + 1):
        less.add((('b', p), ('t', p)))
    for p in range(2, n, 2):
        for q in (p - 1, p + 1):
            less.add((('b', p), ('b', q)))
            less.add((('t', q), ('t', p)))
    elems = [(s, p) for p in range(1, n + 1) for s in 'bt']
    above = {x: {x} for x in elems}
    changed = True
    while changed:
        changed = False
        for x, y in less:
            for z in list(above[y]):
                if z not in above[x]:
                    above[x].add(z)
                    changed = True
    covers = set()
    for x in elems:
        for y in above[x] - {x}:
            if not any(z not in (x, y) and z in above[x] and y in above[z]
                       for z in elems):
                covers.add((x, y))
    return elems, above, covers


def down_sets(elems, above):
    """All order ideals, by inclusion choices along a linear extension."""
    below = {x: {y for y in elems if x in above[y] and y != x}
             for x in elems}
    order = sorted(elems, key=lambda x: len(below[x]))
    out = []

    def rec(i, chosen):
        if i == len(order):
            out.append(frozenset(chosen))
            return
        x = order[i]
        rec(i + 1, chosen)
        if below[x] <= chosen:
            rec(i + 1, chosen | {x})

    rec(0, frozenset())
    return out


def ideal_of(v):
    out = set()
    for p, x in enumerate(v, start=1):
        if x >= 0:
            out.add(('b', p))
        if x == 1:
            out.add(('t', p))
    return frozenset(out)


# ---------------------------------------------------------------------------
# Signed matchings, UM-words and the reflection involution
# ---------------------------------------------------------------------------

def signed_matchings(k, Dk):
    """Exhaust signed path matchings on 1..2k-1 and the switch involution."""
    m = 2 * k - 1
    pairs = []

    def gen(pos, matched, vals):
        if pos > m:
            pairs.append((frozenset(matched), tuple(vals)))
            return
        if pos < m:
            gen(pos + 2, matched | {pos}, vals + (None, None))
        for y in ((-1, 1) if pos % 2 else (-1, 0, 1)):
            gen(pos + 1, matched, vals + (y,))

    gen(1, frozenset(), ())
    signed = {}
    for M, vals in pairs:
        w = sum(v for v in vals if v is not None)
        signed[w] = signed.get(w, 0) + (-1) ** len(M)

    def trigger(M, vals):
        h = 0
        for i in range(1, m):
            if i in M:
                return i, h
            a, b = vals[i - 1], vals[i]
            if a is not None and b is not None and (i - 1) not in M:
                if (a, b) == (1, -1) and h >= 0 or (a, b) == (-1, 1) and h <= -1:
                    return i, h
            if a is not None:
                h += a
        return None, None

    def switch(M, vals):
        i, h = trigger(M, vals)
        out = list(vals)
        if i in M:
            out[i - 1], out[i] = (1, -1) if h >= 0 else (-1, 1)
            return M - {i}, tuple(out)
        out[i - 1] = out[i] = None
        return M | {i}, tuple(out)

    ok, free = True, 0
    for M, vals in pairs:
        i, _ = trigger(M, vals)
        if i is None:
            ok &= not M
            free += 1
            continue
        M2, vals2 = switch(M, vals)
        ok &= trigger(M2, vals2)[0] == i and switch(M2, vals2) == (M, vals)
        ok &= abs(len(M2) - len(M)) == 1
        ok &= (sum(v for v in vals if v is not None)
               == sum(v for v in vals2 if v is not None))
    signed = {e: v for e, v in signed.items() if v}
    return len(pairs), free, ok and signed == Dk


def admissible_words(k):
    """W_k: UM-words of length 2k - 1 with no forbidden peak or valley."""
    n = 2 * k - 1
    out = []

    def rec(pos, h, prev, buf):
        if pos == n:
            out.append(tuple(buf))
            return
        for y in ((-1, 1) if pos % 2 == 0 else (-1, 0, 1)):
            if pos > 0:
                start = h - prev
                if prev == 1 and y == -1 and start >= 0:
                    continue
                if prev == -1 and y == 1 and start <= -1:
                    continue
            buf.append(y)
            rec(pos + 1, h + y, y, buf)
            buf.pop()

    rec(0, 0, 0, [])
    return out


def heights(y):
    H = [0]
    for v in y:
        H.append(H[-1] + v)
    return H


def first_event(y, with_t_prime=True):
    """Least event (p, type) of y in W_k, or None (1-based p)."""
    n, H = len(y), heights(y)
    for p in range(1, n + 1):
        h, yp = H[p - 1], y[p - 1]
        if p % 2 == 0:
            if h == 0 and yp in (0, -1):
                return p, 'A'
            if h == -1 and yp in (0, 1):
                return p, 'B'
            if (with_t_prime and p == n - 1 and h == 1 and y[p - 2] == -1
                    and y[p] == -1 and yp in (-1, 0)):
                return p, "T'"
        elif p <= n - 2 and h == 0:
            if (y[p - 1], y[p], y[p + 1]) in ((-1, -1, -1), (1, 0, 1)):
                return p, 'T'
    return None


def apply_phi(y, ev):
    p, kind = ev
    z = list(y)
    if kind in ('A', 'B'):
        z[p - 1] = (-1 if kind == 'A' else 1) - y[p - 1]
        tail = p
    elif kind == 'T':
        swap = (y[p - 1], y[p], y[p + 1]) == (-1, -1, -1)
        z[p - 1], z[p], z[p + 1] = (1, 0, 1) if swap else (-1, -1, -1)
        tail = p + 2
    else:
        z[p - 1] = -1 - y[p - 1]
        tail = len(z)
    for i in range(tail, len(z)):
        z[i] = -y[i]
    return tuple(z)


def conditions_1_to_4(y):
    """Explicit description of the event-free words."""
    n, H = len(y), heights(y)
    if min(H) < 0 or any(y[i] == 1 and y[i + 1] == -1 for i in range(n - 1)):
        return False
    if any(H[p - 1] == 0 and y[p - 1] != 1 for p in range(2, n + 1, 2)):
        return False
    if any(H[p - 1] == 0 and (y[p - 1], y[p], y[p + 1]) == (1, 0, 1)
           for p in range(1, n - 1, 2)):
        return False
    return not (n >= 3 and H[-1] == 0 and y[-3:] == (-1, 0, -1))


def is_admissible(y):
    H = heights(y)
    for i in range(len(y) - 1):
        if (y[i], y[i + 1]) == (1, -1) and H[i] >= 0:
            return False
        if (y[i], y[i + 1]) == (-1, 1) and H[i] <= -1:
            return False
    return all(y[p] != 0 for p in range(0, len(y), 2))


def involution(k, Dk):
    """Exhaust Phi on W_k; return |W_k|, event-free rows and success."""
    W = admissible_words(k)
    Wset = set(W)
    gf, free, ok = {}, {}, True
    for y in W:
        end = sum(y)
        gf[end] = gf.get(end, 0) + 1
        ev = first_event(y)
        if ev is None:
            ok &= end >= 0 and conditions_1_to_4(y)
            free[end] = free.get(end, 0) + 1
            continue
        z = apply_phi(y, ev)
        ok &= not conditions_1_to_4(y) and z in Wset and sum(z) == -1 - end
        ok &= first_event(z) == ev and apply_phi(z, ev) == y
    f = [free.get(j, 0) for j in range(2 * k)]
    ok &= gf == Dk and f == mults(Dk, k)
    return len(W), f, ok


def event_free_dp(kmax):
    """Event-free counts f_{k,j} for k = 2 .. kmax by dynamic programming."""
    states = {(0, None, False, False): 1}
    out = {}
    for step in range(1, 2 * kmax):
        k = (step + 1) // 2
        f_row = [0] * (2 * k) if step % 2 and step >= 3 else None
        nxt = {}
        for (h, prev, end_m10, ban_101), cnt in states.items():
            for y in ((-1, 1) if step % 2 else (-1, 0, 1)):
                nh = h + y
                if nh < 0 or (prev == 1 and y == -1):
                    continue
                if step % 2 == 0 and h == 0 and y != 1:
                    continue
                if ban_101 and y == 1:
                    continue
                if f_row is not None and not (end_m10 and y == -1 and nh == 0):
                    f_row[nh] += cnt
                key = (nh, y,
                       step % 2 == 0 and prev == -1 and y == 0 and h == 1,
                       step % 2 == 0 and prev == 1 and y == 0 and h == 1)
                nxt[key] = nxt.get(key, 0) + cnt
        states = nxt
        if f_row is not None:
            out[k] = f_row
    return out


def witness_j1(k):
    if k % 2 == 0:
        return (1,) * (k - 1) + (0, -1, 0) + (-1,) * (k - 3)
    return (1, 1, 1, 0) + (1,) * (k - 4) + (0,) + (-1,) * (k - 2)


def witness_j0(k):
    if k % 2 == 0:
        return (1,) * (k - 1) + (0,) + (-1,) * (k - 1)
    return (1, 1, 1, 0, 1, 0) + (1,) * (k - 6) + (0,) + (-1,) * (k - 2)


def event_free_word(y):
    return is_admissible(y) and first_event(y) is None and conditions_1_to_4(y)


# ---------------------------------------------------------------------------
# Partitions inside a shape (Sylvester and Stanton benchmarks)
# ---------------------------------------------------------------------------

def partitions_in_shape(parts):
    @lru_cache(maxsize=None)
    def dp(i, prev):
        if i == len(parts):
            return ((0, 1),)
        out = {}
        for x in range(min(prev, parts[i]) + 1):
            for s, c in dp(i + 1, x):
                out[s + x] = out.get(s + x, 0) + c
        return tuple(sorted(out.items()))

    d = dict(dp(0, parts[0]))
    return [d.get(s, 0) for s in range(max(d) + 1)]


# ---------------------------------------------------------------------------
# Box 1 (the same code as printed in the manuscript)
# ---------------------------------------------------------------------------

def box1():
    """The code of Box 1, verbatim; returns the 3 x 6 counts and rows."""
    def mul(a, b):  # Laurent polynomials {exponent: coeff}
        out = {}
        for i, x in a.items():
            for j, y in b.items():
                out[i + j] = out.get(i + j, 0) + x * y
        return out

    c = {2: 1, 1: 1, -1: 1, -2: 1}  # c = q^2 + q + 1/q + 1/q^2
    D = [{1: 1, -1: 1}]             # D_1 = u = q + 1/q
    D.append(mul(D[0], c))          # D_2 = u c
    cd = mul(c, D[1])               # D_3 = c D_2 - D_1
    D.append({e: cd.get(e, 0) - D[0].get(e, 0) for e in cd})
    S = {0: 1}                      # S_3 = 1 + D_1 + D_2 + D_3
    for d in D:
        S = {e: S.get(e, 0) + d.get(e, 0)
             for e in S.keys() | d.keys()}
    counts = [S.get(e, 0) for e in range(-5, 6)]
    rows = [S.get(j, 0) - S.get(j + 1, 0) for j in range(6)]
    assert counts == [1, 2, 3, 5, 6, 7, 6, 5, 3, 2, 1]
    assert rows == [1, 1, 2, 1, 1, 1]  # F_{3,j}
    return counts, rows


# ---------------------------------------------------------------------------
# Formatting helpers
# ---------------------------------------------------------------------------

def grouped(n):
    """Thousands grouping with {,} from four digits on (1{,}468)."""
    s = f'{n:,}'
    return s.replace(',', '{,}')


def seq_tex(seq):
    return ', '.join(grouped(x) for x in seq)


def seq_plain(seq):
    return ', '.join(str(x) for x in seq)


def ratio4(fr):
    """Round a Fraction to four decimals, half to even."""
    q = Decimal(fr.numerator) / Decimal(fr.denominator)
    return str(q.quantize(Decimal('0.0001'), rounding=ROUND_HALF_EVEN))


def block_text(m):
    """Write sum_j m_j [2j+1] from the top row down, e.g. [11] + 2[5]."""
    parts = []
    for j in range(len(m) - 1, -1, -1):
        if m[j]:
            parts.append(('' if m[j] == 1 else str(m[j])) + f'[{2 * j + 1}]')
    return ' + '.join(parts)


def min_bulk_ratio(seq):
    top = max(seq)
    vals = [Fraction(seq[k] ** 2, seq[k - 1] * seq[k + 1])
            for k in range(1, len(seq) - 1)
            if seq[k] >= BULK_FRACTION * top]
    return min(vals)


def common_prefix(a, b):
    n = 0
    while n < min(len(a), len(b)) and a[n] == b[n]:
        n += 1
    return n


# ---------------------------------------------------------------------------
# Main replay
# ---------------------------------------------------------------------------

def worked_boards(e):
    """Prop. 5(2): brute-force lattices against the transfer matrix."""
    out = {}
    for m, n in WORKED:
        lat = flip_lattice(rectangle(m, n))
        counts, graded = lattice_counts(lat)
        e.check(f'unique_bottom_{m}x{n}', len(lat['bottoms']) == 1)
        e.check(f'graded_{m}x{n}', graded and lat['psi_ok'])
        e.check(f'brute_vs_transfer_{m}x{n}',
                tuple(counts) == rect_counts(m, n))
        e.check(f'unimodal_{m}x{n}', is_unimodal(counts))
        out[(m, n)] = (len(lat['tilings']), len(lat['edges']), counts)
        tag = f'{m}x{n}'
        e.emit(f'tilings_{tag}', len(lat['tilings']), tex=grouped(
            len(lat['tilings'])), note=f'tilings of {m} x {n}')
        e.emit(f'flips_{tag}', len(lat['edges']), note=f'up-flips of {tag}')
        e.emit(f'top_{tag}', len(counts) - 1, note=f'top rank of {tag}')
        e.emit(f'seq_{tag}', seq_plain(counts), tex=seq_tex(counts),
               note=f'rank counts of {tag}')
    t23, t32 = out[(2, 3)], out[(3, 2)]
    e.check('transpose_2x3', t23[2] == t32[2][::-1] and t23[:2] == t32[:2])
    c44 = out[(4, 4)][2]
    e.check('top_4x4_binomial', len(c44) - 1 == comb(5, 3))
    peak = max(c44)
    flat = [k for k, x in enumerate(c44) if x == peak]
    e.check('flat_peak_4x4', flat == list(range(flat[0], flat[-1] + 1)))
    e.emit('peak_4x4', peak)
    e.emit('flat_4x4', seq_plain(flat), tex=seq_tex(flat))
    e.emit('flat_4x4_count', len(flat))
    c46 = out[(4, 6)][2]
    e.check('asymmetric_4x6', c46 != c46[::-1] and c46[1] != c46[-2])
    e.emit('r1_4x6', c46[1])
    e.emit('r_top_minus1_4x6', c46[-2])
    e.emit('idx_top_minus1_4x6', len(c46) - 2)
    c34 = out[(3, 4)][2]
    e.emit('mid_3x4', c34[3], note='middle rank count r_3 of 3 x 4')
    return out


def staircases(e):
    """Prop. 5(3) and Prop. 7(1): the two non-unimodal staircases."""
    for name, shape in (('st40', STAIR40), ('st76', STAIR76)):
        lat = flip_lattice(young(shape))
        counts, graded = lattice_counts(lat)
        e.check(f'unique_bottom_{name}', len(lat['bottoms']) == 1)
        e.check(f'graded_{name}', graded and lat['psi_ok'])
        e.check(f'brute_vs_transfer_{name}',
                counts == transfer_counts(young(shape)))
        e.check(f'not_unimodal_{name}', not is_unimodal(counts))
        if name == 'st40':
            e.check('palindromic_st40', counts == counts[::-1])
        found = dips(counts)
        e.check(f'single_dip_{name}', len(found) == 1)
        k = found[0] - 1          # the dipping rank
        e.check(f'dip_shape_{name}',
                counts[k - 1] == counts[k + 1] > counts[k])
        e.emit(f'{name}_area', sum(shape))
        e.emit(f'{name}_shape', seq_plain(shape))
        e.emit(f'{name}_tilings', len(lat['tilings']),
               tex=grouped(len(lat['tilings'])))
        e.emit(f'{name}_flips', len(lat['edges']),
               tex=grouped(len(lat['edges'])))
        e.emit(f'{name}_top', len(counts) - 1)
        e.emit(f'{name}_seq', seq_plain(counts), tex=seq_tex(counts))
        e.emit(f'{name}_dip', seq_plain(counts[k - 1:k + 2]),
               tex=seq_tex(counts[k - 1:k + 2]))
        e.emit(f'{name}_dip_lo', k - 1)
        e.emit(f'{name}_dip_mid', k)
        e.emit(f'{name}_dip_hi', k + 1)
        e.emit(f'{name}_dip_peak', counts[k - 1])
        e.emit(f'{name}_dip_low', counts[k])
        e.emit(f'{name}_rows', len(shape))
        e.emit(f'{name}_bottom_row', shape[0])
        e.emit(f'{name}_top_row', shape[-1])
    c56 = rect_counts(5, 6)
    st = transfer_counts(young(STAIR40))
    e.check('same_top_rank_5x6', len(c56) == len(st))


def width3(e, S, D, V):
    """Prop. 2 and Thm. 1: closed form, matrix, slice code and poset."""
    states = matrix_states(KMAX)
    ok_matrix = ok_rec = ok_gf = ok_v = True
    for k in range(1, KMAX + 1):
        s0, sp, sm = states[k]
        ok_matrix &= lp_add(lp_add(s0, sp), sm) == S[k]
        if k >= 3:
            rec = lp_add(lp_mul(FIVE, lp_add(S[k - 1], S[k - 2], -1)),
                         S[k - 3])
            ok_rec &= rec == S[k]
    e.check('matrix_T_states', ok_matrix)
    e.check('order3_recurrence', ok_rec)
    rhs = {0: {0: 1}, 1: {2: -1, -2: -1}, 2: {0: 1}}
    one_plus_c = lp_add({0: 1}, C)
    for k in range(KMAX + 1):
        lhs = dict(S[k])
        if k >= 1:
            lhs = lp_add(lhs, lp_mul(one_plus_c, S[k - 1]), -1)
        if k >= 2:
            lhs = lp_add(lhs, lp_mul(one_plus_c, S[k - 2]))
        if k >= 3:
            lhs = lp_add(lhs, S[k - 3], -1)
        ok_gf &= lhs == rhs.get(k, {})
    e.check('generating_function', ok_gf)
    ok_d = D[1] == U and D[2] == lp_mul(U, C)
    for k in range(2, KMAX):
        ok_d &= D[k + 1] == lp_add(lp_mul(C, D[k]), D[k - 1], -1)
    for n in range(1, len(V) - 1):
        ok_v &= V[n + 1] == lp_add(lp_mul(C, V[n]), V[n - 1], -1)
    e.check('increment_recurrence', ok_d and ok_v)
    e.check('c_equals_u2_u_2',
            C == lp_add(lp_add(lp_mul(U, U), U), {0: 2}, -1))
    e.check('five_equals_c_plus_1', FIVE == one_plus_c)
    # Trace, principal 2 x 2 minors and determinant of T.
    q, qi = {1: 1}, {-1: 1}
    T = [[{0: 1}, {0: 1}, {0: 1}],
         [q, lp_add(q, {2: 1}), q],
         [qi, qi, lp_add(qi, {-2: 1})]]

    def minor(i, j):
        return lp_add(lp_mul(T[i][i], T[j][j]), lp_mul(T[i][j], T[j][i]), -1)

    trace = lp_add(lp_add(T[0][0], T[1][1]), T[2][2])
    minors = lp_add(lp_add(minor(0, 1), minor(0, 2)), minor(1, 2))
    det = {}
    for perm, sgn in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                      ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
        term = lp_mul(lp_mul(T[0][perm[0]], T[1][perm[1]]), T[2][perm[2]])
        det = lp_add(det, term, sgn)
    e.check('trace_minors_det', trace == FIVE and minors == FIVE
            and det == {0: 1})
    # Tiling counts at q = 1 and OEIS A001835.
    totals = [sum(S[k].values()) for k in range(KMAX + 1)]
    e.check('a001835_recurrence', all(
        totals[k + 2] + totals[k] == 4 * totals[k + 1]
        for k in range(1, KMAX - 1)))
    e.check('a001835_start', totals[:3] == [1, sum(flat_row(1).values()),
                                           sum(S[2].values())])
    # Slice bijection, flips and rank on 3 x 2 .. 3 x 2K.
    tot_t = tot_f = 0
    per_k = []
    for k in range(1, K_BIJECTION + 1):
        lat = flip_lattice(rectangle(3, 2 * k))
        counts, graded = lattice_counts(lat)
        Lk = slice_lattice(k)
        read = code_reader(lat['order'], k)
        codes = [read(t) for t in lat['tilings']]
        base = lat['psi'][lat['bottoms'][0]]
        ok = (len(lat['bottoms']) == 1 and graded and lat['psi_ok']
              and set(codes) == Lk and len(set(codes)) == len(codes))
        ok &= all(lat['psi'][i] - base == (2 * k - 1) + sum(v)
                  and lat['psi'][i] == sum(v) for i, v in enumerate(codes))
        got = {(codes[a], codes[b]) for a, b in lat['edges']}
        want = set()
        for v in Lk:
            for p in range(2 * k - 1):
                w = v[:p] + (v[p] + 1,) + v[p + 1:]
                if w in Lk:
                    want.add((v, w))
        ok &= got == want and counts == row(S[k], k)
        ok &= tuple(counts) == rect_counts(3, 2 * k)
        e.check(f'slice_bijection_k{k}', ok)
        tot_t += len(lat['tilings'])
        tot_f += len(lat['edges'])
        per_k.append(len(lat['tilings']))
    for k in range(K_BIJECTION + 1, K_MATRIX + 1):
        e.check(f'transfer_vs_closed_k{k}',
                list(rect_counts(3, 2 * k)) == row(S[k], k))
    e.emit('k_bijection', K_BIJECTION,
           note='input_param: brute-force range k <= K_BIJECTION')
    e.emit('board_bijection', 2 * K_BIJECTION,
           note='input_param: longest brute-force board 3 x 2k')
    e.emit('k_matrix', K_MATRIX,
           note='input_param: transfer-matrix range k <= K_MATRIX')
    e.emit('board_matrix', 2 * K_MATRIX,
           note='input_param: longest transfer-matrix board 3 x 2k')
    e.emit('w3_tilings_total', tot_t, tex=grouped(tot_t))
    e.emit('w3_flips_total', tot_f, tex=grouped(tot_f))
    e.emit('w3_tilings_per_k', seq_plain(per_k), tex=seq_tex(per_k))
    # Distributive coordinate sublattice and the hexagon poset P_k.
    ok_lat = ok_poset = True
    for k in range(1, K_POSET + 1):
        Lk = slice_lattice(k)
        elems, above, covers = hexagon_poset(k)
        ideals = set(down_sets(elems, above))
        image = {ideal_of(v): v for v in Lk}
        ok_poset &= len(elems) == 4 * k - 2
        ok_poset &= set(image) == ideals and len(image) == len(Lk)
        ok_poset &= all(len(I) == (2 * k - 1) + sum(v)
                        for I, v in image.items())
        n = 2 * k - 1
        want = {(('b', p), ('t', p)) for p in range(1, n + 1, 2)}
        for p in range(2, n, 2):
            for q2 in (p - 1, p + 1):
                want.add((('b', p), ('b', q2)))
                want.add((('t', q2), ('t', p)))
        ok_poset &= covers == want
        if k <= K_PAIRS:
            for v, w in product(Lk, repeat=2):
                ok_lat &= tuple(map(min, v, w)) in Lk
                ok_lat &= tuple(map(max, v, w)) in Lk
                ok_poset &= ((ideal_of(v) <= ideal_of(w))
                             == all(a <= b for a, b in zip(v, w)))
    e.check('distributive_sublattice', ok_lat)
    e.check('hexagon_poset_ideals', ok_poset)
    e.emit('k_poset', K_POSET)
    e.emit('k_pairs', K_PAIRS)
    return per_k


def flat_rows(e, S, D):
    """Thm. 1 multiplicities, f_{k,j} table and log-concavity."""
    F = {k: mults(S[k], k) for k in range(1, KMAX + 1)}
    ok = True
    for k in range(1, KMAX + 1):
        r = row(S[k], k)
        ok &= r == r[::-1] and is_unimodal(r) and min(F[k]) >= 0
        ok &= block_sum(F[k]) == S[k]
        if k >= 2:
            f = mults(D[k], k)
            ok &= min(f) >= 0 and block_sum(f) == D[k]
            ok &= [F[k][j] - F[k - 1][j] if j < 2 * k - 2 else F[k][j]
                   for j in range(2 * k)] == f
    e.check('flat_rows_nonnegative', ok)
    e.check('S1_is_flat3', S[1] == flat_row(1) and F[1] == [0, 1])
    e.emit('F3', seq_plain(F[3]))
    e.emit('F4', seq_plain(F[4]))
    e.emit('F3_rows', sum(F[3]))
    e.emit('F4_rows', sum(F[4]))
    widths3 = [2 * j + 1 for j in range(len(F[3]) - 1, -1, -1)
               for _ in range(F[3][j])]
    e.emit('F3_widths', seq_plain(widths3), tex=seq_tex(widths3))
    e.emit('S3_blocks', block_text(F[3]))
    e.emit('S4_blocks', block_text(F[4]))
    for k in range(2, K_TABLE + 1):
        e.emit(f'f_row_{k}', seq_plain(mults(D[k], k)))
    e.emit('k_table', K_TABLE)
    non_lc = [k for k in range(1, KMAX + 1) if not is_log_concave(row(S[k],
                                                                     k))]
    e.check('log_concavity_failures', non_lc == [2, 3, 4])
    e.emit('kmax', KMAX, note='input_param: dynamic-program range k <= KMAX')
    e.emit('non_lc', seq_plain(non_lc))
    # Prop. 4(2): the witnesses r_{i}^2 < r_{i-1} r_{i+1}.
    for k in range(2, 5):
        r = row(S[k], k)
        i = next(i for i in range(1, len(r) - 1) if r[i] ** 2 < r[i - 1]
                 * r[i + 1])
        e.emit(f'lc_i_{k}', i)
        e.emit(f'lc_sq_{k}', r[i] ** 2)
        e.emit(f'lc_prod_{k}', r[i - 1] * r[i + 1])
        e.emit(f'lc_left_{k}', r[i])
        e.emit(f'lc_a_{k}', r[i - 1])
        e.emit(f'lc_b_{k}', r[i + 1])
    r1 = row(S[1], 1)
    e.check('k1_no_real_root', r1[1] ** 2 - 4 * r1[0] * r1[2] < 0)
    return F


def involution_checks(e, D):
    """Lem. 3: signed matchings, Phi, Conditions 1-4 and positivity."""
    sizes = []
    for k in range(1, K_MATCHINGS + 1):
        npairs, free, ok = signed_matchings(k, D[k])
        e.check(f'signed_matchings_k{k}', ok and free == len(
            admissible_words(k)))
        sizes.append(npairs)
    e.emit('k_matchings', K_MATCHINGS)
    e.emit('matching_pairs_max', max(sizes), tex=grouped(max(sizes)))
    total = 0
    for k in range(2, K_WORDS + 1):
        nw, f, ok = involution(k, D[k])
        e.check(f'involution_k{k}', ok)
        total += nw
    e.emit('k_words', K_WORDS)
    e.emit('words_total', total, tex=grouped(total))
    W2 = admissible_words(2)
    e.emit('W2_size', len(W2))
    free2 = sorted(y for y in W2 if first_event(y) is None)
    e.check('W2_event_free', free2 == [(1, 0, -1), (1, 1, 1)])
    pairs2 = {(y, apply_phi(y, first_event(y))) for y in W2
              if first_event(y) is not None}
    e.check('W2_pairs', ((1, 0, 1), (-1, -1, -1)) in pairs2
            and ((-1, 0, 1), (-1, 1, -1)) in pairs2
            and ((-1, 0, -1), (-1, 1, 1)) in pairs2)
    e.check('D2_blocks', block_text(mults(D[2], 2)) == '[7] + [1]')
    dp = event_free_dp(KMAX)
    e.check('dp_event_free', all(dp[k] == mults(D[k], k)
                                 for k in range(2, KMAX + 1)))
    strict = [k for k in range(2, KMAX + 1) if min(dp[k]) > 0]
    e.check('strict_positivity_set', strict == [4] + list(range(6, KMAX + 1)))
    e.check('k5_has_zero', min(dp[5]) == 0 and dp[5][0] == 0)
    # Appending (+1, +1) maps Conditions 1-4 words injectively up by 2.
    ok_app = True
    for k in range(2, K_WORDS):
        for y in admissible_words(k):
            if conditions_1_to_4(y):
                z = y + (1, 1)
                ok_app &= conditions_1_to_4(z) and is_admissible(z)
                ok_app &= sum(z) == sum(y) + 2
    e.check('append_plus_plus', ok_app)
    # Explicit witnesses of Lemma 3(3).
    lo, hi = (1, 1, 1, 0, -1, -1, -1), (1,) * 7
    e.check('k4_witness_ends', event_free_word(lo) and event_free_word(hi)
            and sum(lo) == 0 and sum(hi) == 7)
    e.check('k4_all_j', min(dp[4]) > 0)
    fam = all(event_free_word(witness_j1(k)) and sum(witness_j1(k)) == 1
              and len(witness_j1(k)) == 2 * k - 1 for k in range(4, KMAX + 1))
    fam &= all(event_free_word(witness_j0(k)) and sum(witness_j0(k)) == 0
               and len(witness_j0(k)) == 2 * k - 1
               for k in range(4, KMAX + 1) if k % 2 == 0 or k >= 7)
    e.check('witness_families', fam)
    w62 = (1, 1, 1, 1, 1, 0, -1, 0, -1, 0, -1)
    e.check('witness_6_2', event_free_word(w62) and sum(w62) == 2
            and len(w62) == 11)
    # Mutation 2: drop type T' and count leaked negative-end words.
    first_k = next(k for k in range(2, K_WORDS + 1) if any(
        first_event(y) is not None and first_event(y)[1] == "T'"
        for y in admissible_words(k)))
    leaked = [y for y in admissible_words(first_k)
              if first_event(y, with_t_prime=False) is None and sum(y) < 0]
    e.check('mutation_t_prime_caught', len(leaked) > 0)
    e.emit('tprime_k', first_k)
    e.emit('tprime_leaked', len(leaked))
    e.emit('tprime_word', seq_plain(leaked[0]))
    return total


def companions(e):
    """Prop. 7(1): companion rectangles and square top ranks."""
    total = pal_tot = pal_ok = even_tot = even_pal = alt_ok = 0
    for m in range(COMPANION_M[0], COMPANION_M[1] + 1):
        for n in range(m, COMPANION_N + 1):
            if (m * n) % 2:
                continue
            total += 1
            s = list(rect_counts(m, n))
            e.check(f'companion_unimodal_{m}x{n}', is_unimodal(s))
            pal = s == s[::-1]
            if m % 2 or n % 2 or m == n:
                pal_tot += 1
                pal_ok += pal
            else:
                even_tot += 1
                even_pal += pal
            alt = sum((-1) ** i * v for i, v in enumerate(s))
            alt_ok += alt in (-1, 0, 1) and (alt != 0) == (
                gcd(m + 1, n + 1) == 1)
    e.check('companion_palindromy', pal_ok == pal_tot and even_pal == 0)
    bulk_fail = []
    for m in range(COMPANION_M[0], COMPANION_M[1] + 1):
        for n in range(m, COMPANION_N + 1):
            if (m * n) % 2:
                continue
            seq = list(rect_counts(m, n))
            if len(seq) > 2 and min_bulk_ratio(seq) < 1:
                bulk_fail.append((m, n))
    e.emit('bulk_fail_boards', ', '.join(f'{m} x {n}' for m, n in bulk_fail),
           tex=', '.join(f'${m} \\times {n}$' for m, n in bulk_fail))
    e.emit('bulk_fail_count', len(bulk_fail))
    e.check('companion_alternating', alt_ok == total)
    e.emit('companion_total', total)
    e.emit_ratio('companion_unimodal', total, total, sep='/')
    e.emit_ratio('companion_pal_forced', pal_ok, pal_tot, sep='/')
    e.emit_ratio('companion_pal_even', even_pal, even_tot, sep='/')
    e.emit_ratio('companion_alt', alt_ok, total, sep='/')
    e.emit('companion_m_max', COMPANION_M[1],
           note='input_param: companion boards 2 <= m <= 8')
    e.emit('companion_n_max', COMPANION_N,
           note='input_param: companion boards m <= n <= COMPANION_N')
    tops = []
    for side in SQUARES:
        s = rect_counts(side, side)
        e.check(f'square_top_{side}', len(s) - 1 == comb(side + 1, 3))
        e.check(f'square_unimodal_{side}', is_unimodal(s) and s == s[::-1])
        tops.append(len(s) - 1)
    e.emit('square_max', SQUARES[-1])
    e.emit('square_tops', seq_plain(tops))


def centre_text(s):
    """Rank counts for Table 1: the whole row or a window at the peak."""
    peak = max(s)
    first = s.index(peak)
    last = len(s) - 1 - s[::-1].index(peak)
    lo, hi = (0, len(s)) if len(s) <= 11 else (first - 2, last + 3)

    def part(a, b):
        return seq_tex(s[a:b])

    run = part(first, last + 1)
    if 0 < last - first < len(s) - 1:
        run = r'\mathbf{' + run + '}'
    pieces = [x for x in (part(lo, first), run, part(last + 1, hi)) if x]
    out = ', '.join(pieces)
    if lo > 0:
        out = r'\dots, ' + out
    if hi < len(s):
        out = out + r', \dots'
    return '$' + out + '$'


def table_and_bulk(e, D, flips):
    """Table 1 rows, bulk log-concavity and shared square prefixes."""
    lines = []
    for m, n in TABLE_BOARDS:
        s = list(rect_counts(m, n))
        top, peak = len(s) - 1, max(s)
        pal = 'Yes' if s == s[::-1] else 'No'
        e.check(f'table_unimodal_{m}x{n}', is_unimodal(s))
        note = centre_text(s)
        if (m, n) == (2, 3):
            note += ' (fence)'
        elif (m, n) in ((3, 4), (4, 4)):
            note += f' (${flips[(m, n)]}$ flips)'
        if (m, n) == (8, 8):
            ratio = ratio4(min_bulk_ratio(s))
            note = (rf'$R = \binom{{{m + 1}}}{{3}} = {top}$; '
                    rf'min bulk ratio ${ratio}$')
        lines.append(rf'${m} \times {n}$ & ${grouped(sum(s))}$ & ${top}$ & '
                     rf'${grouped(peak)}$ & {pal} & Yes & {note}')
    lines.append(r'\midrule')
    lines.append(r'\multicolumn{7}{@{}l@{}}{\textbf{Width-$3$ increment '
                 r'multiplicities:}\enspace $f_{k,0}, f_{k,1}, \dots, '
                 r'f_{k,2k-1}$ for $D_k = S_k - S_{k-1}$ '
                 rf'($k = 2, \dots, {K_TABLE}$)}}')
    lines.append(r'\midrule')
    for k in range(2, K_TABLE + 1):
        f = mults(D[k], k)
        note = ''
        if k <= 3:
            note = rf' \quad ($D_{k} = {block_text(f)}$)'
        lines.append(rf'$k = {k}$ & \multicolumn{{6}}{{l}}{{${seq_tex(f)}$'
                     rf'{note}}}')
    body = ''
    for x in lines:
        body += x + ('\n' if x == r'\midrule' else ' \\\\\n')
    e.emit_table('worked', body.rstrip('\n'))
    s56 = list(rect_counts(5, 6))
    peaks = [i for i, x in enumerate(s56) if x == max(s56)]
    e.check('single_peak_5x6', len(peaks) == 1)
    e.emit('tilings_5x6', sum(s56), tex=grouped(sum(s56)))
    e.emit('top_5x6', len(s56) - 1)
    e.emit('peak_5x6', max(s56))
    for side in BULK_SQUARES:
        r = min_bulk_ratio(list(rect_counts(side, side)))
        e.check(f'bulk_above_one_{side}', r > 1)
        e.emit(f'bulk_{side}', ratio4(r))
    prefixes = []
    for a, b in zip(BULK_SQUARES, BULK_SQUARES[1:]):
        n = common_prefix(rect_counts(a, a), rect_counts(b, b))
        e.check(f'prefix_{a}_{b}', n == a)
        prefixes.append(n)
        e.emit(f'prefix_{a}_{b}', n)
    big = rect_counts(BULK_SQUARES[-1], BULK_SQUARES[-1])
    pre = list(big[:prefixes[-1]])
    e.check('prefix_increasing', pre[:2] == [1, 1] and all(
        x < y for x, y in zip(pre[1:], pre[2:])))
    e.emit('square_prefix', seq_plain(pre), tex=seq_tex(pre))
    e.emit('bulk_fraction_den', BULK_FRACTION.denominator)


def closure(elems, covers):
    """Up-sets {y : y >= x} of a poset given by cover pairs (x, y)."""
    above = {x: {x} for x in elems}
    changed = True
    while changed:
        changed = False
        for x, y in covers:
            new = above[y] - above[x]
            if new:
                above[x] |= new
                changed = True
    return above


def vertex_labelable(elems, covers):
    """Solve the vertex-labelling equations (zbMATH Zbl 0639.06006 form).

    For every order ideal I: sum of pi over the maximal elements of I
    minus |I| equals sum of pi over the minimal elements of P - I minus
    |P - I|. Exact Gaussian elimination over the rationals; returns True
    when the linear system is consistent.
    """
    above = closure(elems, covers)
    pos = {x: i for i, x in enumerate(elems)}
    rows = []
    for ideal in down_sets(elems, above):
        rest = set(elems) - ideal
        top = [x for x in ideal if not any(y in ideal for y in above[x]
                                           if y != x)]
        low = [y for y in rest if not any(x in rest for x in elems
                                          if y in above[x] and x != y)]
        coef = [Fraction(0)] * len(elems)
        for x in top:
            coef[pos[x]] += 1
        for y in low:
            coef[pos[y]] -= 1
        rows.append(coef + [Fraction(len(ideal) - len(rest))])
    width = len(elems)
    r = 0
    for col in range(width):
        piv = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col]:
                f = rows[i][col] / rows[r][col]
                rows[i] = [u - f * v for u, v in zip(rows[i], rows[r])]
        r += 1
    return all(any(x for x in row[:width]) or not row[width] for row in rows)


def proctor_check(e):
    """The hexagon P_2 is not vertex-labelable; controls are."""
    elems, above, covers = hexagon_poset(2)
    hexagon = vertex_labelable(elems, covers)
    e.emit('hexagon_ideals', len(down_sets(elems, above)))
    for k in range(3, K_PROCTOR + 1):
        elems_k, _, covers_k = hexagon_poset(k)
        e.check(f'P{k}_not_labelable', not vertex_labelable(elems_k,
                                                              covers_k))
    e.emit('k_proctor', K_PROCTOR)
    chain = [0, 1, 2]
    grid = [(i, j) for i in range(2) for j in range(3)]
    grid_covers = [((i, j), (i + 1, j)) for i, j in grid if i < 1] + [
        ((i, j), (i, j + 1)) for i, j in grid if j < 2]
    e.check('chain_labelable', vertex_labelable(chain, [(0, 1), (1, 2)]))
    e.check('rectangle_labelable', vertex_labelable(grid, grid_covers))
    e.check('hexagon_not_labelable', not hexagon)


def sylvester_stanton(e):
    p23 = partitions_in_shape((3, 3))
    p44 = partitions_in_shape((4, 4, 4, 4))
    e.check('sylvester_2x3', sum(p23) == comb(5, 2) and is_unimodal(p23))
    e.check('sylvester_4x4', sum(p44) == comb(8, 4) and is_unimodal(p44))
    e.emit('syl_2x3', sum(p23))
    e.emit('syl_4x4', sum(p44))
    ps = partitions_in_shape(STANTON)
    found = dips(ps)
    e.check('stanton_dip', not is_unimodal(ps) and len(found) == 1)
    k = found[0] - 1
    e.emit('stanton_dip', seq_plain(ps[k - 1:k + 2]))
    e.emit('stanton_lo', k - 1)
    e.emit('stanton_hi', k + 1)


def box1_and_controls(e, S):
    counts, rows3 = box1()
    e.check('box1_counts', counts == row(S[3], 3))
    e.check('box1_rows', rows3 == mults(S[3], 3))
    # Mutation 1: lower the 3 x 6 peak by two.
    mutated = row(S[3], 3)
    mid = len(mutated) // 2
    mutated[mid] -= 2
    caught1 = (not is_unimodal(mutated)) and mutated[mid] - mutated[mid + 1] < 0
    e.emit('mut1_from', row(S[3], 3)[mid])
    e.emit('mut1_to', mutated[mid])
    e.emit('mut1_F', mutated[mid] - mutated[mid + 1])
    # Mutation 3: reverse the orientation of the block at (0, 0) on 3 x 4.
    lat = flip_lattice(rectangle(3, 4), corrupt=(0, 0))
    caught3 = len(lat['bottoms']) != 1
    e.emit('mut3_bottoms', len(lat['bottoms']))
    return caught1, caught3


def main() -> None:
    e = PaperEmitter()
    S, D, V = closed_form(KMAX)
    worked = worked_boards(e)
    flips = {b: v[1] for b, v in worked.items()}
    staircases(e)
    width3(e, S, D, V)
    flat_rows(e, S, D)
    involution_checks(e, D)
    companions(e)
    table_and_bulk(e, D, flips)
    sylvester_stanton(e)
    proctor_check(e)
    caught1, caught3 = box1_and_controls(e, S)
    caught2 = any(c['name'] == 'mutation_t_prime_caught' and c['ok']
                  for c in e.checks)
    caught = caught1 + caught2 + caught3
    e.check('negative_controls', caught == 3)
    e.emit_ratio('controls', caught, 3, sep='/')
    e.save()
    print(f'values {len(e.values)} tables {len(e.tables)} '
          f'checks {len(e.checks)}: ALL CHECKS PASSED '
          f'({caught}/3 negative mutations caught)')


if __name__ == '__main__':
    main()
