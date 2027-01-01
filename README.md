# Domino Flips Rank-Unimodality (Width 3x2k Lean 4; 5,097 Boards)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/domino-flips
- **Repository:** https://github.com/mathdiscoveries/domino-flips
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

`lake build` compiles the default Lake targets (`DominoFlips`, `Challenge`, and `Solution`). Optional audit modules (such as `DominoFlips.Verify`) can be built individually with `lake build DominoFlips.Verify`, and independent `Challenge`/`Solution` verification runs via the external Palomar Comparator against `comparator.json`.

## Compared Main Results (5 of 5)

All 5 of 5 proved main results of the companion paper (5 of 5 abstract claims) are compared directly in `Challenge.lean` and proved unconditionally in `Solution.lean` (via `DominoFlips/ChallengeBridge.lean`, zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only):

1. `DominoFlips.Challenge.paper_thm1_width3_main` — Theorem 1 (width-3 rank symmetry, unimodality, and nonnegative centered flat-row decomposition for every $3 \times 2k$ rectangle with $k\ge1$, rank symmetry and unimodality for every $2k \times 3$ rectangle with $k\ge1$ and every even-area $m \times 3$ rectangle with $m\ge1$, and non-tileability of $3 \times (2k + 1)$).
2. `DominoFlips.Challenge.paper_prop2_slice_lattice` — Proposition 2 (`Challenge.lean` states existence of slice-lattice and order-ideal equivalences $e, f$ establishing $L(3, 2k) \cong L_k \cong J(P_k)$, constructed in `DominoFlips/ChallengeBridge.lean` and `DominoFlips/PaperDraft2.lean` via the named maps `tilingToVec` and `vecToHexIdeal`, plus the exact rational generating function, transfer matrix, and OEIS `A001835` tiling-count recurrence for $k\ge1$).
3. `DominoFlips.Challenge.paper_lem3_um_involution` — Lemma 3 gives the admissible UM-word sum for $D_k$ for $k\ge1$. For $k\ge2$ it gives symmetry, the flat-row decomposition, the characterization of admissible event-free words by the five clauses of `SatisfiesCond14`, and, for every integer $j\ge0$, $a_j-a_{j+1}=f_{k,j}\ge0$ and $f_{k,j}\le f_{k+1,j+2}$, where $a_j$ is the coefficient of $q^j$ in $D_k$. For $0\le j<2k$, $f_{k,j}>0$ whenever $k=4$ or $k\ge6$. In `DominoFlips/UMWords.lean`, for $k\ge2$, the involution $\phi$ fixes event-free words and pairs admissible words having an event, sending final height $h$ to $-1-h$.
4. `DominoFlips.Challenge.paper_prop4_rect_sym_failures` — Proposition 4 (forced palindromy on even-area rectangles with an odd side or equal sides, failure of log-concavity for $3 \times 2k$ with $k\in\{2,3,4\}$ and of real-rootedness for $3 \times 2k$ with $k\in\{1,2,3,4\}$, and $3 \times 3$ block-nonnegative transfer-matrix obstruction).
5. `DominoFlips.Challenge.paper_prop5_worked_and_staircase` — Proposition 5 (the first conjunct adapts Thurston’s height-function method and uses a local-maximum down-flip argument to prove uniqueness of the minimum and grading by differences of `psi` for all tileable Young diagrams, situated within the classical domino-flip distributive-lattice context of Propp 2002/2025, Desreux–Matamala–Rapaport–Rémila 2003, and Rémila 2004 without formalizing lattice meets, joins, or distributivity here; unweighted rectangular tiling totals are specializations of the classical Kasteleyn–Temperley–Fisher rectangle enumeration, while the companion paper's new contributions here are the width-3 results in Theorem 1, Proposition 2, Lemma 3, and Proposition 4, the formally verified rank-resolved rectangular census, and the 40-square staircase dip `49, 48, 49`).

Conjecture 6 (rank-unimodality for widths $m, n \ge 4$ with $mn$ even) remains open.

## Prior Work and Antecedents

- **William P. Thurston**, *"Conway's Tiling Groups"* (`https://doi.org/10.1080/00029890.1990.11995660`, *The American Mathematical Monthly* 97 (1990), no. 8, 757–773) — Desreux et al. (`arXiv:math/0302344`, p. 1) attribute the height-function method to Thurston. The zbMATH review Zbl 0714.52007 was also consulted. The original article was not read. Proposition 5 adapts this method to tileable Young boards.
- **N. C. Saldanha, C. Tomei, M. A. Casarin, and D. Romualdo**, *"Spaces of domino tilings"* (`https://doi.org/10.1007/bf02570703`, *Discrete & Computational Geometry* 14 (1995), no. 2, 207–233) — Cited via bibliographic record only (publisher copy paywalled and not read); early study of local-flip connectivity and spaces of domino tilings on planar regions.
- **Jim Propp**, *"Lattice Structure for Orientations of Graphs"* (`https://doi.org/10.37236/9474`, *The Electronic Journal of Combinatorics* 32 (2025), no. 4, P4.26; `arXiv:math/0209005`, 2002) — Abstract and bibliographic record checked (`arXiv:math/0209005v9` / `doi:10.37236/9474`; full text not read); establishes a general distributive-lattice structure on graph orientations and dual planar flip models including domino tilings.
- **Sébastien Desreux, Martín Matamala, Ivan Rapaport, and Éric Rémila**, *"Domino tilings and related models: space of configurations of domains with holes"* (`https://arxiv.org/abs/math/0302344`, preprint, 2003) — Full text read (`arXiv:math/0302344v1`); proves that height functions of domino tilings form a distributive lattice matching local-flip order (Propositions 3.5 and 3.15, Corollaries 3.16 and 3.18), crediting height functions to Thurston (1990).
- **Éric Rémila**, *"The lattice structure of the set of domino tilings of a polygon"* (`https://doi.org/10.1016/j.tcs.2004.03.020`, *Theoretical Computer Science* 322 (2004), no. 2, 409–422) — Cited via bibliographic record only (publisher copy not read; related height-function distributive-lattice construction read in full in Desreux et al., `arXiv:math/0302344`); primary source on the distributive-lattice structure of domino tilings of polygons under local flips.
- **Ezgi Kantarcı Oğuz and Mohan Ravichandran**, *"Rank polynomials of fence posets are unimodal"* (`https://doi.org/10.1016/j.disc.2022.113218`, `arXiv:2112.00518`) — proved rank unimodality for all fence posets.
- **Thomas McConville, Bruce E. Sagan, and Clifford Smyth**, *"On a rank-unimodality conjecture of Morier-Genoud and Ovsienko"* (`https://doi.org/10.1016/j.disc.2021.112483`, `arXiv:2008.13232`) — prior work on the fence poset rank-unimodality conjecture. The $2 \times n$ flip lattice is the order-ideal lattice of a zigzag fence. In [§1, p. 3](https://arxiv.org/pdf/2008.13232#page=3), McConville, Sagan, and Smyth cite earlier proofs of rank unimodality for this case by Gansner and by Munarini and Zagaglia Salvi. Both papers below are known here through McConville, Sagan, and Smyth. Neither original was read.
- **Emden R. Gansner**, *"On the lattice of order ideals of an up-down poset"* ([Discrete Mathematics 39 (1982), 113–122](https://doi.org/10.1016/0012-365X(82)90134-0)).
- **Emanuele Munarini and Norma Zagaglia Salvi**, *"On the rank polynomial of the lattice of order ideals of fences and crowns"* ([Discrete Mathematics 259 (2002), 163–177](https://doi.org/10.1016/S0012-365X(02)00378-3)).
- **Dennis Stanton**, *"Unimodality and Young's lattice"* (`https://doi.org/10.1016/0097-3165(90)90004-g`) — unimodality in Young's lattice on rectangles versus non-rectangular shapes.
- **Hugo Parlier and Samuel Zappa**, *"Distances in domino flip graphs"* (`https://doi.org/10.4169/amer.math.monthly.124.8.710`, `arXiv:1608.07072`) — diameter (top rank) of rectangular domino flip graphs.
- **Jianhang Ai, Vassilis Karagiannis, Ondřej Kuželka, and Christos Pelekis**, *"On the probability that a discrete IFR random variable exceeds its mean"* (`https://arxiv.org/abs/2610.24726`, preprint, 2026) — Full text read (arXiv:2610.24726v1); background remark cited in the companion paper.
- **Robert A. Proctor**, *"A Dynkin diagram classification theorem arising from a combinatorial problem"* (`https://doi.org/10.1016/0001-8708(86)90095-2`, *Advances in Mathematics* 62 (1986), no. 2, 103–117) — Cited as background via zbMATH review Zbl 0639.06006 (the publisher article itself was paywalled and not read).
- **Richard P. Stanley**, *"Log-concave and unimodal sequences in algebra, combinatorics, and geometry"* (`https://doi.org/10.1111/j.1749-6632.1989.tb16434.x`, *Annals of the New York Academy of Sciences* 576 (1989), no. 1, 500–535) — Full text read (author PDF scan); background survey on unimodality, log-concavity, and q-binomial coefficients cited in the companion paper.
- **Sergi Elizalde and Bruce E. Sagan**, *"Partial Rank Symmetry of Distributive Lattices for Fences"* (`https://doi.org/10.1007/s00026-022-00600-8`, 2023) — a neighbouring result on partial rank symmetry of distributive lattices for general fences.
- Ezgi Kantarcı Oğuz, Cem Yalım Özel, Mohan Ravichandran, "Chainlink Polytopes and Ehrhart-Equivalence" ([arXiv:2211.08382](https://arxiv.org/abs/2211.08382)).
- Karola Mészáros, Gregg Musiker, Melissa Sherman-Bennett, Alexander Vidinas, "Dimer face polynomials in knot theory and cluster algebras" ([arXiv:2408.11156](https://arxiv.org/abs/2408.11156)).
- Wonwoo Kang, Kyeongjun Lee, Eunsung Lim, "Unimodality and Cluster Algebras from Surfaces" ([arXiv:2508.04396](https://arxiv.org/abs/2508.04396)).
- Valentin Ovsienko, "$q$-rationals and dimers" ([arXiv:2510.16270](https://arxiv.org/abs/2510.16270)).
- Brendan B. Connelly, Ezekiel Ito, Thomas C. Martinez, Olha Shevchenko, Kacey Yang, "Unimodality of $q$-Fibonomial coefficients for small cases" ([arXiv:2605.12822](https://arxiv.org/abs/2605.12822)).
- Francesco Brenti (1994), "Log-concave and unimodal sequences in algebra, combinatorics, and geometry: an update" ([doi:10.1090/conm/178/01893](https://doi.org/10.1090/conm/178/01893)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `DominoFlips/Verify.lean`, and local specification comparisons recorded in `DominoFlips/receipt.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
