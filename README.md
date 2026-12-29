# Domino Flips on a Rectangle: Width-3 Rank Unimodality and a Computational Census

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

1. `DominoFlips.Challenge.paper_thm1_width3_main` — Theorem 1 (width-3 rank symmetry, unimodality, and nonnegative centered flat-row decomposition for every $3 \times 2k$ rectangle, rank symmetry and unimodality for every $2k \times 3$ and even-area $m \times 3$ rectangle, and non-tileability of $3 \times (2k + 1)$).
2. `DominoFlips.Challenge.paper_prop2_slice_lattice` — Proposition 2 (`Challenge.lean` states existence of slice-lattice and order-ideal equivalences $e, f$ establishing $L(3, 2k) \cong L_k \cong J(P_k)$, constructed in `DominoFlips/ChallengeBridge.lean` and `DominoFlips/PaperDraft2.lean` via the named maps `tilingToVec` and `vecToHexIdeal`, plus the exact rational generating function, transfer matrix, and OEIS `A001835` recurrence).
3. `DominoFlips.Challenge.paper_lem3_um_involution` — Lemma 3 (`Challenge.lean` states the admissible UM-word sum formula, event-free coefficient-difference identities $a_j - a_{j+1} = f_{k,j} \ge 0$, Conditions 1–4, monotonicity, and strict positivity; the reflection involution $\phi$ with its involutivity, admissibility preservation, and height reflection is proved in `DominoFlips/UMWords.lean` as the verified proof method).
4. `DominoFlips.Challenge.paper_prop4_rect_sym_failures` — Proposition 4 (forced palindromy on odd-sided and square rectangles, small-width log-concavity and real-rootedness failures, and $3 \times 3$ block-nonnegative transfer-matrix obstruction).
5. `DominoFlips.Challenge.paper_prop5_worked_and_staircase` — Proposition 5 (first conjunct formalizes the classical Thurston unique-minimal-tiling and height-function (`psi`) grading on all tileable Young diagrams from Thurston 1990, situated within the classical domino-flip distributive-lattice context of Propp 2002/2025, Desreux–Matamala–Rapaport–Rémila 2003, and Rémila 2004 without formalizing lattice meets, joins, or distributivity here; unweighted rectangular tiling totals are specializations of the classical Kasteleyn–Temperley–Fisher rectangle enumeration, while the companion paper's new contributions here are the width-3 results in Theorem 1, Proposition 2, Lemma 3, and Proposition 4, the formally verified rank-resolved rectangular census, and the 40-square staircase dip `49, 48, 49`).

Conjecture 6 (rank-unimodality for widths $m, n \ge 4$ with $mn$ even) remains open.

## Prior Work and Antecedents

- **William P. Thurston**, *"Conway's Tiling Groups"* (`https://doi.org/10.1080/00029890.1990.11995660`, *The American Mathematical Monthly* 97 (1990), no. 8, 757–773) — Cited via Desreux et al. (`arXiv:math/0302344`, p. 1) and zbMATH review Zbl 0714.52007 only (publisher article paywalled and not read); introduces height functions for domino tilings of simply connected planar regions and the resulting flip-distance grading.
- **N. C. Saldanha, C. Tomei, M. A. Casarin, and D. Romualdo**, *"Spaces of domino tilings"* (`https://doi.org/10.1007/bf02570703`, *Discrete & Computational Geometry* 14 (1995), no. 2, 207–233) — Cited via bibliographic record only (publisher copy paywalled and not read); early study of local-flip connectivity and spaces of domino tilings on planar regions.
- **Jim Propp**, *"Lattice Structure for Orientations of Graphs"* (`https://doi.org/10.37236/9474`, *The Electronic Journal of Combinatorics* 32 (2025), no. 4, P4.26; `arXiv:math/0209005`, 2002) — Abstract and bibliographic record checked (`arXiv:math/0209005v9` / `doi:10.37236/9474`; full text not read); establishes a general distributive-lattice structure on graph orientations and dual planar flip models including domino tilings.
- **Sébastien Desreux, Martín Matamala, Ivan Rapaport, and Éric Rémila**, *"Domino tilings and related models: space of configurations of domains with holes"* (`https://arxiv.org/abs/math/0302344`, preprint, 2003) — Full text read (`arXiv:math/0302344v1`); proves that height functions of domino tilings form a distributive lattice matching local-flip order (Propositions 3.5 and 3.15, Corollaries 3.16 and 3.18), crediting height functions to Thurston (1990).
- **Éric Rémila**, *"The lattice structure of the set of domino tilings of a polygon"* (`https://doi.org/10.1016/j.tcs.2004.03.020`, *Theoretical Computer Science* 322 (2004), no. 2, 409–422) — Cited via bibliographic record only (publisher copy not read; related height-function distributive-lattice construction read in full in Desreux et al., `arXiv:math/0302344`); primary source on the distributive-lattice structure of domino tilings of polygons under local flips.
- **Ezgi Kantarcı Oğuz and Mohan Ravichandran**, *"Rank polynomials of fence posets are unimodal"* (`https://doi.org/10.1016/j.disc.2022.113218`, `arXiv:2112.00518`) — settles width $m = 2$ (fence posets).
- **Thomas McConville, Bruce E. Sagan, and Clifford Smyth**, *"On a rank-unimodality conjecture of Morier-Genoud and Ovsienko"* (`https://doi.org/10.1016/j.disc.2021.112483`, `arXiv:2008.13232`) — prior work on the fence poset rank-unimodality conjecture.
- **Dennis Stanton**, *"Unimodality and Young's lattice"* (`https://doi.org/10.1016/0097-3165(90)90004-g`) — unimodality in Young's lattice on rectangles versus non-rectangular shapes.
- **Hugo Parlier and Samuel Zappa**, *"Distances in domino flip graphs"* (`https://doi.org/10.4169/amer.math.monthly.124.8.710`, `arXiv:1608.07072`) — diameter (top rank) of rectangular domino flip graphs.
- **Jianhang Ai, Vassilis Karagiannis, Ondřej Kuželka, and Christos Pelekis**, *"On the probability that a discrete IFR random variable exceeds its mean"* (`https://arxiv.org/abs/2610.24726`, preprint, 2026) — Full text read (arXiv:2610.24726v1); background remark cited in the companion paper.
- **Robert A. Proctor**, *"A Dynkin diagram classification theorem arising from a combinatorial problem"* (`https://doi.org/10.1016/0001-8708(86)90095-2`, *Advances in Mathematics* 62 (1986), no. 2, 103–117) — Cited as background via zbMATH review Zbl 0639.06006 (the publisher article itself was paywalled and not read).
- **Richard P. Stanley**, *"Log-concave and unimodal sequences in algebra, combinatorics, and geometry"* (`https://doi.org/10.1111/j.1749-6632.1989.tb16434.x`, *Annals of the New York Academy of Sciences* 576 (1989), no. 1, 500–535) — Full text read (author PDF scan); background survey on unimodality, log-concavity, and q-binomial coefficients cited in the companion paper.
- **Sergi Elizalde and Bruce E. Sagan**, *"Partial Rank Symmetry of Distributive Lattices for Fences"* (`https://doi.org/10.1007/s00026-022-00600-8`, 2023) — a neighbouring result on partial rank symmetry of distributive lattices for general fences.
- **Author(s) cited in companion paper**, *"Chainlink Polytopes and Ehrhart-Equivalence (E. Kantarci Ogu (arxiv:2211.08382)"* ([arXiv:2211.08382](https://arxiv.org/abs/2211.08382))
- **Author(s) cited in companion paper**, *"Dimer face polynomials in knot theory and cluster algebras ( (arxiv:2408.11156)"* ([arXiv:2408.11156](https://arxiv.org/abs/2408.11156))
- **Author(s) cited in companion paper**, *"Unimodality and Cluster Algebras from Surfaces (W. Kang, K.  (arxiv:2508.04396)"* ([arXiv:2508.04396](https://arxiv.org/abs/2508.04396))
- **Author(s) cited in companion paper**, *"q-rationals and dimers (V. Ovsienko, 2025) (arxiv:2510.16270)"* ([arXiv:2510.16270](https://arxiv.org/abs/2510.16270))
- **Author(s) cited in companion paper**, *"Unimodality of q-Fibonomial coefficients for small cases (B. (arxiv:2605.12822)"* ([arXiv:2605.12822](https://arxiv.org/abs/2605.12822))

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `DominoFlips/Verify.lean`, and local specification comparisons recorded in `DominoFlips/receipt.json`) have been run; independent Palomar Comparator verification of `Solution.lean` against `Challenge.lean` and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
