# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact finite checks for domino flips on rectangles and Young diagrams. | Section 7 | 3 s |
| `paper/figures/figdata.py` | Board data for the three data figures, taken from the bundled checker. | not named in the text | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the proof and verification schematic, Figure 1. | not named in the text | 3 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero graphic (source canvas: 6.50in x 1.80in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_lattice_and_flat_rows.py` | Generate Figure 2: 3 x 4 flip lattice (11 tilings, 14 flips) and centered flat-row stacks for 3 x 6 and 3 x 8. | not named in the text | 1 s |
| `paper/figures/make_staircase_vs_rectangles.py` | Generate Figure 3: 40-square staircase dip vs unimodal 5 x 6 and bulk log-concavity curvature. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program


The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Written-tier hermetic replay for Section 4, Prop. 7(1): brute-force flip graphs against a column-sweep transfer matrix on the worked rectangles and on the 40- and 76-square staircases; the bijection L(3,2k) = L_k, flip-edge correspondence, rank formula and S_k(q) on 3x2 to 3x16 (transfer matrix to 3x20); the bijection L_k -> J(P_k) and the covers of P_k to k = 6; pairwise meets, joins and order comparisons in L_k to k = 4; exhaustive signed-matching cancellation to k = 5 and the involution Phi on all 29,678 admissible UM-words for 2 <= k <= 8; event-free counts, strict positivity and log-concavity failures to k = 60; 44 companion rectangles; Table 1; Sylvester, Stanton and Proctor checks; Box 1; and 3/3 negative controls.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-31-v9 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v8 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `decd91ba7c82a779d3e482d0740a05985ce8649ee55c71eee6c401846408b9a3`; of this copy: `f0f9d784e7f5b4be687c01c2a9ac62f1aff596eb2cdb438ff70e3cecb8a1c9d9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
