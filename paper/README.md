# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Exact finite checks for domino flips on rectangles and Young diagrams. | Section 7 | 3 s |
| `paper/figures/figdata.py` | Board data for the three data figures, taken from the bundled checker. | not named in the text | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate the proof and verification schematic, Figure 1. | not named in the text | 2 s |
| `paper/figures/make_hero.py` | Generate Page-1 wide-banner hero graphic (source canvas: 6.50in x 1.80in, 300 DPI). | not named in the text | 1 s |
| `paper/figures/make_lattice_and_flat_rows.py` | Generate Figure 2: 3 x 4 flip lattice (11 tilings, 14 flips) and centered flat-row stacks for 3 x 6 and 3 x 8. | not named in the text | 1 s |
| `paper/figures/make_staircase_vs_rectangles.py` | Generate Figure 3: 40-square staircase dip vs unimodal 5 x 6 and bulk log-concavity curvature. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-28-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `decd91ba7c82a779d3e482d0740a05985ce8649ee55c71eee6c401846408b9a3`; of this copy: `f0f9d784e7f5b4be687c01c2a9ac62f1aff596eb2cdb438ff70e3cecb8a1c9d9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
