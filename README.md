# The Minimum Area of a Universal Rectangular Container

**Jerry Anunrojwong** · Yale School of Management

[Paper on SSRN](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7878318) · [Paper (PDF)](universal-rectangle-packing.pdf) · [LaTeX source](universal-rectangle-packing.tex) · [Lean verification](verification/lean/README.md) · [Guide to the proofs](verification/lean/MANUSCRIPT.md)

The pieces are rectangles with positive side lengths at most one and
total area at most one. We may rotate each piece independently. Pieces
may touch along their boundaries, but their interiors must be disjoint.

How small a rectangular container can we choose **before** seeing the
pieces and still be certain they will fit?

We prove that the minimum area is

$$
\sqrt{8/3}\approx 1.633,
$$

resolving a conjecture of Januszewski (2002). The unique optimal
dimensions are $`\sqrt{2}`$ and $`2/\sqrt{3}`$, up to interchange.
Quarter turns suffice, even for countably infinite families, and
allowing arbitrary rotations cannot improve the bound.

**Knowing in advance that all the pieces are squares saves no area.**

A rectangular container is *universal* if it can hold every family of
rectangles satisfying the side and area bounds above. For containers
of area less than $`\sqrt{3}`$, Theorem 2 reduces universality to
three tests. It suffices to try a unit square, two equal squares of
total area one and three equal squares of total area one, each family
separately.

## Reading the paper

Section 2 shows why these three families force the lower bound even
when the squares may tilt.

Sections 3–6 construct a packing. We stand the longest pieces side by
side and try to pack the remaining pieces above them in rows. When a
row fails to fit, the failure itself tells us how to rearrange the
pieces. Figure 1 shows the idea with just three pieces. In the main
case, we build two stacks from opposite corners and use the failed
rows to bound how far the stacks must slide apart.

Section 7 gives the running time for $`n`$ unsorted rectangles. The
construction takes $`O(n\log\log n)`$ exact arithmetic operations
and comparisons, or $`O(n)`$ time with a constant-time floor operation
on $`[0,2000n]`$. Both versions use linear space. Linear time is optimal
up to a constant factor, since we must report a placement for each piece.

## Checking the Lean proof

The proof is analytical. The Lean formalization uses no numerical
packing certificates. It covers both theorems, both propositions,
all fourteen numbered lemmas and the time and space bounds.

| To inspect | Start here |
| --- | --- |
| Admissible families, rotations and boundary contact | [Statement.lean](verification/lean/Universal/Statement.lean) |
| The original finite problem with total area one | [Request.lean](verification/lean/Universal/Request.lean) |
| Theorems, propositions and corollaries | [Paper.lean](verification/lean/Paper.lean) |
| Local hypotheses and conclusions of Lemmas 1–14 | [Lemmas.lean](verification/lean/Lemmas.lean) |
| Each section of the paper and its proof files | [Guide to the proofs](verification/lean/MANUSCRIPT.md) |

To check the bundled Lean export, use Bash, Python 3.9 or later with
`lzma` and the [pinned Lean toolchain](verification/lean/lean-toolchain).
From the repository root, run

```bash
cd verification/lean
./check-exports.sh --bundled
```

This runs six checkers without downloading Mathlib. The final line
should read `All six export checks passed`. The [verification guide](verification/lean/README.md)
also explains how to rebuild from source, replay the imported libraries
and reproduce the export. See the [verification record](verification/lean/reports/validation.txt)
for the results.

## Building the paper

Download or clone the full repository to obtain the manuscript, document
class, bibliography style and references.

From the repository root, run `./rebuild.sh` with pdfLaTeX, BibTeX and
latexmk installed. The figures are drawn in TikZ. The script writes
the PDF next to the source and keeps intermediate files in `.build/`.

To check the distributed files before rebuilding, run
`shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS`
on Linux.

## Use of AI

ChatGPT assisted in developing the proof and drafted the manuscript.
It also tested the constructions on finite examples and produced the
Lean formalization.

## License

Copyright © 2026 Jerry Anunrojwong. All rights reserved, subject to the
[limited permissions in LICENSE](LICENSE). You may read and compile the
paper and run the Lean verification locally for private, noncommercial
study or verification. The license grants no permission to redistribute
the work or use it commercially.

The INFORMS class, bibliography style and third-party material in the
Lean export retain their own terms. See the
[upstream notices and licenses](verification/lean/exports/NOTICE.txt).
