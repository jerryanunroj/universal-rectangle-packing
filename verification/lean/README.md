# Checking the Lean proof

[Repository home](../../README.md) · [Paper](../../universal-rectangle-packing.pdf) · [Proof map](MANUSCRIPT.md) · [Verification record](reports/validation.txt)

The pieces are rectangles with positive side lengths at most one and
total area at most one. We call any finite or countably infinite family
satisfying these conditions *admissible*. We may rotate each piece
independently. Pieces may touch along their boundaries, but their
interiors must be disjoint.

We must choose a rectangular container **before** seeing the pieces.
The container is *universal* if it holds every admissible family.
What is the least possible area of a universal container?

Theorem 1 gives the minimum area and the unique dimensions, up to
interchanging the sides.

$$
W=\sqrt{2},\qquad H=2/\sqrt{3},\qquad WH=\sqrt{8/3}.
$$

Quarter turns suffice in this box. Even if we allow arbitrary rotations,
no smaller area works. The lower bound already follows from three
families of squares. Try a unit square, two equal squares of total area
one and three equal squares of total area one, each family separately
in the same box. By Theorem 2, a box of area less than $`\sqrt{3}`$
is universal if and only if it passes all three tests.

## Reading the statements

Two short files state the problem using only Mathlib.

* [Request.lean](Universal/Request.lean) asks the original finite
  question. The total area is exactly one. Each piece may be translated
  with or without a quarter turn. For the lower bound, the file
  also defines `RigidPacking`, which allows any map preserving distances
  on each piece, including a reflection.
* [Statement.lean](Universal/Statement.lean) allows countably many
  pieces and total area at most one. `Fits` asks for a packing of one
  labelled family. It gives each piece a center and an angle from a
  specified set. The closed rectangles must lie in the box and their
  interiors must be pairwise disjoint. `UniversalBox` asks for such a
  packing for **every** admissible family.

[Paper.lean](Paper.lean) collects the main results in the namespace
`Universal.Paper`. [Lemmas.lean](Lemmas.lean) states the hypotheses and
conclusions of all fourteen numbered lemmas. To see the definitions,
statements and axioms as Lean prints them, read the
[output](reports/statements.txt) of [Audit.lean](Audit.lean).

| Declaration in `Universal.Paper` | Conclusion |
| --- | --- |
| `original` | Every finite family of rectangles with positive side lengths at most one and total area exactly one fits in the optimal box using only translations and quarter turns. |
| `theorem1` | The optimal box holds every admissible family using quarter turns. Allowing arbitrary rotations changes neither the minimum area nor the optimal dimensions. |
| `theorem2` | Below area $`\sqrt{3}`$, a box is universal if and only if it passes all three square tests. Equivalently, its longer side is at least $`\sqrt{2}`$ and its shorter side at least $`2/\sqrt{3}`$. |
| `proposition1` | In any box that passes the three tests, the longer side is at least $`\sqrt{2}`$. If the shorter side is less than $`2/\sqrt{3}`$, the area is at least $`\sqrt{3}`$. |
| `proposition2` | One fixed program takes an admissible family of $`n`$ rectangles in any order and returns a labelled packing in linear space. It uses $`O(n\log\log n)`$ arithmetic operations and comparisons, or $`O(n)`$ time with constant-time floor on $`[0,2000n]`$. |
| `rigid_minimum` | Even for finite families of total area one, allowing arbitrary distance-preserving maps leaves the minimum area and optimal dimensions unchanged. |
| `minimum_areas`, `finite_area_one` | The same minimum is attained for squares alone, for rectangles with sides parallel to the box, for arbitrary rotations and for finite families of total area one. |
| `six_percent_more` | Even with 6% extra area, a universal box cannot have either side shorter than the corresponding optimal side. |
| `sharp_cutoff` | A box with sides one and $`\sqrt{3}`$ passes all three tests although its shorter side is less than $`2/\sqrt{3}`$. This explains the strict area cutoff in Theorem 2. |
| `tilted_triple` | Three equal squares may use less width if the middle one tilts. The theorem gives the exact minimum width when the strip height is at least the side of a square but less than twice that length. |

## Two proofs that the optimal box suffices

The geometric proof first packs every admissible finite family.
Compactness then gives placements satisfying all the constraints at
once. A second proof, [`Universal.Article.by_program`](Universal/Diagonal.lean),
runs the verified algorithm on longer and longer initial segments of
the family. It takes a single subsequence along which the placement of
every fixed piece converges.

[Dependencies.lean](Dependencies.lean) checks the proof terms. The
[dependency report](reports/dependencies.txt) identifies geometric
lemmas the two proofs share and confirms that neither proof invokes
the other's main result.

## Quick replay from the bundled proof

Use Bash, Python 3.9 or later with `lzma`, and the official Lean
distribution selected by [lean-toolchain](lean-toolchain). With elan
on the path, run the following commands from this directory. The first
command can require a download if the pinned toolchain is missing.

```bash
lean --version
python3 inspect_export.py --summary
./check-exports.sh --bundled
```

This route reads [the compressed export](exports/universal.ndjson.xz)
and [the root list](exports/roots.txt). It needs no Lake build,
Mathlib checkout or external arithmetic solver. The export expands to
about 282 MB. Allow additional space for the checkers. The script uses
six checkers supplied with the toolchain, in order.

1. Nanoda with [the axiom whitelist](nanoda.json)
2. The Lean kernel in export mode
3. `leanchecker-paranoid`
4. `lean4lean`
5. `con-leche`
6. `con-ron`

Before replay, the script checks that the export contains every
declaration on the root list. All six checkers then read the same
bytes. They count declarations differently, so their totals can
differ. Some share components. If all six accept, the script prints
`All six export checks passed`.

To see what the inventory and type checker each catch, run
`python3 test_export.py`. [The script](test_export.py) first verifies
that `con-leche` accepts the original proof. It then runs two negative
controls on temporary copies.

1. Remove Theorem 1 from the list of required declarations. The
   inventory must reject the omission.
2. Keep the declaration but replace its proof with its statement.
   The inventory still passes. The type checker must reject the
   replacement at Theorem 1.

The distributed files are never modified.

To inspect the logical expressions straight from the export, run

```bash
python3 inspect_export.py --show Universal.Request.Original Universal.Paper.original
python3 inspect_export.py --show Universal.Article.Fits Universal.Article.UniversalBox Universal.Paper.theorem1
```

This reader prints definition bodies and theorem types with binder names
derived from the bound-variable indices. Universe arguments of constants
are omitted in the display. The reader checks the inventory and axiom
names. The six replay commands do the type checking.

## Rebuilding from source

Use Git, elan and a network connection for missing dependencies.
[The manifest](lake-manifest.json) pins all nine dependencies, including
Mathlib at `9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52`. On a new checkout
the Mathlib cache saves compilation time. Do not update the manifest
to a new version when reproducing the proof.

```bash
lake exe cache get
lake build Universal
./kernel-check.sh --fresh
```

The last command also works on its own once the dependencies are
available. It rebuilds the project, checks the manifest against the
checked-out revisions, traverses the imports, runs the statement and
dependency audits, inspects all project declarations, and replays each
compiled project module. The `--fresh` flag additionally replays the
entire import closure from an empty kernel environment. Without the
flag the final full-library replay is skipped. The two export routes
are separate from this command.

To export from a source build and run the same six checks, use

```bash
./check-exports.sh
```

For an additional comparison with the distributed file, use

```bash
COMPARE_BUNDLE=1 ./check-exports.sh
```

This compares the uncompressed byte streams before replay. It is a
reproducibility check for the pinned build. To retain the freshly
checked stream in a new file, set `SAVE_EXPORT` to its path when
running `check-exports.sh`. The path must be unused. Set `PYTHON` to
select a different Python interpreter or `LEAN_NUM_THREADS` to adjust
the Lean worker count. Both scripts change to their own directory.

## Audit scope

[Universal.lean](Universal.lean) imports both public entry points.
The project contains 155 proof modules, including the import-only root.
[The source audit](source_check.py) checks reachability, the 22 direct
Mathlib imports and obvious proof escapes. [Roots.lean](Roots.lean)
inspects the axiom dependencies of all 5,599 project declarations,
including generated helpers. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. There are no admitted theorems,
additional axioms or calls to native evaluation in the proofs.

Lean generates three unsafe runtime implementations of constructor
discriminators for `Verdict`, `Model` and `Code`. The audit recognizes
these by exact name and rejects any other unsafe project declaration.
None is a proof or a root of the logical export. The bundled export
contains the dependencies of 2,925 public roots, including 1,745
theorem declarations. These counts include generated names.
[The notices](exports/NOTICE.txt) describe the upstream material.

The [validation report](reports/validation.txt) records the checks on
the distributed version. Kernel acceptance establishes the statements
as formalized. Readers still need to judge whether the definitions and
the model of exact real arithmetic capture the claims in the paper.
