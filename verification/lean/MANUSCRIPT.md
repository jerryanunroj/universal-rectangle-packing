# From the paper to the Lean files

The pieces are rectangles with positive side lengths at most one and
total area at most one. We may rotate each piece independently. What
is the smallest area of a rectangular container that we can choose in
advance to hold every such finite or countably infinite family?

The [paper](../../universal-rectangle-packing.pdf) proves that the
minimum area is $`\sqrt{8/3}`$. Only the box with sides $`\sqrt{2}`$
and $`2/\sqrt{3}`$ attains it, up to interchange. The lower bound
allows arbitrary rotations. The construction uses only translations
and quarter turns.

Start with [Paper.lean](Paper.lean) for the main results and
[Lemmas.lean](Lemmas.lean) for individual steps. We omit the common prefix
`Universal` where the context is clear. The [verification guide](README.md)
explains how to run the checks.

## What counts as a packing?

[Request.lean](Universal/Request.lean) starts with a finite family
of total area exactly one. It puts the lower left corner of each
unrotated rectangle at the origin. [Statement.lean](Universal/Statement.lean)
allows countably many pieces and total area at most one. It puts the
center at the origin. In both conventions the closed pieces must stay
inside the container. Their boundaries may touch, but their interiors
must be disjoint.

The lemma `shift_eq` in [Euclidean.lean](Universal/Euclidean.lean)
translates between the two conventions. The theorem `rigid_iff` shows
that allowing arbitrary distance-preserving maps gives the same
possible images of a rectangle as rotations and translations.
The key observation is that distances to the center and to the
midpoint of one edge determine a point up to reflection.

The proof uses three representations of a packing.

* **Arbitrary rotations.** [Motion.lean](Universal/Motion.lean) records
  the center and a unit vector along the first axis of the rectangle.
  Turning that vector counterclockwise by a right angle gives the second
  axis. `Pose.angle` and [`Article.arbitrary`](Universal/Article.lean)
  connect these vectors to the angles in `Article.Fits`.
* **Quarter turns.** [Indexed.lean](Universal/Indexed.lean) records
  the lower left corner, width and height of each placed rectangle.
  [Axis.lean](Universal/Axis.lean) proves that this description is
  equivalent to `Article.Fits` with angles restricted to zero and a
  quarter turn. Two pieces may be separated along either axis, with
  equality allowed so that their edges may touch.
* **Lists of pieces.** [Pieces.lean](Universal/Pieces.lean) and
  [Layout.lean](Universal/Layout.lean) let the construction reorder
  the pieces without losing their labels. Even congruent pieces are
  tracked separately. An upright tile has short side `w` and long
  side `h`. Turning the tile exchanges them, so a shelf test always
  reads its current width and height. The lemma `finite_coords`
  in `Indexed.lean` recovers one placement for each label in a finite
  subfamily.

## Theorems 1 and 2 and Proposition 1

**Why a smaller box fails.** Test the same box separately with one,
two and three equal squares, each family of total area one.
[Squares.lean](Universal/Squares.lean) shows how the pair and the
triple constrain the width even when the squares may tilt.
[Walls.lean](Universal/Walls.lean) extends the argument to the edges
of the horizontal band common to all the squares.
[Sharp.lean](Universal/Sharp.lean) constructs the tilted triple and
proves the exact width bound when the strip height is at least one
side length and less than twice that length.
[SingleRow.lean](Universal/SingleRow.lean) gives the corresponding
bound for any finite number of equal squares with sides parallel
to the box.

**Why the optimal box works.** [Finite.lean](Universal/Finite.lean)
combines the packings for the two choices of base. There are two
ways to pass to an infinite family. [Compact.lean](Universal/Compact.lean)
uses the finite intersection property for closed sets of placements.
[Diagonal.lean](Universal/Diagonal.lean) follows Section 2 and takes
a diagonal subsequence of the finite packings produced by Proposition 2.
Both arguments allow a piece to move each time the family grows.

**Equality and examples.** [Main.lean](Universal/Main.lean) orders the
sides and proves uniqueness up to interchange. [Variants.lean](Universal/Variants.lean)
shows why the side bound is necessary, why adding one square can
bring the total area up to one, and why squares alone require the
same minimum area. [Examples.lean](Universal/Examples.lean) shows
that all three tests are needed and that at area $`\sqrt{3}`$ they
cease to force the optimal side lengths. It also checks the prescribed
orientations and the three-piece example in Figure 1.

## The 14 numbered lemmas

Lemma 1 is `Universal.Lemmas.lemma1`, and the other names follow the
same pattern. Each lemma uses only the hypotheses of the step it
describes. For example, a shelf test can fail even when the pieces
fit, as Figure 7 illustrates. The assumption that *no* packing exists
appears separately in the structure `Bad`, which the geometric proof
uses in its argument by contradiction.

In Sections 3–6, we stand the longest pieces side by side in a row `P`.
The first piece that does not fit in this row is the *overflow* `S`.
We lay the remaining pieces, including `S`, flat and try to pack them
above the row on horizontal *shelves*. The first piece on a shelf is
its *leader*. The overflow has the longest long side among the pieces
left, whereas the first leader `F` has the longest short side. They
can be different pieces.

A piece is *small* if it fits by itself in the gap beside `P`. When
the shelves fail, the proof uses the widths that blocked them to decide
which pieces to put in the gap and which to turn. In Section 6 the
turned pieces form a lower stack. A second stack descends from the
opposite corner. Mark the vertical lines meeting the upper stack on
which the two heights add up to at least the height of the box.
The total width of these marks bounds how far the stacks need to
slide apart.

| Lemma | Main files | What to check |
| --- | --- | --- |
| 1. Common band | [Band](Universal/Band.lean), [Chord](Universal/Chord.lean), [Projection](Universal/Projection.lean) | At every height in the common band, `Pose.common_band` places a fixed horizontal interval inside the square. It also bounds the length of a chord at a suitable height. Both endpoints of the band are allowed. |
| 2. Shelf bound | [Shelves](Universal/Shelves.lean), [Details](Universal/Details.lean) | `Crash.step` records which pieces fit on a shelf and which piece forces the next one. The sharper area bound uses a piece whose width equals the long side of the overflow. |
| 3. Turning a row | [Turn](Universal/Turn.lean), [Details](Universal/Details.lean) | `Kept` records why each piece left upright was too long to turn. If any piece stays upright, the row covers strictly more area above the reference line than the triangle estimate requires. |
| 4. The gap | [Strip](Universal/Strip.lean), [Gap](Universal/Gap.lean) | `select` reaches the target with one piece, a pair, or a group whose total area is at most one and a half times the target. `Mode` specifies when we may combine the two lists of small pieces, split according to whether their long sides exceed the gap width. |
| 5. Lower bound on the gap | [ShortBounds](Universal/ShortBounds.lean), [Retry](Universal/Retry.lean) | `thirds` gives the bounds needed to combine the lists. Either a repeat test succeeds with the overflow and first leader still present (`RepeatTest`), or all the small pieces fit in the gap. |
| 6. Last piece | [Last](Universal/Last.lean), [Tests](Universal/Tests.lean) | `Least.last_leads` shows exactly how the test that turns only the last piece can fail. Every piece except the last fits on the first shelf. The last piece must start the second shelf and fails there. |
| 7. Two heights | [Tests](Universal/Tests.lean), [Few](Universal/Few.lean) | `Tests.two_heights` combines the widths blocked at two heights. `three_square` and `three_ineq` rule out three or more large pieces after the overflow. |
| 8. Raising the triangle | [Arc](Universal/Arc.lean), [Two](Universal/Two.lean), [Wide](Universal/Wide.lean) | `Tests.lengths` lets the two large pieces stand above the overflow. `column_change`, `semicircle` and `column_price` bound the area above the raised reference line. `Tests.placement` gives the packing. |
| 9. Sliding the stacks | [Profiles](Universal/Profiles.lean), [Slide](Universal/Slide.lean), [OrderedSlide](Universal/OrderedSlide.lean) | In `slide_ordered`, both the slide distance and the width of every upper piece must exceed the total width of the marks. We may keep any subsequence of the lower stack that fits, in its original order. |
| 10. Two lengths | [LongBounds](Universal/LongBounds.lean), [Retry](Universal/Retry.lean) | The first failed test on the longer base gives a positive area allowance. Its square root is bounded in terms of the gap width and the height of the first leader. |
| 11. Room for the slide | [LongRow](Universal/LongRow.lean), [Columns](Universal/Columns.lean) | `Pivot` identifies the length of the first piece that takes the standing width past the shorter side, allowing ties. `Groups.placement` fits the pieces into three columns. |
| 12. First block | [Cover](Universal/Cover.lean), [FirstBlock](Universal/FirstBlock.lean) | The first block runs from just after the first leader through the second leader. Filtering it by height recovers exactly the upper stack, up to order and with multiplicities. |
| 13. Cost of the marks | [Profiles](Universal/Profiles.lean), [Cover](Universal/Cover.lean), [Rates](Universal/Rates.lean), [Groups](Universal/Groups.lean) | `span` measures the total width of the marks. `realign` matches vertical lines through the stacks to horizontal lines through the failed shelves. `price` integrates the resulting area bound. |
| 14. Linear cut | [Breaks](Universal/Breaks.lean), [Triangle](Universal/Triangle.lean), [CutTime](Universal/CutTime.lean) | The algorithm uses median breakpoints to decide where to turn the row in linear time without sorting or grid lookups. If the input is sorted, the two returned lists concatenate in the original order. |

For the shorter base, [Alone](Universal/Alone.lean) handles the case
where only small pieces follow the overflow. [Edge](Universal/Edge.lean)
handles one remaining large piece. [EdgeExample](Universal/EdgeExample.lean)
checks the packing and area comparison for the two large pieces in
Figure 6.

For the longer base, `Groups` records the failed shelf test and the
fact that the first leader fits. It divides the other pieces into two
groups of small pieces and the upper stack. Here `d` in Lean is the
paper's $`\lambda`$, the square root of the area allowance. The paper's
$`d`$, the excess of the row width over the shorter side, is `dist P`
in Lean. [Compare](Universal/Compare.lean) finishes the width comparison
and handles an empty upper stack. [StacksExample](Universal/StacksExample.lean)
checks the packing in Figure 7 and the profiles and marked interval
in Figure 9.

## Proposition 2 and the machine model

For any admissible family of $`n`$ rectangles, the algorithm accepts
the pieces in any order and returns a placement for each input label.
It uses linear space and takes $`O(n\log\log n)`$ arithmetic operations
and comparisons. With constant-time floor on $`[0,2000n]`$, it takes
$`O(n)`$ time.

[Asymptotics](Universal/Asymptotics.lean) defines `BoundFor`. The same
program must work for every input size and every admissible choice of
side lengths. [Output](Universal/Output.lean) defines `Realizes`. The
placements may appear in any order, but each label must occur exactly
once. The rectangle at that label must be a translation of its input
rectangle, possibly after a quarter turn.

There are two layers of proof.

1. [Complexity](Universal/Complexity.lean) defines `Alg.construct` with
   explicit placements and a first accounting of work. [Algorithm](Universal/Algorithm.lean)
   finds the row. [ShortJob](Universal/ShortJob.lean) and
   [LongJob](Universal/LongJob.lean) handle the two possible bases.
   [EdgeJob](Universal/EdgeJob.lean) turns the row to make the
   right column. [Fill](Universal/Fill.lean), [FlatJob](Universal/FlatJob.lean)
   and [Recheck](Universal/Recheck.lean) separate exact failures from
   successful rounded tests. The geometric inequalities have already
   been proved in Sections 3–6.
2. [RAM/Algorithm](Universal/RAM/Algorithm.lean) proves that one program
   in [RAM/Machine](Universal/RAM/Machine.lean) produces those positions.
   The syntax permits only the listed operations. [RAM/Context](Universal/RAM/Context.lean)
   defines a uniform bound for a family of inputs. [RAM/Recursion](Universal/RAM/Recursion.lean)
   permits a recursive call and a second call depending on its result.
   [Rank](Universal/Rank.lean) and [RAM/Select](Universal/RAM/Select.lean)
   implement linear selection using two rounds of medians of triples.
   The costs of both recursive subproblems are included.

[RAM/Steps](Universal/RAM/Steps.lean) expands the list operations,
counting sort and grid lookups. List lengths are cached. A word holds
a real number, an integer counter or a pointer. Arithmetic, comparisons,
constant-size records and indexed access take bounded time. The
container dimensions are fixed constants. Exact reals and comparisons
are part of this model.

[RAM/Prepare](Universal/RAM/Prepare.lean) charges for constructing the
tables. For a nonempty input, the geometric grid of Section 7.1 has

$$
\text{first point}=\frac{1}{8000n},\qquad
\text{ratio}=1+\frac{1}{8000}.
$$

[RAM/Probe](Universal/RAM/Probe.lean) uses binary search with a table
of midpoint offsets and a fixed number of registers. In floor mode
the proof shows that each argument lies in the permitted interval.
[RAM/Counting](Universal/RAM/Counting.lean) accounts for initializing
the buckets, distributing the pieces and traversing the buckets.

[RAM/Main](Universal/RAM/Main.lean) keeps two counters. The first
counts instructions that can allocate a bounded number of words,
including calls and copies. The second counts search iterations
that reuse the same registers. Both contribute to running time.
For space, the first counter suffices once we account for the input,
initialization and fixed registers. The bound holds even if no memory
is reclaimed. [RAM/Unique](Universal/RAM/Unique.lean) compares the
execution with a fuel-based interpreter. `Executes.unique` proves
that the result and both counts are uniquely determined.

[Output](Universal/Output.lean) gives finite bounds, including the empty
input. [Asymptotics](Universal/Asymptotics.lean) derives the stated
orders using Mathlib's `IsBigO`. The theorem concerns mathematical
programs on a unit-cost real RAM. Compilation to machine code,
bit complexity and stability of floating-point approximations are
outside its scope.
