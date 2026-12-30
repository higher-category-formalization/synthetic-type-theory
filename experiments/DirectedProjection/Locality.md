# Locality at every gluing parameter

The construction in [the first experiment](README.md) takes the four
tests on the family as an input. Two of them can now be removed. This
experiment concerns arbitrary parameters and the original two point
tests of the category code. It uses the same syntax and rules.

## Review 1. Which tests may be empty?

Write Local W A for the contractible-fiber predicate on A → (W → A)
that sends a point to its constant function. The test W for Rezk
completeness is the walking isomorphism. For simpliciality the test
varies over pairs i, j in the interval and is (i ≤ j) ∨ (j ≤ i).
Working over a variable pair gives no specified point of W. A rule
requiring one cannot discharge this goal.

[LocalFunctions](../../formalization/FlatParameters/FlatParameters/LocalFunctions.lean)
proves locality of dependent functions from locality at each argument.
The inverse of the constant-function map takes the selected centers
argument by argument. The two identities follow by function
extensionality and contraction in those fibers.

## Review 2. Does a dependent sum have the same property?

[LocalSeed](../../formalization/FlatParameters/FlatParameters/LocalSeed.lean)
pairs a constant first component with the center selected for the
second component. It records how the first projection of the selected
witness computes on a constant pair. [LocalPair](../../formalization/FlatParameters/FlatParameters/LocalPair.lean)
transports this entire construction along the comparison path provided
by the first component. At reflexivity the seed is recovered.

For a diagram in the sum, [LocalTriangles](../../formalization/FlatParameters/FlatParameters/LocalTriangles.lean)
uses the resulting point as the inverse. On a constant pair, contraction
in the base fiber compares the selected witness with the canonical one.
In the other direction, the selected path ends at the diagram obtained
by pairing its two projections. Pair elimination and function
extensionality give a path back to the original diagram.
[LocalLaws](../../formalization/FlatParameters/FlatParameters/LocalLaws.lean)
checks the required conversions using only the indicated β reductions.
[LocalSums](../../formalization/FlatParameters/FlatParameters/LocalSums.lean)
then applies the derived quasi-inverse criterion. Neither closure proof
uses a point of W.

## Review 3. Are these the original point tests on the specified family?

[LocalGluing](../../formalization/FlatParameters/FlatParameters/LocalGluing.lean)
first transports locality along the equivalence of P(y) with the
fiber of the display projection at y. It applies the function rule
to maps out of an arbitrary small type D and the sum rule over the base.
[LocalTests](../../formalization/FlatParameters/FlatParameters/LocalTests.lean)
specializes the result to the original two tests, evaluating the second
at each pair of interval variables. [LocalDiagram](../../formalization/FlatParameters/FlatParameters/LocalDiagram.lean)
uses the actual decoding of category-valued diagrams and checks
conversion to the total projection. The condition D is instantiated
at i = 0 in the telescope of an arbitrary diagram and an interval point.

[LiftedSlice](../../formalization/FlatParameters/FlatParameters/LiftedSlice.lean)
discharges the two point tests for every p of type Cat in an unrestricted
context. With p in a flat context, `fromLiftsTyped` and `readsFromLifts`
require `SubtypeTest.comparison` and the square and coherent line tests
on this gluing. The last example instantiates the first premise by
`Realization.comparison` under its own local premise. This supplies
neither a proof of those remaining conditions nor an external
interpretation of the constructed map.

## Verification

From the repository root run

```sh
cd formalization/FlatParameters
lake build FlatParameters.LiftedSlice FlatParameters.SliceRealization
lake env lean -j1 ../../experiments/DirectedProjection/LocalExamples.lean
```
