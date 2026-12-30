# Directed gluing over the diagram type

This experiment derives the directed gluing line of LICS §6.1 on the
[original syntax](../../formalization/TriangulatedSyntax/) in
[FlatParameters](../../formalization/FlatParameters/). The first result
takes values in the slice of the universe of types. For the actual slice
of the category code we keep two specific hypotheses explicit. There is
no dependency on a semantic model or an external classification theorem.

## Review 1. Which universe contains the parameter?

The previously checked gluing schema has a parameter X in the small
universe. C → Cat is in the next universe. The construction in
[DirectedGluing](../../formalization/FlatParameters/FlatParameters/DirectedGluing.lean)
works for open expressions over any telescope. In the telescope with C,
its diagram and an interval variable the sum and map are literally the
weakened sum and projection of the original programs. The type at each
point is still small. The distinguished section computes to the original
input and its image at zero and one. The substitution results account
for all binders of the fiber and the function out of the endpoint test.

## Review 2. Why can the terminal projection be used for univalence?

At zero, send a pair to the first component of its fiber witness
evaluated at reflexivity. The inverse is the distinguished section at
zero. One triangle computes and the other follows by induction on the
fiber path and extensionality using that I is a set. At one, the inverse
to the first projection fills the impossible branch by empty elimination.
Function extensionality gives the other triangle. Both arguments use
the checked quasi-inverse construction. The interval assumptions in
[GluingEquivalences](../../formalization/FlatParameters/FlatParameters/GluingEquivalences.lean)
are instantiated with the actual constants in
[GluingEndpoints](../../formalization/FlatParameters/FlatParameters/GluingEndpoints.lean).

The terminal path is obtained from the canonical idtoequiv map by
inverting it. `phiComputes` gives an identity from its image back to
the terminal equivalence. [TypeSlice](../../formalization/FlatParameters/FlatParameters/TypeSlice.lean)
transposes the line and retains this path. The term and both projections
have substitution and computation laws.

## Review 3. Can the same expression land in Cat/C?

For a flat category p with underlying type C the two inputs to
`fromTestsTyped` are

1. `SubtypeTest.comparison`, the proposition asserting uniqueness of
   flat coherent lift data for the single family over pairs of labels.
2. The flat four tests for the small gluing family on **(C → Cat) × I**.
   These are pointwise simpliciality, pointwise Rezk completeness, the
   square test and the coherent local lift test.

[GluingNames](../../formalization/FlatParameters/FlatParameters/GluingNames.lean)
uses the four-condition equivalence to obtain a name and its full
comparison of families. [GluingReading](../../formalization/FlatParameters/FlatParameters/GluingReading.lean)
evaluates that path at a diagram and interval point. At one, concatenate
with the univalence path of review 2. [GluingPaths](../../formalization/FlatParameters/FlatParameters/GluingPaths.lean)
lifts the path to the subtype by dependent pair elimination and path
induction. [CategorySlice](../../formalization/FlatParameters/FlatParameters/CategorySlice.lean)
then constructs the map into the actual slice.
[SliceComputation](../../formalization/FlatParameters/FlatParameters/SliceComputation.lean)
checks substitution in the named construction, both projections and
the underlying comparison for the map applied to the four tests.

The lifted code equality uses the specified terminal path. A further
higher equality identifying its projection with that path, and a
semantic identification with the
[external comparison](../VerticalSliceCompare/Split.md), are separate
claims. The existence of the required lift structure and its uniqueness
have to be proved independently.

## Review 4. Which tests follow internally?

[The locality experiment](Locality.md) proves both pointwise tests
without additional assumptions, for an arbitrary category code in
an unrestricted telescope. The resulting `fromLiftsTyped` keeps the
comparison for pairs and the two diagram tests on this family.
[LocalExamples](LocalExamples.lean) also combines it with the separate
reduction of the comparison for pairs.

## Verification

From the repository root, with the pinned Lean toolchain, run

```sh
cd formalization/FlatParameters
lake build FlatParameters.LiftedSlice FlatParameters.SliceRealization
lake env lean -j1 ../../experiments/DirectedProjection/Examples.lean
lake env lean -j1 ../../experiments/DirectedProjection/LocalExamples.lean
```
