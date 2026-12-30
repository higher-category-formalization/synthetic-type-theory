# Coherent local lifts and the Grothendieck construction

## Stage 1. The composition test

The first experiment used the opposite simplicial set to access the
Cartesian API of HCFP at 93779082. The tested declarations are integrated
in [Cocartesian](../../formalization/Cocartesian/).

* Pullback of an inner fibration to a simplex gives a quasicategory.
  This includes all strict fibers. Comparing this presentation with
  iso-inner families in a type theory still requires a model comparison.
* Individual local lifts suffice **with** the triangle closure predicate
  by HTT 2.4.2.8. Coherent selection is stable under base change and
  recovers individual lifts by testing at a point.
* In the homotopy category of an inner fibration over a quasicategory,
  the overlap lemma uses existence of Cartesian factorizations. It
  avoids assuming uniqueness of those factorizations in the homotopy
  category. This is the cancellation needed for the varying square.

The next test must derive the triangle closure predicate from a family of
lifts varying over the entire square. Applying HTT 2.4.2.8 without this
step would still require the composition hypothesis in arXiv v1.

## Stage 2. Composition from the varying choice

[LICS 2026, Theorem 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/LIPIcs.LICS.2026.52/LIPIcs.LICS.2026.52.pdf#page=13)
credits Rob Schellingerhout. The following argument uses simplicial sets.
The inner fibration input and the local Cartesian test after duality
are the HTT counterparts. A comparison of this test with contractibility
of the internal dependent triangle type is a separate obligation.

Pull back to an arbitrary 2-simplex. In the Cartesian orientation let
the lifted triangle have edges over 01 and 12 both local. Apply the
selection to the entire square of arrows from r to 1+s, targeting the
given edge over 12 at parameter s. Name the four lifted arrows by their
base edges 01, 02, 11, 12. Their sources form a square

```
       a
  A ------> B
  |         |
c |         | b
  v         v
  C ------> D
       d
```

All four faces evaluate to commutative squares in the homotopy category.
The right side at r = 1 of the cube of lifts factors through the base
edge 12 via meet. Work first over this edge. The other three edges of
this face are Cartesian there, so d is Cartesian and vertical, hence an
isomorphism. Its image in the original homotopy category remains invertible.
The lifts over 01 and 02 are globally Cartesian since every simplex with
such a final edge factors through the edge. The lift of 11 is compared
to a degenerate edge. Hence c is Cartesian and both a followed by b
and b followed by the lift of 12 are Cartesian. The overlap lemma gives
invertibility of a. Evaluating at r = 0 now proves the desired composite
is Cartesian for the chosen lift over 01. A Cartesian factorization
replaces it by the original short edge. Descending the long edge back
to the original base gives exactly the local property.

This verifies the geometric implication without a composition assumption.
The proof only uses one parameter square after base change and one
singleton for the existence of individual lifts. It still needs a
genuinely varying choice. It supplies neither TT syntax for this argument
nor uniqueness as an internal proposition.

## Stage 3. External Grothendieck construction

The reverse implication uses HTT 3.1.2.1. A lift of one edge in the
functor category with source T supplies a whole T-family of lifts.
The resulting criterion applies to arbitrary maps of simplicial sets.
This gives a two-way comparison at the level of existence. It does
not contract the space of coherent sections.

For each opposite-coded diagram we pulled back the ambient marked
universal fibration. The comparison is an isomorphism in the marked
slice. For a strict diagram of quasicategories on an ordinary base,
the comparison from its relative nerve is a Cartesian equivalence.
The latter uses the corrected variance in HTT 3.2.5.21 implemented by
HCFP. The edge comparison uses a Cartesian cylinder on the given
pullback, transports the cylinder across both endpoint isomorphisms,
then applies the universal action comparison. The two equivalences in
that calculation can depend on the edge and the chosen transition
functor. [OppositeCode](../OppositeCode/README.md) tests the conversion
from arbitrary covariant diagrams with unreversed fibers.

The tested files are now integrated as [Local](../../formalization/Cocartesian/Cocartesian/Local.lean),
[Transfer](../../formalization/Cocartesian/Cocartesian/Transfer.lean)
and [Cocartesian](../../formalization/Cocartesian/Cocartesian.lean).
Run `lake build` in this directory to check [the examples](CocartesianExamples.lean)
against the integrated package. See the [public API and qualifications](../../formalization/Cocartesian/README.md).

## Additional test. Natural selection

The quantified choice condition gives a single strictly natural family
of choices. The test used one request over the universal target pullback
and restricted the answer along each request map. The code now lives in
[Uniform](../../formalization/Cocartesian/Cocartesian/Uniform.lean).
Composition of lifts is a separate condition and strict uniqueness
of the choice has not been assumed.
