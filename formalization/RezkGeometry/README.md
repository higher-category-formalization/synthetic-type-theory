# Interpreted Rezk types and Proof Transfer for RS §10

Run `lake build` and `lake env lean Checks.lean`. The main namespace is
`RSTT.Simplicial.Split.Classified`. The input is a bisimplicial set X in
the two-index presentation `Double.{u}` and a proof
`h : IsReedyFibrant (obj X)`. The free type declaration has no ordinary
or point arguments. Its realization is the constant display with value X.
X may have nontrivial horizontal arrows and vertical homotopy.

## Open products and pointwise isomorphisms

The `SectionTransfer` modules work in the split model at every legal
environment. The results for ordinary products are in `External.Real`
and the shape versions in `External.Real.Shapes`, both under
`RSTT.Simplicial.Split`.

- `theorem103` realizes the equivalence between inverse data on a
  transformation and inverse data at each argument. The component
  calculations of 6.3 and 6.5 give pointwise cancellation paths.
  Ordinary or relative extensionality, interpreted for those families,
  gives the two paths of transformations.
- `theorem104` realizes isomorphism extensionality. The local
  reflection result is abstracted over an arbitrary edge and applied
  to the assembled arrow. Computation on the arrow field reduces
  the inverse laws to the local proof of 10.2.
- `pointwise` and `isoExt` supply the actual evaluating sections over
  any specified readings of the input and output families. Their
  `Stable` conclusion includes levelwise weak equivalences of total
  spaces, a section after every parameter restriction, and a commuting
  square for these maps. The [independent applications](../../experiments/RezkSection/TransferExamples.lean)
  check definitional agreement with the forward maps in RezkComparison.
- `theorem109` closes the interpreted Rezk predicate under products.
  The proof uses the local interpretation of 5.6 and a homotopy retract
  of the product of the based isomorphism families. Every local ordinary
  and relative function extensionality obligation is discharged.
- `External.Real.tests_iff` characterizes this predicate in any context
  by two Reedy trivial fibrations. These are the projections of the
  interpreted horn filler family and the finite two-triangle family
  over its source. `Projection.trivial` permits any specified readings
  of these families. `Classified.ordinaryTests` and
  `Classified.shapeTests` start with a free complete Segal space and
  give both tests for the resulting product. The projection statements
  concern the actual displays in the split model. Comparing those
  displays with restriction maps of exponential objects is a further
  geometric step.

## Stage 2. A type parameter and two inverse triangles

`interpretation h t` reads the type formation derivation t using the
open Reedy model and pulls it to the empty input. The comparison concerns
**inhabitance** of that actual family. `valid_iff` also identifies this with
validity in all legal environments over the empty context.

- `rezk_iff h` identifies inhabitance of the interpreted Rezk predicate
  with HCFP's `IsCompleteSegalSpaceSpec (obj X)`. The Segal comparison
  uses `FreeSegal.segalSpace`.
- The internal change of presentation in `RezkTransfer` uses RS 5.12 to
  exchange paths from the chosen composites for triangles with fixed
  boundary. Both inverse arrows are retained. Retractions in each
  direction suffice for the contractibility comparison.
- `Wall`, `Cells` and `Legs` compute both short faces and the collapsed
  long face, with the identity at the correct endpoint. `Read` identifies
  the resulting dependent families. `Assembly` constructs a pair of
  fillers from arbitrary compatible triangles. All these calculations
  retain an arbitrary parameter W.
- `Presentation.iso` identifies the total space of the new inverse data
  with the exponential by the finite weight E of A.25.
  `comparison` identifies its source projection and `edgeComparison`
  identifies its edge projection, including the commutative squares.
  The source test is equivalent to HCFP completeness under the Segal
  hypothesis.
- `idtoiso_at` computes the actual underlying arrow at reflexivity using
  J and the projection computation. It agrees with the edge of the
  degenerate finite diagram over any W. For a complete Segal space,
  `compareIdentity` also gives a relative path from **any** inverse
  diagram over x to the degenerate diagram at x. This path fixes the
  source. It need not fix the underlying edge. The two selected inverse
  triangles are not claimed to be judgmentally degenerate.

The useful boundary is the pair of projection comparisons. Comparing
only the sets of inverse witnesses at vertices would lose the Reedy
lifting condition. Comparing the entire original syntax to the finite
weight by a strict isomorphism would demand more than the proof uses.

## Stage 3. Transferring both directions of RS 10.10

`Rays.local_iff` passes between the two internal discreteness predicates.
`Rays.compare` identifies the space of lines with their starting point
specified with evaluation at zero. `discrete_iff h` gives the corresponding
Reedy trivial fibration test. Discreteness here allows higher paths.

`all_arrows` identifies inverse choices for all arrows with a section of
the finite edge restriction. Under completeness the source restriction
is trivial. A section of the edge restriction then makes evaluation at
zero a retract of that source test. In the other direction a groupoidal
zero row gives a Kan complex, so the edge restriction is itself trivial
by the geometric lifting lemma. `group_iff h` identifies the interpreted
groupoidal predicate with completeness, the Segal condition and
groupoidality of the homotopy category of the zero row.

`transfer h` is the ordinary Lean equivalence
```lean
Groupoidal.DiscreteTest (obj X) ↔
  IsCompleteSegalSpaceSpec (obj X) ∧ IsGroupoid (rowZero.obj (obj X)).HomotopyCategory
```
`forward` uses the local interpretation of the synthetic argument,
including relative extensionality for the square and ordinary weak
function extensionality for cancellation. `backward` interprets
`Internal.backward`. The audit follows both proofs and rejects dependence
on the earlier geometric §10.10 or its two full implications.
The geometric lemmas on the zero row and on extending inverse triangles
remain shared. No extension to the syntax or internal universe is used.

## Transport, functors and representable isomorphisms

[PathAction](SectionTransfer/PathAction.lean) works in
`RSTT.Simplicial.Split.External.Real`. The predicate `RelativePath`
provides a path in the chosen Reedy path display over each legal
environment. Its two endpoint evaluations lie over the same name.
The displayed endpoint equations hold after every further change of
parameter.

* `read107` compares the covariant action of the arrow of idtoiso
  with transport by the equality eliminator.
* `read108Edge` compares the two underlying arrows. For the full
  isomorphisms `read108` fills the needed contraction by
  `inverseContr` at the target arrow. This discharges the local
  extensionality use in 10.2.
* `represented1011` gives inverse data at evaluation of the supplied
  family of equivalences on the identity. `identify1011` realizes
  the resulting path in a Rezk type. `identifyAt` accepts semantic
  sections for both the Rezk structure and family of equivalences.

These results interpret the specified terms in the split model.
Identification of the endpoints with operations in another presentation
of categories requires a comparison of those operations.
See the [client tests](../../experiments/RezkTransport/TransferExamples.lean).

## Closed families and actual exponents

[ClosedGeometry](ClosedGeometry/) extends the comparison from the
distinguished declaration to **every closed type** in its language.
`ClosedGeometry.closed_rezk w t` identifies inhabitation of the
interpretation of `rezk A` with HCFP
`IsCompleteSegalSpaceSpec (obj (interpretation w t).total)`.
The type A can be composite. Its name can land in a nonterminal
display. The right hand side uses the pullback of this display to
the closed context.

* [Diagrams](ClosedGeometry/Diagrams.lean) identifies the diagram
  objects with powers over that pullback, simultaneously for all
  shapes and inclusions. [Stage](ClosedGeometry/Stage.lean) applies
  the two interpretations of RS 5.5. This gives the Segal comparison
  at an arbitrary terminal-valued stage.
* [Finite](ClosedGeometry/Finite.lean) constructs a comparison over
  the source of the finite weight. Every reverse arrow is recovered
  from the appropriate short face. [Source](ClosedGeometry/Source.lean)
  verifies that the source projection in this comparison is the
  interpretation of the inverse-data formula. It uses the name of
  the original family throughout the comparison, including the
  equations on the rim.
* [Pi](ClosedGeometry/Pi.lean) uses function β, η and naturality of
  abstraction to compare the total of the ordinary function family
  with the actual exponential. [Exponents](ClosedGeometry/Exponents.lean)
  applies RS 10.9 in the split model. For a complete Segal space E,
  `ordinaryPower` proves completeness and the Segal condition for
  `Double.power (interpretation w t).total E`. The shape result
  `shapePower` proves the same for `Double.power (horiz (shape K)) E`.
  The last step is transport along the identified isomorphisms.

See the [review](../../experiments/ClosedGeometry/) and
[client examples](../../experiments/ClosedGeometry/Examples.lean).
