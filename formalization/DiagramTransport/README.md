# Transformations of space-valued diagrams

For any simplicial set `B : SSet.{u+1}` and `F G : B ⟶ spaces.{u}`,
`RSTT.Simplicial.DiagramTransport.diagram_weak F G` proves that HCFP's
actual `diagramRightMappingToSections` is a geometric weak equivalence.
There is no quasicategory condition on B.

The source is a right mapping space in the diagram object. The target
consists of sections of the family for G pulled along the projection
of the family for F. A simplex of the target therefore gives a map of
the two classified families with a simplicial parameter. The comparison
applies equally to nonrepresentable diagrams.

## Review of the pilot

* `Sections.brown` uses a graph factorization among Reedy fibrations over
  a common base. It transports the equivalence of the relative objects
  of arrows and functions to simplicial sections without a fibrancy
  assumption on the indexing shape.
* `counitBox` in `Box` proves the relative lifting
  result for arbitrary bisimplicial parameter inclusions. `extend`
  specializes to horizontal parameters. Together with the coding of
  maps in `Function` this proves that restriction to the actual row has
  the right lifting property against all monos.
* `Real.motion_weak` applies directed univalence with both endpoints
  fixed. `Real.cylinders` recovers the parameterized cylinder object.
  `Real.runPath` and `Real.other` cover the same base prism. Their
  initial maps agree. The endpoint comparison `Real.comparison` is a
  homotopy on the entire simplicial set of transformations.
* `Prism` confines access to HCFP's private lemmas. The comparison
  uses the projection equation, a general mapping-space equivalence
  and the lemma comparing two lifts. No Yoneda full faithfulness or
  representability premise enters the construction.

This is the comparison on maps for the chosen classifiers. The endpoint
comparison is homotopical. It gives no strict equality between two
choices of prism fillers, or a strict functor choosing fillers compatible
with every composite. The classification of category-valued diagrams
and an internal universe formation rule are separate questions.

Run `lake build` and `lake env lean -j1 Checks.lean` in this directory.
