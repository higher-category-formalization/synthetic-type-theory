# Finite bi-inverse diagrams on ordinary categories

Run `lake build` and `lake env lean Checks.lean` here. The namespace is
`RSTT.ClassifyingDiagram.FiniteApplication`. This package connects
[FiniteDiagrams](../FiniteDiagrams) with [ClassifyingDiagram](../ClassifyingDiagram).

For a small category C, `finite` proves that evaluation at the source
of the shared arrow of the bi-inverse diagram is a Reedy trivial
fibration. The proof transports the ambient completeness test along
the isomorphism of its two presentations. It applies to every object
of `Pointed.Size` and `Pointed.All`, with separate tests
`finiteSkeleton` and `finiteAll` on the corresponding diagrams.

`row` identifies the homotopy category of the zero row with C.
Using the geometric comparison for RS 10.10, `criterion` gives

    Groupoidal.DiscreteTest (diagram C) ↔ IsGroupoid C.

`first` and `edge` express this criterion as lifting tests on the
endpoint of a line and the shared arrow of the finite diagram. In
particular `groupoid` covers classifying diagrams of the groupoids
used as coefficients in [FinGeometry](../FinGeometry). Such a
space can carry nonidentity loops. Geometric discreteness is compatible
with those loops.

For finite pointed sets the fold identifies two distinct inputs, so
it has no left inverse. `skeleton` and `allPointed` show that neither
classifying diagram passes the discreteness test. Both pass the
completeness test. The argument keeps all pointed functions and
retains isomorphisms in the vertical simplicial direction.

These are geometric statements. They can be combined with a comparison
to an interpreted RSTT predicate when that comparison is available.
The checks audit all local axioms and selected proof dependencies.

The canonical Lean sources for FiniteApplications now live in [formalization/RezkExamples](../../formalization/RezkExamples/). This experiment builds those same modules and retains its own checks.
