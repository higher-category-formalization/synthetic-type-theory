# Covariant Yoneda on the classifying diagram of finite pointed sets

This example imports the integrated [proof transfer](../../formalization/ReedyYoneda/README.md)
and the independent [classifying diagram](../ClassifyingDiagram/README.md).
It works with the actual forgetful functor from marked finite pointed
sets. A mark can be the basepoint.

For any small category C and a set-valued family F represented by a,
`Evaluation.transfer` proves that HCFP's join evaluation at c for
the classifying diagram of the category of elements is a geometric
weak equivalence. The representability hypothesis here is used to
obtain the left fibration from `Names.left`. The general theorem
`Native.yonedaWeak` accepts any Reedy left fibration.

`Evaluation.fiberIso` identifies the strict pullback in the codomain of
this map with the constant simplicial set on F(c). A simplex first
becomes a grid over the constant grid at c. Its initial marking is
equivalently an arrow from a to c. Vertical restriction composes this
arrow with an identity, giving naturality of the comparison.
`Evaluation.readValue_weak` gives a weak equivalence with this constant
simplicial set as target.

`Evaluation.skeleton` applies the comparison to the skeleton.
`Evaluation.allPointed` uses the category of finite pointed carriers
in Type 0 with the universe lift in `Pointed.Val`. Both use the free
pointed set on one generator. The comparison does not replace the
classifying diagram by a vertically constant ordinary nerve. It is the
**fiber over one vertex** that is constant up to isomorphism.

Run `lake build` and `lake env lean Checks.lean` in this directory.
The latter also tests the public API example of ReedyYoneda.
