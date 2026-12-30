# Yoneda transport and evaluation at the identity

This experiment isolates two comparisons needed by Proof Transfer.
The package depends on the pinned [CoherentYoneda](../../formalization/CoherentYoneda/)
and uses its comparison of strict representables with pullbacks of
the family of pointed spaces.

Fix a small quasicategory A and vertices x, y. The universe lift on A
matches the value universe of HCFP's presheaf category. Write J for
the actual printed Yoneda embedding and D for the chosen transport
from transformations to sections of a family of spaces.

## Evaluation of the composite

[Calculation](DiagramEndpoint/Calculation.lean) proves
`RSTT.DiagramEndpoint.value x y`. The following composite is a geometric
weak equivalence.

```lean
HigherToposTheory.rightMappingSpaceMap
    (printedYonedaEmbedding A) (ULift.up x) (ULift.up y) ≫
  printedYonedaRightMappingToSections x y ≫
  printedYonedaSectionIdentityEvaluation x y
```

The proof uses the calculation in the Kan homotopy category of the
value at the literal identity. The enriched calculation reduces to a
unit law. The comparison through the common cylinder is invertible
by the realization–singular presentation and the enriched mapping
space comparison. At the pinned revision the last lemma is private.
The module confines both uses of HCFP's `import all` to this file.

## Restricting the source

[DiagramEndpoint](DiagramEndpoint.lean) first proves `restrict x y`.
For a representable Jx, the comparison of its strict point slice with
the actual classified family has a geometric weak equivalence on
each vertex fiber by `Fixed.universal`. The factorization in
`cofinal` makes the comparison left cofinal on total spaces.
Consequently precomposition with it preserves the space of sections
up to homotopy equivalence.

The remaining factors are D on Jx and Jy and two changes by equality.
The theorem `sections x y h` takes exactly the weak equivalence h for
this instance of D. The wrapper `sections_of_all x y h` accepts the
uniform theorem for any base and pair of diagrams in the indicated
universes. This package supplies neither that hypothesis nor a general
theorem on evaluation at the identity. A separate comparison with
a transferred evaluation is needed before cancelling the two maps
after the map induced by J.

## Reproduction

In this directory run

```sh
lake build
lake env lean -j1 Checks.lean
```

[Checks](Checks.lean) audits the five declarations for axioms beyond
the usual Lean three. The dependency audit follows declaration types and
bodies, including opaque proofs and private helpers from HigherToposTheory
and LeanFormalizations. It stops at Init, Lean, Std, Mathlib and Batteries.
It requires the cylinder and strict fiber comparisons and rejects named
dependencies on the external Yoneda full faithfulness, the general
identity evaluation theorems and their derived transport comparison.
The conditional theorem is audited before applying it to a proof of
the general diagram comparison. An application of this theorem needs
its own audit of that argument.
