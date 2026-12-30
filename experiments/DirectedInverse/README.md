# Directed univalence for small Reedy left fibrations

[Theorem.lean](../../formalization/SpaceClassifier/DirectedInverse/Theorem.lean) proves the open degree-one
comparison from [DirectedUniverse](../DirectedUniverse/README.md) in the
split bisimplicial Reedy model. The Lean namespace below is
`RSTT.Simplicial.DirectedUniverse.Inverse`.

For the classifier `Spaces` of small Reedy left fibrations, the map from
horizontal arrows to functions between the two decoded families is a
weak equivalence at each horizontal degree. The forward map is exactly
[`Action.comparison`](../../formalization/SpaceClassifier/DirectedUniverse/Action.lean).
It evaluates a chosen lift of the initial point at the other endpoint.
The target contains **all maps** of the families over the parameter.

- `directed_univalence` proves `Action.directedUnivalence` with no extra
  hypothesis. `internal` uses
  [`Action.criterion`](../../formalization/SpaceClassifier/DirectedUniverse/Criterion.lean)
  to obtain a section of the split internal equivalence predicate over
  the universal pair of codes. `witnesses` proves that the display of
  these witnesses is a trivial Reedy fibration.
- `inverse` preserves both endpoints strictly. `applies` and `recovers`
  give vertical homotopies between the two composites and the respective
  identities after precomposition with arbitrary parameter diagrams.
  `natural` checks the reindexing equation for either chosen homotopy.
  The displayed homotopies concern the **total objects**. In particular
  the proof of `left_inverse` does not impose constant endpoints on the
  homotopy of codes. The internal result over the common base uses the
  separate fibration and equivalence criterion.

## The inverse

The construction specializes the weighted limit of
[Cavallo, Riehl and Sattler, Construction 6.1.4](https://arxiv.org/pdf/2607.02420v1#page=54)
to one arrow. Take two left fibrations A and B over Γ and a map
f from A to B over Γ. At an interval coordinate t the new family has
the form

```text
B ×_{Π(t = 0) B} Π(t = 0) A .
```

[Collage](../../formalization/SpaceClassifier/DirectedInverse/Collage.lean) implements this formula on
simplices. A cell carries a B-value and an A-value on every restriction
on which t is zero. They agree under f there. The resulting display over
Γ × Δ[1] restricts to A and B. Holding the A-input fixed gives an actual
lift starting at that input and ending at its image under f.

[Left](../../formalization/SpaceClassifier/DirectedInverse/Left.lean) proves the left fibration property
over arbitrary Γ. For a mixed simplex the entire initial region occurs
in the horizontal boundary, so a Reedy horn lift in B suffices. The
initial vertex test also requires extending an A-section over the initial
region. [Cut](../../formalization/SpaceClassifier/DirectedInverse/Cut.lean) clips the horizontal index to the
last vertex with t = 0. Moving from that clipping to the identity fixes
the initial region and preserves the vertical boundary.
[Fill](../../formalization/SpaceClassifier/DirectedInverse/Fill.lean) applies the relative lifting property
of RS (A.29) to this horizontal motion, extending the B-section while
respecting the A-data. No full straightening theorem is assumed.

[Size](../../formalization/SpaceClassifier/DirectedInverse/Size.lean) proves a bound for this construction.
If A and B have specified simplicial fiber presentations with slots in
`Type v` and `Type w`, the new display has a presentation with slots in
`Type (max v w)`. Only finite ordinal maps and natural numbers index the
raw restriction data. Naturality and compatibility contribute predicates.
Thus two codes at level u yield another code at level u even though the
parameter of the universal function lives at u + 1. The general bound
allows the ambient diagram level to vary independently of v and w.

[Ends](../../formalization/SpaceClassifier/DirectedInverse/Ends.lean) and [Name](../../formalization/SpaceClassifier/DirectedInverse/Name.lean)
realign the slots along both disjoint endpoints, preserving the original
codes and the specified element maps strictly.
[Functions](../../formalization/SpaceClassifier/DirectedInverse/Functions.lean) then applies this construction
once to the universal function. Pullback is precomposition with the
resulting map. No natural choice of an enumeration of every fiber is
needed.

## The composites

[Right](../../formalization/SpaceClassifier/DirectedInverse/Right.lean) compares the tautological lift of the
weighted limit with the one chosen by the action. The trivial fibration
of lifts gives a vertical homotopy over the input. Reading at the final
vertex and packing the function produces `right_inverse`.

For the other composite [Sweep](../../formalization/SpaceClassifier/DirectedInverse/Sweep.lean) carries a
point of an arbitrary arrow at t to its final fiber by lifting along
s ↦ max(t,s). Prescribe the comparison's chosen lift at t = 0 and the
constant lift at t = 1. The endpoints are disjoint, so (A.29) supplies
the entire family with these values fixed.
[Recovery](../../formalization/SpaceClassifier/DirectedInverse/Recovery.lean) maps the original family to
the weighted limit built from its action. Both endpoint restrictions
preserve the raw elements. Thus the map is an isomorphism at horizontal
degree zero. [Vertex](../../formalization/SpaceClassifier/DirectedInverse/Vertex.lean) proves that a map
between left fibrations over the same base with this property is a
levelwise weak equivalence, using HCFP's initial restriction maps.

[Codes](../../formalization/SpaceClassifier/DirectedInverse/Codes.lean) turns the family equivalence into
a homotopy of names via ordinary univalence, specifically
[`Ordinary.second_triv`](../../formalization/SpaceClassifier/DirectedUniverse/Restriction.lean).
Transposition gives `left_inverse`. [Path](../../formalization/SpaceClassifier/DirectedInverse/Path.lean)
passes the two vertical homotopies to simplicial homotopies at every
horizontal degree and applies the HCFP geometric weak equivalence theorem.

## Scope

This verifies the degree-one case relevant to the transport action in
[CRS, Theorem 6.2.5 and Remark 6.3.1](https://arxiv.org/pdf/2607.02420v1#page=57).
The proof uses the concrete transport chosen through RS (A.29). It does
not identify that choice strictly with the final-segment construction of
CRS 6.1.2. [DirectedTriangle](../DirectedTriangle/) handles the middle
face of a 2-simplex and proves the Segal condition. [SpaceCompleteness](../SpaceCompleteness/)
establishes Rezk completeness. A comparison of the action in every
degree, coherent across all simplicial operators, remains open.

The theorem concerns a semantic object in one model, with slots at a
specified Lean universe level. It requires neither a Segal parameter
nor resizing. It introduces no universe rules into the object syntax,
does not assert a hierarchy of cumulative universes, and does not settle
closure under arbitrary varying dependent products. The obstruction in
[Variance](../../formalization/SpaceClassifier/DirectedUniverse/Variance.lean) still
applies. Comparing with a modal or triangulated internal classifier is a
separate problem.

## Reproduction

With the pinned toolchain and the local dependencies in the manifest,
run from this directory

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) prints the main theorem dependencies, audits
every declaration in the package against `propext`, `Quot.sound` and
`Classical.choice`, and follows the proof of the internal statement
through the concrete transport, both composites and the lifting tests.

The canonical Lean sources for DirectedInverse now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
