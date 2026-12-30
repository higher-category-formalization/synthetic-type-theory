# Groupoidal complete Segal spaces as spaces

Import `RezkAxes` for the comparison of the two axes of a groupoidal complete
Segal space with its diagonal. The only direct package dependency is
[RezkComparison](../RezkComparison/README.md). The proofs work for arbitrary
universes. They concern the geometric interpretation of Riehl–Shulman
Proposition 10.10. [RezkGeometry](../RezkGeometry/) separately transfers
the object-language derivation.

## Which spaces agree

For a bisimplicial set `X`, let `W` denote geometric weak equivalences of
simplicial sets. The maps in the following diagram insert degeneracies
in the other direction.

```text
 X(0,•)     ────►     diag X     ◄────     X(•,0)
object space           X(n,n)               zero row
```

* [YonedaBridge.Axes](YonedaBridge/Axes.lean) defines both maps in
  `RSTT.YonedaBridge.Axes` and proves strict naturality before localization.
  `horizontal_weak` puts the right leg in `W` for any Reedy fibrant `X`.
  `vertical_weak` puts the left leg in `W` when `X → 1` is a Reedy left
  fibration. The common argument uses the diagonal theorem for levelwise
  weak equivalences and first-vertex maps lifting against all monomorphisms.
* [GroupoidAxes.Comparison](GroupoidAxes/Comparison.lean) defines
  `GroupoidalCSS X` in `RSTT.RezkComparison.GroupoidAxes`. It requires
  Rezk completeness and a groupoid homotopy category for the zero row.
  `criterion` identifies this condition with the Reedy left fibration test
  above via the endpoint criterion of §A.27 and geometric §10.10.
  Fibrancy follows from the terminal map in the reverse direction.
* `verticalKan` and `horizontalKan` make both axes Kan complexes.
  The natural isomorphism `axes` compares their images in the Kan homotopy
  category for any diagram of groupoidal complete Segal spaces. No Kan
  condition on the diagonal is required.
* `level` exhibits a levelwise weak equivalence from the constant diagram
  on the object space. `changeLevel` puts every simplicial operator in
  `W`. For a map between groupoidal complete Segal spaces, `levelwise_iff`
  detects levelwise weak equivalences on the horizontal zero row.

## Recovering a space from its coherent nerve

[GroupoidAxes.Restriction](GroupoidAxes/Restriction.lean) constructs
`Coherent.project A` from the diagonal of the coherent nerve to any
simplicial set `A`. In degree n it restricts a map `Δ[n] × I[n] → A`
to the graph of the functor from `[n]` to the indiscrete groupoid
on its vertices. Here `I[n]` is the nerve of that groupoid.
The composite from the zero row is an isomorphism. `Coherent.embed`
is a strictly natural section. Both the projection and section lie in
`W` for every quasicategory. For Kan `A`, `Coherent.groupoidal` and
`Coherent.object_projection` also identify the object space of this
groupoidal complete Segal space with `A` up to weak equivalence.

## Verification and examples

Run `lake build` and `lake env lean -j2 Checks.lean` here. The audit checks
module presence, allows only `propext`, `Classical.choice` and `Quot.sound`
in all declarations, and traces selected proof dependencies through
opaque proofs.

The original module names keep the [Yoneda comparison](../../experiments/YonedaBridge/README.md)
and [group examples](../../experiments/GroupoidAxes/README.md) on the same
source files. Their Lake libraries select the modules they use. Neither
experiment is imported by this package. The examples include nontrivial
loops on both axes and the diagonal, and a direct Kan proof for the
diagonal for one-object groupoids in universe zero.
