# Groupoidal complete Segal spaces and the two axes

This experiment follows the geometric form of Riehl–Shulman §10.10.
The input for a bisimplicial set `X` consists of Rezk completeness and
the assertion that the homotopy category of its zero row is a groupoid.
Write `W` for HCFP's geometric weak equivalences of simplicial sets.

[RezkAxes](../../formalization/RezkAxes/README.md) contains the three
general modules. The local `GroupoidComparison` library builds
`GroupoidAxes.Comparison` and `GroupoidAxes.Restriction` from that tree.
The dependency on `YonedaBridge` supplies the same `YonedaBridge.Axes`
source used in the integrated package. The examples below remain local.

## General comparison

`GroupoidAxes.Comparison` depends on `RezkComparison.Discrete` and
`YonedaBridge.Axes`. The latter module contains the diagonal argument
independently of Yoneda. These two modules suffice for the comparison,
without the finite-set examples or any particular presentation as a nerve.

* `criterion` identifies the groupoidal CSS condition with the map
  `X → 1` being a Reedy left fibration. The proof uses the initial
  endpoint test for §A.27 and both directions of geometric §10.10.
  In the reverse direction the fibration condition itself supplies
  Reedy fibrancy.
* `verticalKan` and `horizontalKan` give Kan complexes on both axes.
  The maps below repeat a simplex in the other direction using
  degeneracies. They are strictly natural and lie in `W`.

```text
X(0,•)   ────►   diag X   ◄────   X(•,0)
vertical           (n,n)          horizontal
```

* `axes` identifies the two diagrams in the Kan homotopy category
  for any diagram of groupoidal CSS. No Kan hypothesis on the diagonal
  is needed. The horizontal leg works for every Reedy fibrant X.
* `level` gives a levelwise weak equivalence from the constant diagram
  on the object space. `changeLevel` applies to every simplicial operator.
  `levelwise_iff` shows that for maps between groupoidal CSS the
  horizontal zero row detects levelwise weak equivalences. This
  distinguishes homotopical constancy from strict constancy.

## Coherent nerves

`GroupoidAxes.Restriction` constructs an explicit natural projection
from the diagonal of the coherent nerve of any simplicial set A to A.
An n-simplex is a map from the product of Δ[n] with the nerve I[n]
of the indiscrete groupoid on its vertices. Restriction to the graph
of the order-to-groupoid inclusion gives the projection.
Its composite with the horizontal axis is an isomorphism.
`Coherent.embed` supplies a natural strict section. Both maps are weak
equivalences for any quasicategory A. If A is Kan, the coherent nerve
is groupoidal and the composite from the vertical axis to A is also a
weak equivalence.

## A nontrivial group

The example modules start with `GroupoidAxes.Loops`, which imports `HigherFin.Groups`. For every small
groupoid with two distinct endomorphisms at an object, each axis and
the diagonal of its classifying diagram has a nonidentity endomorphism
in its homotopy category. For the one-object groupoid with group
`Equiv.Perm (Fin 2)`, `Example.permutation_space` checks this with
the transposition. The two Kan complexes have genuine nontrivial loops
despite satisfying the geometric discreteness test. The diagonal loop
is detected by the strict retraction onto the nerve.

These statements concern the geometry of the chosen model. The
interpretation of the synthetic predicates and the transfer of the
object-language proof of §10.10 are separate steps.

For a group G in universe zero, `Decoration.kanDiagonal` also proves
that the **diagonal itself** is Kan. The map from the diagonal to
the nerve has the right lifting property against all monomorphisms.
Given a square grid with values in the one-object groupoid, retain the
diagonal chain and record the arrow from (i,i) to (i,j) for each
ordered pair. Off the diagonal these arrows can be chosen freely.
The two labels attached to each edge encode both orientations.
Extending the labels as functions of edges and normalizing at the
degenerate edge produces the required lift. The equality
`Decoration.computes` identifies this projection with the general
graph restriction. This proof does not assert diagonal Kan fibrancy
for every groupoidal CSS.

## Verification

Run `lake build` and `lake env lean -j2 Checks.lean` in this package.
The audit checks the full package for dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`, and follows selected proof bodies.
The package resolves `RezkComparison.Discrete` through the existing
`RezkComparisonPilot` forwarding package used by `HigherFin`. Its source
directory is the integrated `formalization/RezkComparison` tree.
