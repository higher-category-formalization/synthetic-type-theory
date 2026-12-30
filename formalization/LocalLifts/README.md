# Local lift spaces

Use `import LocalLifts` and open `RSTT.Grothendieck.Dual.LocalLifts`.
This package uses the HCFP revision of [Cocartesian](../Cocartesian/).
The orientation inside the namespace is Cartesian. For a cocartesian
problem use `opFunctor.map p`, so the requested target represents the
original source. No quasicategory assumption on the base is necessary.

## What is the witness space?

[Comparison](LocalLifts/Comparison.lean) forms the full simplicial
subset of the arrow object on the locally Cartesian edges. The map
`project p` sends an arrow to its image in the base and its target in
the total space. For any request r over T, `space r` is the simplicial
section space over the map classifying r. Its vertices correspond
bijectively to actual cylinders over the specified base map with the
specified target and with local lifts at all vertices of T. The
[family comparison](LocalLifts/Space.lean) describes maps from K to
this space by the same cylinders over T × K and commutes with changes of K.

## Which hypotheses are needed?

* For **one input**, [point_contractible](LocalLifts.lean) uses only an
  inner fibration and a vertex of the witness space. The space is Kan
  and its terminal map has a simplicial homotopy inverse.
* For **one fixed base edge** and varying targets, `fixed_iff` reduces
  existence to the individual requested vertices. Under this condition
  `fixed_of_vertices` and `relative` extend witnesses over every
  monomorphism in the extra parameter. The positive-dimensional
  [prism proof](LocalLifts/Fixed.lean) uses the local test on the
  final vertical edge of the boundary. No lift at any unrequested
  target is needed.
* For **varying base arrows**, `display_trivial_over` suffices if the
  base cylinder factors through a map over which the pullback is
  Cartesian. For all requests at once, `localLift_criterion` identifies
  trivial Kan fibrancy of the projection for the opposite of an
  inner fibration with the external cocartesian fibration condition.
  The forward direction uses coherent selection and the reverse
  direction uses a [marked prism](LocalLifts/Prism.lean).
* For **strictly natural choices**, `cleavages` identifies the vertices
  of `choices p` with the existing `Dual.Cleavage p`. Given one such
  choice for an inner fibration, `choices_extend` extends arbitrary
  families of choices relative to a simplicial subset.

These are statements in simplicial sets. The equalities in a request
are strict and locality is the HTT predicate. An interpretation of the
internal dependent horn type with a path in the boundary still needs
a comparison to this presentation. Contractibility imposes no strict
identity or composition laws on the chosen lifts.

See the [reviews](../../experiments/LocalLifts/README.md) for the
changes in hypotheses. To build, audit and run the examples, use

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/LocalLifts/Examples.lean
```
