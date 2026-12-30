# A threshold argument for every simplex

From `formalization/TriangulatedModel` run

```sh
lake build TriangulatedModel.ThresholdFaces
lake env lean -j1 ../../experiments/IntervalThreshold/Checks.lean
lake env lean -j1 ../../experiments/IntervalThreshold/Examples.lean
```

## Inserting one coordinate

Let A be any nontrivial bounded lattice. A point of Δⁿ is a descending
sequence with x₀ = 1 and xₙ₊₁ = 0. The vertex vₖ has k initial ones
among the n coordinates. The tests in `Threshold` contain the coordinates,
allow deletion of any coordinate, are pairwise comparable in the
pointwise order, and take values in {0,1} at each vertex. No monotonicity
of a test is required in the input.

Insert z between xₖ and xₖ₊₁. On the larger simplex, compare the test f
ignoring z with the coordinate z. At vₖ, both z = 0 and z = 1 are
available. If f(vₖ) = 0, then the choice z = 1 rules out z ≤ f.
Putting z = xₖ₊₁ yields f ≤ xₖ₊₁. If f(vₖ) = 1, taking z = 0 rules
out f ≤ z and gives xₖ ≤ f. Iteration yields `Tests.coordinate`.
Every test is a coordinate or an endpoint, and vertices detect all
pointwise inequalities between tests.

`ThresholdFamily` takes a family F over Δⁿ. Application at any accepted
argument must be accepted, and restriction at any vertex must be an
accepted unary test on Δ¹. With the usual lattice operations on tests,
`Tests.normal` derives

    F(x,i) = F(x,0) ∨ (F(x,1) ∧ i).

Consequently `Tests.unary` proves both bounds. `Tests.endpoint_detection`
tests equality at every admissible argument. The downstream example
includes the non-linearly ordered lattice Fin 2 × Fin 2.

## Extracting one branch from a comparison

A pointwise disjunction of inequalities does not immediately choose a
single branch on the entire simplex. `ThresholdProbe` gives a categorical
criterion for making that step. Here the probes take values in ordinary
types. The simplex probe must invert the unit of a reflection, as in
the probe test of A7. It is a retract of a cube probe with a right
adjoint. The latter is a colimit hypothesis motivated by A8 together
with the flat and component adjunctions.

For a comparison locus presented by a pushout, the cube probe takes
the pushout to a pushout of types. Its two images cover that pushout.
Retracting selects an entire branch on the simplex probe. In
`ThresholdFaces`, the two faces map into the interval square and
their union inclusion is inverted by reflection. The readings of
the left and right faces satisfy the two opposite inequalities.
Every pair of interval readings is read from the square. Under these
conditions `Readings.comparison` gives pairwise comparability of the
tests, and `Readings.local_bounds` combines this result with the
insertion argument.

These modules isolate a sufficient mechanism at the level of ordinary
categories. They do not construct the reflection, the adjunction or
the face data from the raw LICS rules. In particular a passage from
the tests on Δⁿ to internal locality for all dependent targets would
still need a descent argument. See also `../GluingCoverage` for the
syntactic result under the explicit locality test and `../IntervalSite`
for a concrete site where that test survives a failure of the global
bounds.
