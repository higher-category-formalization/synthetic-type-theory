# Vertex detection inside the interval calculus

The pilot started with ordinary evaluation and transport at two points of an
arbitrary cube. A second pass tested the finite induction that moves an order
cut along a list of coordinates. The final pass used the actual sorted triangle
and then the comparison display from `UnaryProjection`. The twelve checked
modules now run from `FlatParameters.VertexEvaluation` through
`FlatParameters.VertexConclusion`.

For each adjacent pair (u,l) in the list from 1 to 0, an insertion tests the
order x ≤ y against a vertex c ≤ d. Two readings give the truncated alternatives
x ≤ l or 1 ≤ c, and d ≤ 0 or u ≤ y. Assuming x ≤ u, either the cut passes to l
or one obtains x ≤ y immediately. The branch with 1 ≤ c ≤ d ≤ 0 uses
transitivity. No decision procedure for interval points occurs. The
multi-coordinate theorem `Probes.Threshold.vertexDetection` takes actual
insertion data and simplex tests for each gap.

For an interval, both insertion slots use the same triangle. The maps
(x,t) ↦ (f(x),t) and (x,t) ↦ (f(t),x) on t ≤ x yield
`edgeDetection`. Given the reflection units and A7 tests of `UnaryDescent`,
pointwise order of two flat interval endomaps follows from order at the two
endpoints. The point at which they are evaluated is ordinary.

Apply this twice on a flat line of data (f,i,D,h) to compare f(1) ∧ i, f(i)
and f(1). Both endpoint inequalities follow from `Comparison.flatBounds`.
The interval set law and the resulting witness give locality at each point
of the line. `Threshold.atEdge` discharges dimension one of the actual
comparison display. `Threshold.gluingFromHigher` still takes the A6 rule at
level one, the two sets of unit data and triangle tests, and the locality
tests in dimensions at least two. It makes no claim of unrestricted Phoa.

Run from `formalization/FlatParameters`.

```sh
lake build FlatParameters.VertexConclusion
lake env lean -j1 ../../experiments/VertexDescent/Examples.lean
lake env lean -j1 ../../experiments/VertexDescent/Checks.lean
```

The pilot build passed 809 jobs. The downstream examples and the six proof
dependency tests passed. The audit found only the standard Lean axioms among
7,384 local declarations.
