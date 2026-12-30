# Comparing dependent triangles with their short edges

For a family A of small types on the interval, the dependent
inner test for A along the first coordinate implies that
restriction to the two short edges is an equivalence. The
target is the sum of a section f of A, an interval map g
in the terminal fiber, and a path from f(1) to g(0).

## Experiment

Use dependent transport to define both edge values at a
point with coordinates i and j. On the overlap of i = 1
and j = 0, remember the original matching path with the
orientation required by the pushout diagram. A pointwise
cone supplies a section over the horn. Apply the given
inner equivalence and merge the two proofs of membership
in the horn. The resulting cone retains the corner square.

## Integration

Use this square in two ways. First, it identifies the
three fields of the resulting pair with the supplied
data by dependent homotopy induction. Second, when the
input is the restriction of a triangle, it gives a path
over the comparison of the two order witnesses. Apply
dependent horn gluing to the pointwise identity family
of the two triangles. Cancellation of the same inner
equivalence, followed by function extensionality, gives
the left inverse on curried triangles. The two laws yield
contractible fibers of the displayed restriction itself.

## Downstream checks

The client states the test with the original interval
expressions, applies the theorem under a flat lock and
checks all three projections. The first projection agrees
with that of the side and diagonal restriction for arbitrary
terms. The formal build passed 1,033 jobs. The audit covered
8,070 declarations and verified eight proof dependencies.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.ShortEdges
lake env lean -j1 ../../experiments/ShortEdges/Examples.lean
lake env lean -j1 ../../experiments/ShortEdges/Checks.lean
```
