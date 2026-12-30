# Simpliciality of the marked display

## Experiment

Given a family D over B and t in D(x), an element of the display
over a matching row h consists of r in D(y) and a path to t for
every transport of r along an entry of h. The comparison paths
therefore live in D(x), while the first component lives in D(y).
Locality at both endpoints is sufficient.

## Integration

Apply locality of identity types in D(x), then locality of products
over the row index, followed by locality of dependent sums over
D(y). The test for simpliciality varies over pairs of interval
points. At each test, locality of homotopy fibers supplies the two
endpoint hypotheses for any map of simplicial types. The row index
is arbitrary.

## Downstream checks

A client spells out the transport equations with interval-indexed
marks and checks the preliminary locality result under a flat lock.
The formal build passed 915 jobs. The audit covered 8,212 declarations
and verified two proof dependencies.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.MarkedSimplicial
lake env lean -j1 ../../experiments/MarkedSimplicial/Examples.lean
lake env lean -j1 ../../experiments/MarkedSimplicial/Checks.lean
```
