# Constant data on the lower zero locus

## Experiment

Given k(j) = 0, clip the input of k by meeting it with j.
The upper bound for this clipped function identifies the lower
endpoint with zero on the test provided by the local unary rule.
The test depends on k and j.

## Integration

For each simplicial D, precompose a function (k(0) = 0) → D
with the map from that test to k(0) = 0. Locality picks a value
of D. The recovery theorem applied to a constant function gives
the retraction equation. This extension makes no global choice
of a proof of k(0) = 0.

## Downstream checks

The client applies the retraction rule under a flat lock and
specializes to the identity at zero. The formal build passed 901
jobs. The audit checked 8,042 declarations and two proof dependencies.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.MarkedAccess
lake env lean -j1 ../../experiments/MarkedAccess/Examples.lean
lake env lean -j1 ../../experiments/MarkedAccess/Checks.lean
```
