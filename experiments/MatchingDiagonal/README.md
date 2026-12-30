# The local-edge test as diagonal restriction

For a small family A over I and a section f, mark a value x in
A(i) with a path from x to f(i) when j = 0. The diagonal restriction
of sections of this marked family is invertible exactly when f
satisfies the local-edge test. Both implications are terms in the
internal language, usable in an arbitrary environment.

## Experiment

Gather a section of the marked family into its values and its
marks. Currying the values gives a dependent triangle. The marks
are equivalent to pointwise paths on the lower edge by dependent
transport from j = 0. On the diagonal the same construction reduces
the marks to the single path at the initial point. To construct an
extension, first remove the chosen transport loop at the canonical
boundary point. This avoids any requirement that order proofs
compute by reflexivity.

## Integration

Function extensionality compares pointwise marking with a path of
sections. Two squares now relate restriction to the fixed-edge
test. Path induction compares application of endpoint evaluation
with evaluation of a path. A second induction compares the two
order witnesses at the origin. This second calculation includes the
inverse comparison path from `TT.common`. It is essential for the
first and diagonal edges to agree with the specified orientation.
Substitution from an open interval context keeps the proof checks
small. The resulting terms use the actual interval and diagonal.

## Downstream checks

The formal build passed 1,337 jobs. The audit covered 10,907
declarations and checked nine proof dependencies. The client spells
out the marked family and restriction without the internal test
abbreviation, checks both implications under a flat lock and applies
each implication to a hypothesis in the open context of A and f.
Neither direction assumes innerness or a simpliciality witness.

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.MatchingDiagonal
lake env lean -j1 ../../experiments/MatchingDiagonal/Examples.lean
lake env lean -j1 ../../experiments/MatchingDiagonal/Checks.lean
```
