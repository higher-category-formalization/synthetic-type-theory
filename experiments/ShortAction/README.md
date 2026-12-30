# Invertibility on sections of one line

Fix two small families A and B on I and α : Π i, A(i) → B(i).
Assume a term sending every local edge of A to a local edge of B.
For each family assume pointwise Rezk and Segal, choices of local
lifts, and innerness on the repeated-target triangle. If both α(0)
and α(1) are invertible, so is

    (Π i, A(i)) → (Π i, B(i)),   v ↦ λ i. α(i)(v(i)).

[ShortFinish](../../formalization/FlatParameters/FlatParameters/ShortFinish.lean)
derives the judgment in any environment. It requires invertibility
at just the two endpoints. The hypotheses and conclusion are ordinary
internal types.

## Review

* [ArrowFibers](../ArrowFibers/) supplies the action on the short pair
  with the matching path. `ShortAction.mainTyped` checks the conversion
  from arbitrary predicates to the actual local conditions on both
  families. [TransportStart](../TransportStart/) and α(0) give the
  equivalence on marked first edges. α(1) handles the second edge.
* A dependent triangle transforms by applying α at its first
  coordinate. Reading the diagonal commutes by computation. Reading
  short sides involves a path at the corner. One composite uses ap of
  a composite function on the comparison of two order witnesses. The
  other uses two successive path actions. `Arrow.pathBodyTyped` proves
  their equality by J. `ShortAction.liftedTyped` applies the constructor
  of the entire marked pair to that equality. No uniqueness of paths in
  B(1) is assumed.
* The equivalence of short pairs now implies the equivalence of marked
  triangles by the short-side square. Use the diagonal square to conclude
  invertibility on sections. The two horizontal equivalences are the
  original ones of [TransportHorn](../TransportHorn/).

This is the calculation along a single line for LICS Lemma 34. A proof
for all flat cubes or a fully faithful and essentially surjective
criterion is still needed for invertibility of the total map.

The pilot audit checked 6,488 reachable declarations and eleven proof
dependencies. In formalization/FlatParameters run

```sh
lake build FlatParameters.ShortFinish
lake env lean -j1 ../../experiments/ShortAction/Examples.lean
```
