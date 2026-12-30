# Classifier dependency experiment

The previous test in CategoryUniverse followed names only in its own
library. We inspected the graph from the checked kernel environment
without a package filter. Each edge points to a constant used in a type
or a value, including a theorem proof or opaque body. Inductives also
point to their constructors. Each displayed path is a shortest path.
Reachability is conservative. It can include the statement alone.
An absent path excludes the specified declaration, not every possible
restatement of a mathematical principle.

## Review

The object over the point and its Rezk proof do not reach any of the
eight targets in the [integrated test](../../formalization/CategoryUniverse/Independence.lean).
Its label and family reach the functor for straightening over the
point. The sieve test is independent of those targets. Forming its
classifier reaches the HTT existence theorem via `HornLifts.large_iff`
and `Straightening.exists_comparison_iff`. Both recognition theorems
for arbitrary ordinary names reach this classifier. Only the intrinsic
recognition theorem also uses the straightening functor.
The raw typing proof reaches the signature with two extra premises.
The evaluation of its code depends on HTT Cat∞.

A second experiment added expected masks and a separate positive
control for the small classification theorem. All fifteen tests passed.
The test fails on a missing constant and on either direction of a
change to a mask. This complements the axiom audit. Run in
`formalization/CategoryUniverse` after building the library.

```sh
lake env lean -j1 Independence.lean
```
