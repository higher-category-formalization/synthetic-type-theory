# The cumulative meet retraction onto each descending simplex

This calculation uses the ordinary rules of
`FlatParameters.Judges` inside arbitrary annotated contexts.
The dimension is an external natural number. No vertex test
or reflection rule is required for the retraction itself.

## Experiment

The recursive type `sectionType n u` records n interval
coordinates in descending order below a variable bound u.
For a positive dimension its first field is x, its second
field is the tail below x, and its last field is evidence
for x ≤ u. The last step uses the type lo = lo. Reflexivity
and the interval set law give a center and contraction of
this type within the given calculus. This avoids needing
an extra elimination rule for the unit type.

`shape n` takes upper bound 1. The curried map `clip n`
reads each input x, prepends x ∧ u to the corrected tail and
passes x ∧ u as the new bound. Associativity of meet and
idempotence give its bound. The map and projections are
closed expressions. The proof of `atChain` propagates the
identification between the computed bound and the last
original coordinate using congruence and the order witness.

## Integration

The first five modules end with `FlatParameters.Clipped`.
They supply the curried map and its computation for every
coordinate of a descending list. `ClippedList` shows that
the actual projections form such a list.

The next four modules end with `ClippedIdentity`. To recover
the whole point one must compare tails at two different
bounds. `Clipped.move` transports a motive which recomputes
the entire tail and permits any evidence of the new bound.
Uniqueness of order proofs supplies the base case. The
induction uses congruence for the fixed-bound tail and
repackages both dependent sums. The result is an internal
path at each point. `Clipped.retraction` abstracts over the
point, giving an internal homotopy of the composite with
the identity. No equality reflection is used.

## Downstream checks

The client checks both an ordinary context and a flat lock,
including dimensions zero and three. The independent audit
covered 7,543 declarations and passed eight dependency checks.
The formal build passed 833 jobs. From
`formalization/FlatParameters` run

```sh
lake build FlatParameters.ClippedIdentity
lake env lean -j1 ../../experiments/ClippedSimplex/Examples.lean
lake env lean -j1 ../../experiments/ClippedSimplex/Checks.lean
```
