# Discharging the constant-line hypotheses

[ConstantTransport](../ConstantTransport/) computes a chosen lift at
every interval parameter. We tested it at two different positions in
[CoherentPromotion](../CoherentPromotion/).

* On each diagonal vertex (j,j), use the terminal value to identify the
  transport on the constant line with its input.
* At (0,0), retain the full homotopy. This supplies the constant-line
  computation for the comparison with the selected bottom side.

Both tests pass with small Segal and Rezk fibers on the diagonal.
The bottom-side test also needs innerness on the indicated projection.
The calculations are propositional, including the conversions of the
horizontal and constant families and the evaluation maps.

## Generalization and review

[PromotionSquareTests](../../formalization/FlatParameters/FlatParameters/PromotionSquareTests.lean)
binds a base X at arbitrary level n, a small family A, the pointwise
Rezk test, innerness on every triangle, coherent local lifts on all
lines and a square Q. Pull back to D(i,j) = A(Q(i,j)). Each row
uses the original lift on its composite line. Obtain the Segal test
from a constant triangle and the projected inner test from the
triangle t ↦ Q(t.2.1,0).

The three results mark the starting point, recover the prescribed
boundary for the normalized side and prove locality of this same side.
The boundary proof includes the chosen path at the common vertex.
Full contraction for every local side still needs the recovery
of a triangle from its diagonal.

The audit initially reported a dependency in the gluing namespace.
Inspection located the type and proof of dependent function
extensionality (`fe`, `feTyped`). The test permits precisely those
two declarations in that namespace and continues through their proof
dependencies. It rejects the classifier codes and the external
classifiers. Check with
`lake env lean -j1 ../../experiments/PromotionUnit/Examples.lean`
from `formalization/FlatParameters`.
