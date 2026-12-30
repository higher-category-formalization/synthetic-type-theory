# Classification of the gluing target

## Experiment

The pilot substituted an arbitrary family over a cylinder and coherent
choices into the open proof of Lemma 35. The substitution drops two proof
variables when reading the transport itself, so the transport expression
is exactly the one in the chosen gluing. Both endpoint restrictions inherit
the four tests by reindexing.

## Integration

The four `Glue36Classified*` modules passed the formal build.
`Applied.classifiedWithProjection` feeds the two endpoint families and
the edge-preserving transport into Lemma 28. It concludes all four tests
for `Applied.B` and preservation by the projection to the pulled-back
upper endpoint family. The unary locality hypothesis remains explicit.
This projection differs from the comparison into the gluing, whose
preservation uses the square argument of Lemma 36.

## Downstream use

`Examples.lean` constructs the target over the cylinder on the actual
decoder. A second check derives both the four tests and the A4 pointwise
conclusion using the same choices from flat input data. `Checks.lean`
audited 16,136 imported declarations for nonstandard axioms and checked
three dependency lists, including reindexing, Lemma 35 and Lemma 28.
