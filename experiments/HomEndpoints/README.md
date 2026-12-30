# Hom with independent endpoint paths

## Review 1. The two path spaces

A path of pairs from (a, b) to (c, d) is identified with a pair of
paths a = c and b = d. The code family has contractible total space by
two applications of identity induction and two independent pair
eliminations. The center is (a, b) with two reflexive paths. Applying
identity recognition retains higher paths of the endpoint witnesses.
The motive of the second pair elimination benefits from a separate
explicit beta conversion in the type checker.

## Review 2. Open terms in all universes

Apply the pointwise equivalence to the total space over an arbitrary
domain with two maps. The entire proof shifts uniformly before applying
it to the interval evaluation functions. The domain I → X and X then lie
in the same universe even though I remains small. Both hom presentations
are stable under substitution. No order or Segal assumption is used.

## Review 3. Cat and fixed endpoints

For Cat the joint evaluation is the previously specified evaluation by
equality of syntax. Inverting the internal comparison, applying the flat
modality, and composing with the classification of the joint fiber gives
the corresponding endpoint theorem for two independent identity paths.
This final step retains the hypothesis on the flat diagram classifier.

All modules passed the pilot before promotion. Build
`FlatParameters.Diagram38Separate` then run
`lake env lean -j1 ../../experiments/HomEndpoints/Examples.lean`
from the FlatParameters package.
