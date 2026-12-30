# Testing a full embedding on flat cubes

The pilots in Lean 4.36.0 passed before promotion to
[FlatParameters](../../formalization/FlatParameters/FlatParameters/CubeTests.lean).
To check the [clients](Examples.lean), run
`lake env lean -j1 -DElab.async=false ../../experiments/CubeDetection/Examples.lean`
in the built FlatParameters package.

## Reduction

Let f : A → B have propositional fibers and a lift of every flat point
of B. Assume also that a line in B lifts whenever both endpoints lift.
For a square whose opposite edges lift, slicing gives lifts of both
endpoints of each transverse line. Extend, then reassemble the slices
in the other direction. Thus fᴵ has the same line extension property.
The comparison between lifts of a line and pointwise lifts proves
that fᴵ has propositional fibers. A flat line has flat endpoints and
therefore lifts. Iteration supplies the three properties in all
dimensions. The base test uses flat elimination and the comparison
between the flat fiber and the fiber of the flat map.

## Limits

All three witnesses are required under a flat lock. Endpoint
extension concerns ordinary lines. The interval, A and B are in U₀.
The resulting terms supply the individual tests for Axiom 6. The
interface `Detection.Separates` is an explicit assumption on the
receiving theory. The current syntax has no internal natural-number
type or primitive Axiom 6. The test family is indexed externally.

The LICS footnote on Lemmas 12 and 14 proposes an Axiom 6 argument.
For Lemma 12 one still needs the endpoint-extension theorem for
invertibility of a natural transformation in a category. For Lemma
14 one needs to exhibit the analogous property for universal arrows
and reconstruct an adjunction. This experiment alone proves neither
categorical assertion.

## Walking extension pilot

For the common edge r of the walking isomorphism E, let f be restriction
from E → D to I → D. A transformation α : I → (C → D) supplies
q(c) = λ i, α(i)(c). Applying the criterion to the family of fibers
of f at q(c) makes the two geometric inputs explicit. One needs
propositional fibers of f and line extension for f. Extension along
ordinary lines uses these hypotheses on f alone. The principle that
the component family has a global section is the conclusion after
applying the separate Axiom 6 rule to the supplied tests.

A section assembles into E → (C → D) by transposing the first components.
Apply each comparison path at i and use function extensionality over C
and I to compare its restriction with α. In the other direction
evaluation at a flat point yields the required component extension.
The [reduction](../../formalization/FlatParameters/FlatParameters/WalkingReduction.lean)
uses the concrete edge of E. It leaves the two geometric inputs and
the equivalence with explicit inverse triangles as open obligations.
