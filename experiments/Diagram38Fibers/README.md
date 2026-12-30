# Fibers at fixed diagram endpoints

## Experiment

The ordinary comparison specializes the equivalence of fibers of a
homotopy-commuting square. The base equivalence is the identity, so its
action can be removed by conversion. The source, destination and base
universe levels are independent. A second specialization
(`Diagram38Post`) uses the identity on the total space to change base
along an equivalence. It retains an optional path to the new basepoint.

For the flat comparison, a path between the two composites in the locked
context yields a path between their introductions via the flat identity
rule. Dependent flat elimination gives the triangle on every flat input.
Comparing each boxed fiber with the fiber of its boxed map then transports
the ordinary result. Only the boxed map has to be invertible here.

## Integration

The two endpoint maps have common codomain
`(X → Cat) × (X → Cat)`. On a cylinder the map restricts to the axes. On
a diagram it projects the classifying maps in the two names. Each of
these names comes from restricting the original name, so the triangle
reduces by computation even before boxing. Both endpoint paths remain
part of the fibers.

The six modules passed their separate pilots and were moved into
`formalization/FlatParameters`. The targets `Diagram38Fibers` and
`Diagram38Post` passed 2,329 and 311 Lake jobs respectively.
`Checks.lean` audited 17,798 imported local declarations, allowing
only `propext`, `Classical.choice` and `Quot.sound`. Six dependency checks
cover the two square comparisons, the flat identity rule, flat fiber
comparison, endpoint computation and final restriction.

## Downstream use

`Examples.lean` restricts the gluing criterion at prescribed endpoints
and evaluates the resulting inverse at an arrow. It also substitutes
both fixed-endpoint types into another context and changes the base of
the line evaluation. The gluing criterion still takes the two round-trip
proofs as inputs here. Identifying these fibers with a particular hom
type and with the type of structure-preserving maps is a subsequent step.
