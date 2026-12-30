# Normalization at both ends

## Experiment

The pilot compared the meet line at zero and the join line at one with
the corresponding constant lines, retaining all endpoint corrections.
The ambient triangular inner test implies the Segal property in each
fiber. Together with pointwise Rezk this supplies stationarity for the
chosen lift over either constant line.

## Integration

Nine `Glue36Base*` modules passed the formal build. `Open.baseTyped`
specializes the comparison to the climb from zero to zero.
`Open.alongOneTyped` uses the upper comparison in the actual split map.
`Applied.forGlue` substitutes the same family and choice into both axis
proofs and applies A4 in either of the first two base universes. Only
the family, base and coherent choice must be available under the flat
lock. The Rezk and triangle hypotheses stay in the ordinary context.
The result is pointwise over flat points. Concluding an equivalence on
totals additionally requires the family and preservation tests of
Lemma 34.

## Downstream use

`Examples.lean` checks the lower law at a small base and the actual
map together with its pointwise property at a large base.
`Checks.lean` audited 12,994 imported declarations for nonstandard
axioms and checked three dependency lists, including both endpoint
calculations and the flat case analysis.
