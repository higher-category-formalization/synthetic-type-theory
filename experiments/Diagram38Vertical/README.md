# The data for the second comparison

## Experiment

The pilot recovered the four tests for a named family by pulling the
decoder tests along its name and transporting them along the decoding
path. This construction accepts open names without a flat lock.

## Integration

The two modules through `Diagram38Vertical` passed the formal build.
`Diagram38.vertical` uses both endpoint names of the input diagram.
The upper endpoint's tests supply the Segal and Rezk witnesses. Lemma
28 supplies coherent choices on the gluing and preservation by the
projection to the pulled-back target. The unary locality assumption is
explicit. These are inputs to the vertical comparison.

## Downstream use

`Examples.lean` feeds the four outputs into `VerticalTransport.assign`
and checks the resulting substitution. `Checks.lean` audited 16,492
declarations for nonstandard axioms and checked two dependency lists.
