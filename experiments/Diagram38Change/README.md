# Transport of a diagram with its record

## Experiment

Given paths `c = a` and `d = b` in `X → U₀` and a family map
`h : Map X a b`, transport the pair of a map and an equality of its
record with `R X a b h`. This keeps the record equality in the motive.
The initial pair is `(h, refl)`. The two inverse endpoint paths move
the first and then the second endpoint. Both transports and both path
reversals compute on reflexivity by the ordinary identity eliminator.

## Integration

All three pilot files passed before migration. The formal
`FlatParameters.Diagram38Change` target completed 2,083 jobs.
`Change.moveTyped` and `Change.recordPath` work in an arbitrary ordinary
context for `X : U₁`. The two projections commute with simultaneous
substitution. Substituting into the same eight-variable term proves
congruence for conversion in every argument. These are operations on the
family map and its record. Transport of the marking data is separate.

## Downstream use

The independent client applies the recorded path to gluing
reconstruction, obtaining equality of the two families on the cylinder.
It also checks the computation of this equality at reflexivity and the
map computation after substitution. The audit checked 16,342 local
declarations with only `propext`, `Classical.choice` and `Quot.sound`
allowed, plus six proof dependency tests.
