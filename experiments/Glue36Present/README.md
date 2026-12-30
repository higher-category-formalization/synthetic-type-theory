# Applying the comparison to open inputs

## Experiment

The pilot reindexed the statement over the telescope of the family,
Rezk proof, triangle proof and coherent lifts. The target and map
only use the base, family and lift variables after substitution.

## Integration

`Glue36Present` passed the formal build. The theorem takes the open
preservation proof as an explicit argument. The square argument provides
that input separately. It returns the four target tests and preservation
of the comparison from the original family.

## Downstream use

`Examples.lean` uses the original form of the telescope statement and
projects the resulting preservation judgment with the lifts supplied by
the four tests. `Checks.lean` audited 16,140 declarations for nonstandard
axioms and checked one dependency list.
