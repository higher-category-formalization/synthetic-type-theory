# Preservation on product lines

## Experiment

A line into a product determines two projected lines. Recombining them
gives a path back to the original line by pair elimination and function
extensionality. The latter uses the small-domain, large-codomain rule
when the base lives in the larger universe. The pilot transported an
arbitrary small family on lines along this path, then instantiated that
family with preservation of the marked sections.

## Integration

The five `Glue36Pairwise*` modules in FlatParameters passed the formal
build. `Open.onPair` computes the actual split on a pair and exposes
the branch of the gluing map. `Open.pairwiseTyped` combines this
calculation with the transport. Its input is still a proof of preservation
for each pair of coordinate lines. This step supplies the passage to all
lines and leaves the geometric proof on each pair to the square argument.

## Downstream use

`Examples.lean` applies the rule to an arbitrary proof of preservation
on pairs in either universe. `Checks.lean` examined 12,737 declarations
in the imported modules for nonstandard axioms and checked two proof
dependency lists, including the use of the split computation and both
extensionality arguments.
