# Transport on a square

## Experiment

For each point of the chosen bottom section take its chosen vertical
lift. The resulting grid has a bottom restriction identified with the
original section by the specified initial paths. Transporting locality
along this path allows composition in the lower triangle. The diagonal
of the grid now gives a local lift with the required source path,
obtained by concatenating the two starting paths. Compare it to the
chosen diagonal lift by uniqueness with source labels retained.
Evaluation at the terminal point gives the desired equality.

## Integration

The two face comparisons come from the internal composition and
cancellation theorem. The comparison of marked lifts comes from the
pointwise Rezk and relative inner tests. The proof uses the original
choices on all three sides. The final theorem permits an arbitrary
square in a base of level one. It compares the actual corner values.
Changing either endpoint by a path requires a further computation.

All eight modules passed separate pilots. The formal target completed
2,059 jobs. Six proof dependency checks include the composition theorem,
the comparison on all lines and the substitution into the arbitrary
open context. The 16,205 audited local declarations use only
`propext`, `Classical.choice` and `Quot.sound`.

## Downstream use

The independent client applies the square comparison to the universal
decoder at a given element of the initial corner. It also moves the
transport equation by an arbitrary substitution using the four tests
on the original family.
