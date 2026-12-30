# Dependent elimination and the flat fiber

The pilot used Lean 4.36.0 with one thread and eager elaboration.
The reviewed modules are in [FlatParameters](../../formalization/FlatParameters/).
Run `lake env lean -j1 -DElab.async=false ../../experiments/FlatElimination/Examples.lean`
from that built package to check [the client](Examples.lean).

## Review

The motive of elimination is checked at a fresh modal variable.
The branch substitutes its introduction at index zero, leaving all
older variables in place. The branch is stable under lifted simultaneous
substitution. Both ordinary and flat annotations occur in the derivations.

The map in Axiom 3 is J with the code family given by flat elimination.
Its value at reflexivity computes by J. The proof of equivalence is a
separate object rule. Using its inverse before eliminating a flat point
would incorrectly require accessibility of an arbitrary ordinary
argument. In the naturality square and the fiber map we eliminate that
argument first and apply the inverse in the branch.

The ordinary counit equation uses a path from reintroduction of the
unboxed inverse to the original inverse. Its proof requires elimination
with the scrutinee under flat. Naturality in the source reduces by
computation under lambdas. The codomain comparison uses the ordinary
counit equation precomposed with the power map. The lifted comparison
and the branch of the dependent fiber map have been tested with a
genuinely ordinary input.
