# RS §10 in the open language

The syntax pilots used Lean 4.36.0, the local Foundation build, and the
existing pure RezkComparison modules. The index type, argument,
diagram, and both Segal witnesses may all depend on the context.
All pilots were elaborated with one thread and Elab.async disabled
before promotion. Examples.lean tests the resulting interface.

## Review 1. Inverse data

In 10.3 it is important to retain the two inverse fields of the input
type. Conversion to common inverse data uses 10.1. Evaluation computes
on arrows and preserves both paths by RS 6.5. In the converse the
assembled inverse is the backward map of the judgmental comparison of
6.3. Its components compute by beta. Applying extensionality, then the
backward map, gives the two paths on transformations. The conditional
contractions from 10.2 give both inverse laws for the comparison itself.

## Review 2. Isomorphism extensionality and completeness

For 10.4 the forward map and inverse carry judgmental equations for
their underlying arrows. These equations survive substitution.
The section and retraction then use 10.2 on the dependent second
fields. For 10.9 the same maps retain a varying target. They exhibit
the based total as a homotopy retract of a product of contractible
based totals. This proves the completeness predicate for the actual
Segal witness supplied by RS 5.6. Applying 10.6 gives the path-induction
map for any pair of diagrams. This argument does not require computing
the factorization of that map in the paper's display.

## Review 3. Shape parameters and downstream use

Shape exponents use extension types along the empty inclusion. The
generic point lies over the shape, and equalities at that point include
the action of cube weakening. Relative extensionality is invoked only
with empty boundary. The shape proofs of 10.3 and 10.4 use ordinary
weak funext both in the ambient base and over the shape. The proof of
10.9 only needs the ambient instance, because a retract only uses the
round trip on the based total of transformations. No witness for
extensionality is built into the syntax.

All six independent examples passed. They contract fibers at arbitrary
families of inverse data and of isomorphisms, specifying the forward map
by its computational implementation in the latter case. They also check
the equivalence of the chosen idtoiso at ordinary and shape exponents.

## Review 4. Proof Transfer

The realizability proof uses local instances at exactly the families
needed by the preceding internal proof. In the reverse direction of
10.3 a local section gives paths of the two composites. Abstracting the
result over the inverse data and the generic edge supplies the inverse
needed for 10.4. Abstracting once more over the target gives the
retraction used by 10.9. The assembly code was checked in isolation
before importing the geometric dependencies. The ordinary and relative
extensionality sections, both products of Segal types, and the local
10.2 interpretation all receive the actual legal input. A global scheme
of object terms is unnecessary.

For 10.3 and 10.4 the external maps of total spaces are levelwise weak
equivalences. A single section and its pullbacks supply the commuting
squares. For 10.9 the horn and inverse tests concern interpreted
projections of actual families in the split model. The names and the
trivial fibration assertions are included in the result. These tests
are equivalent to the interpretation of the Rezk predicate in every
legal environment.

The last experiment starts from an arbitrary Reedy fibrant complete
Segal space. The free-type comparison supplies its Rezk witness.
TransferExamples.lean passed seven tests before promotion. Four check
that the selected evaluation terms are definitionally the maps from
the original internal proofs, and three iterate the ordinary and shape
closures, including line and triangle diagrams.
