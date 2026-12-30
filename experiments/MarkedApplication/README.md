# Marked gluing over an open base

## 1. Open line calculations

We introduced an interval type, an endpoint, a marking, test predicates
and a line rule as variables. Restricting the two families to the first
coordinate of a product line and testing the second coordinate at zero
gives exactly the data of the selected lift on that line. The proof
of preservation uses an additional comparison on the glued line.
Writing out the β steps for the projection avoided an expensive search
for conversion in the entire marked family.

## 2. Specialization and integration

The substitution uses the actual interval, the local-edge predicate
and the two tests for selection and comparison. Closed templates and
agreement of substitutions on the free variables give equalities for
open families. The projection is the literal first component of the
dependent pair. It is well-typed even before imposing any tests on the
input families. The comparison used by `preservesOpen` comes from the
Rezk and relative inner tests on the glued family.

All nine modules passed the pilot elaboration before transfer.
`lake build FlatParameters.MarkedApplication` then passed 1,329 jobs.
`throughGraph` uses the existing choice of lifts, relative gluing and
restriction from triangles to squares. Its inputs include unary locality
and the two separate line rules in `MarkedLines`.

## 3. Client and audit

`Examples.lean` first types the projection over an interval base. It
then obtains unary locality from detection and comparison tests, and
uses the construction to recover a witness of all four conditions, a
typed projection and preservation by the same term in an arbitrary
context. `Checks.lean` audited 10,752 declarations against the three
standard Lean axioms and checked four proof dependencies, including
the use of the comparison on glued lines and the original selection.
Run both files with `lake env lean -j1` from
`formalization/FlatParameters`.
