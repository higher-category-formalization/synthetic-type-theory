# One flat test for propositionality

The pilots for the [test space](../../formalization/FlatParameters/FlatParameters/TestSpace.lean)
and [interval specialization](../../formalization/FlatParameters/FlatParameters/TestPredicate.lean)
passed before integration. To check the open [examples](Examples.lean) with
Lean 4.36.0, run
`lake env lean -j1 -DElab.async=false ../../experiments/PropositionTest/Examples.lean`
in the built FlatParameters package.

## Review

For flat Y and P over Y take X = Σ y : Y, P(y) × P(y), with index map h
the first projection. This gives two flat sections of the family P ∘ h
over X. If ♭ of the section type is a proposition, the two boxed sections
are equal. The forward path map of Axiom 3 followed by extraction gives
a path of sections. Its evaluation at any triple (y, u, v) gives u = v.
The final three variables are ordinary. The proof uses neither the inverse
of the path map nor detection by cubes.

For the interval transpose, this test applies to the output family. Given
pointwise propositionality of the original family under a flat lock, its
product over the powered index is a proposition by function extensionality.
Two dependent flat eliminations and the inverse in Axiom 3 lift that result
to the modal product. The section equivalence then gives the required test.
Both universe cases are checked in the examples.

The later pilots generalized the product step to a local witness of
function extensionality. The [mixed version](../../formalization/FlatParameters/FlatParameters/TestMixed.lean)
uses a base in U(i+1) and values in U(i). For positive dimension
the first transpose gives values in U(i+1), so the remaining steps
use common-level extensionality. The [iteration](../../formalization/FlatParameters/FlatParameters/TestIteration.lean)
also checks the zero-dimensional common-level case. Both uniform proof
terms commute with substitution by construction.

## HProp and the comparison function

The final pilots implement the definition of HProp on LICS pp. 52:5–6.
A path choice c(x,y) determines a contraction by choosing the center
c(x,x)⁻¹ · c(x,y), which computes propositionally at reflexivity by
cancellation. The reverse implication takes the center. Both pass
through parameters and substitutions.

Section 2.1 also describes a product over a modal type followed by
elimination as an equivalent presentation of a modal product. The
[product pilot](../../formalization/FlatParameters/FlatParameters/FlatProduct.lean)
checks this presentation at ♭ and derives β. The [comparison](../../formalization/FlatParameters/FlatParameters/PropProduct.lean)
uses it to bind the flat name h. The last client checks the two endpoint
types after applying this function, together with the computation of
its value. See the [package notes](../../formalization/FlatParameters/README.md)
for both readings of the implicit universe levels and the remaining
resizing question.
