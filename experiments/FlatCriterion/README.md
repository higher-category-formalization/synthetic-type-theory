# A flat counit test

[Examples](Examples.lean) checks that the existential and universal
versions of the counit criterion pick out the same groupoidal complete
Segal spaces. The universal version is nonvacuous by existence of both
the replacement and the counit extension.

**Assessment.** For a Reedy fibrant X, it suffices to compare one
absolute replacement and one extension. The
[proof](../../formalization/FlatCriterion/FlatCriterion.lean) works for
any such choice. Its internal predicate is the ordinary interpretation
of RS discreteness at X. It does not assume that X is already Segal.
This gives a test for the absolute part of Axiom F. A relative rule
still has to account for the interpretation of a modal context and
its substitutions.

From [formalization/FlatCriterion](../../formalization/FlatCriterion/),
run `lake build`, then
`lake env lean -j1 ../../experiments/FlatCriterion/Examples.lean`.
