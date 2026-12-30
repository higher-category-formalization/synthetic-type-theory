# Checking four conditions on category codes

Run `lake env lean ../../experiments/CatCodes/Examples.lean` from
`formalization/FlatParameters` after `lake build`. The checked pilots
are now [integrated](../../formalization/FlatParameters/FlatParameters/FlatCategories.lean).

1. The first two fields are small, the last two live one level up.
   Split sections of binary products at both universe combinations
   using pointwise pair induction and typed Πη. Derive preservation
   of binary products under ♭ by comparing fibers of the projections.
   No form of propositional resizing is used.
2. Use the literal expression `TT.cat` and its projection `TT.objects`.
   The inner test is transposed twice. The local test retains its
   starting path, two sections, their boundary path, and the
   contraction of a homotopy fiber for each such boundary. It is
   transposed as a type, with no propositionality hypothesis.
3. For flat X in U₁ and a flat family h with values in U₀, compare the
   flat homotopy fiber of postcomposition by the decoder at h with the
   flat product of the four actual tests. Apply this to the identity
   name to get all four conditions for the universal family itself,
   before any proof that the base is simplicial.
4. Sum the comparison on fibers. `Categories.universalTyped` is closed
   under the flat binder for X. Its result is an equivalence of types
   with the full witnesses. The test in the client states all four
   fields without the record abbreviation.

This proves the four-condition classification used in the proof of
LICS Theorem 33. It does not show that the comparison after summing
computes to a particular map. The inner test runs over squares
restricted to triangles. Comparing it with every triangle requires
the sorting retraction. Promoting coherent local lifts to cocartesian
lifts needs Theorem 26. Propositionality still needs the iso-inner
hypothesis of Lemma 31 and the application to Lemma 32. Theorem 33
and the later category laws remain open.
