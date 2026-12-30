# Checking the classifier of spaces

The pilots now live in [FlatParameters](../../formalization/FlatParameters/FlatParameters/).
Run `lake env lean ../../experiments/SpaceCodes/Examples.lean` in
`formalization/FlatParameters` after `lake build`.

1. Check propositionality of contraction, then of the actual lift test
   for the initial vertex. Transfer it across the mixed-level
   transposition. Check conversion against the existing closed syntax
   `TT.spaces 0`. The predicate takes values one level up.
2. Keep the path in the fiber of postcomposition by `TT.points 0`.
   Compare this type with the type of sections by the display
   comparison. This proves uniqueness of a name for an ordinary
   family and the equivalence with covariance under the flat lock.
   The identity name proves covariance of the decoder. Pullback
   needs no flatness of the map.
3. Compare the two spaces of flat names and flat families by summing
   the equivalence on fibers. As a review, this argument gives an
   equivalence with no specified computation for its forward map.
   Strengthen the result using embeddings over the same base. The
   displayed map is now literally the flat action on pullback of the
   decoder. Its projection computes to postcomposition, and the map
   is stable under substitution, including the chosen witness.
4. Abstract the base using the modal product presentation. The ten
   examples exercise the integrated terms, including the closed proof.
   The dependency tests in `Checks.lean` trace the proof back to the
   interval transpose and the dependent flat eliminator.

The base has type U₁ and the family takes values in U₀. This tests the
classification and covariance clauses of LICS Definition 16. The
uniqueness comparison with any competing subtype, higher universe
instances, directed univalence and the realization in the cubical
model are separate questions. The proof uses the open object calculus
and no external existence or straightening theorem.
