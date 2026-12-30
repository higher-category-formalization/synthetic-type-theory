# Closed classifier syntax pilots

The reviewed modules moved to
[TriangulatedSyntax](../../formalization/TriangulatedSyntax/).
[Examples](Examples.lean) is an independent import test.

1. The first pilot let the checking function reconstruct derivations
   from the raw tree. Closedness for the three A8 rules was checked
   independently. The scope induction rules out even an alternative
   derivation for the right adjoint at a plain variable.
2. A test for local lifts with three independent faces would lose the
   equality at the common vertex. We changed the boundary to a dependent
   pair of sections with a path and constructed that path by applying
   the triangle to uniqueness of order proofs. In the inner test both
   coordinates of the square are retained before restriction.
3. Entire-tree reconstruction accepted the two nested transpositions
   and the final Σ. The initial classifier file took 332 seconds.
   Its replacement uses a generic derivation for an arbitrary family
   in context Xᴵ. In the integrated form the same four fields use
   explicit de Bruijn indices and the classifier file took 21 seconds
   in the pilot. We tested the projection and total space over an
   ordinary bound variable as downstream clients.
4. The first inverse calculation boxed a closed map. We then derived
   paths in the full modal mapping types. The left path uses the
   contraction in the fiber over the image of the input. The two
   endpoint reductions were checked separately. These laws still
   require closed type parameters. LICS Lemma 10 also needs a
   dependent comparison on flat sections and a proof of propositionality.
5. For directed gluing, we checked the two endpoint composites
   of the proposed transport edge for an arbitrary dependent function.
   These computations make no use of a cocartesian assumption. They
   cannot establish LICS 27–30 without additional arguments.

All five pilots passed Lean 4.36.0 before promotion. The audit covered
787 declarations and three constructor lists. Closedness and the
positive and negative examples are included in the regression checks.
