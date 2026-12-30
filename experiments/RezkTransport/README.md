# Transport and representable isomorphisms in RS §10

The pilots used Lean 4.36.0 and the existing Foundation and RezkComparison
objects. All files were elaborated with one thread and asynchronous
elaboration disabled, including the subsequent Reedy interpretation.
The proofs now live in [RezkComparison](../../formalization/RezkComparison/)
and [RezkGeometry](../../formalization/RezkGeometry/).

## Proof checks

1. In 10.7 the arrow is the projection from the actual path-induction map.
   At reflexivity this projection computes judgmentally. The comparison
   with covariant transport still uses the path from uniqueness of lifts.
2. In 10.8 the functor sends the common inverse to an inverse using its
   actions on both triangles. After path induction on the original
   equality the underlying arrows agree. For equality of the full pairs,
   transport the first inverse witness to the second arrow and use 10.2
   there. This last step accounts for the weak funext input.
3. In 10.11 write u for the image of the identity at a and choose v in
   the fiber over the identity at b. Yoneda gives v ∘ u = id. Apply the
   component at a to u ∘ v. Yoneda and associativity identify its image
   with u ∘ (v ∘ u), hence with u. Contractibility of the fiber over u
   gives u ∘ v = id. This avoids constructing an inverse transformation.
   The conclusion for a Rezk type uses the fiber of idtoiso over the
   resulting isomorphism.

## Reproduction

Run the commands from the indicated package after building it.

| Package | Command |
| --- | --- |
| RezkComparison | `lake env lean -j1 -DElab.async=false ../../experiments/RezkTransport/Examples.lean` |
| RezkGeometry | `lake env lean -j1 -DElab.async=false ../../experiments/RezkTransport/TransferExamples.lean` |

The six syntax examples exercise both transports, full isomorphism
comparison, the separate and packed equivalence inputs, and the Rezk
conclusion. The four semantic examples test a path after an arbitrary
change of parameter, the comparison without a syntax-level extensionality
input, inverse data at the §9 evaluation map, and the Rezk conclusion
with both hypotheses supplied by sections.
