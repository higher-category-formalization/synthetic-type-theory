# Locality of pointed dependent sections

From [FlatParameters](../../formalization/FlatParameters/) run
`lake env lean -j1 ../../experiments/PointedRezk/Examples.lean`.

For an inhabited type W call A local if the constant map A → (W → A)
is an equivalence. For a family P on D with local values we prove
locality of the homotopy fiber of evaluation of dependent sections
at any d in D. All types can be at any common universe level.

## Verification and revision

The first attempt at a direct proof of the identity-type step required
too much memory to check alongside a model build. The final proof first
derives elimination on a contractible type and along an equivalence.
These give two small checks in place of a large normalization.

1. Fix y in a local type A. Consider the contractible fiber of the
   constant map over the constant function at y. For (x,p) in this
   fiber the points of happly(p) are all equal. This holds at (y,refl)
   by computation and extends by contractibility. Use the equivalence
   for the particular happly map to cover every W → (x = y).
2. For any W-indexed diagram of dependent sections, choose the center
   of each component's constant-map fiber. Function extensionality in
   both arguments supplies a function path from the resulting constant
   diagram. No point of W was used in this or the preceding step.
3. In a dependent sum, transport the second component along the
   contraction of the first diagram. It now lives in a fixed fiber.
   Compare the two values there, and use Σ elimination to recover the
   original pairs. Apply this to the starting equality in a pointed
   section. At this step the conclusion says any two values agree.
4. Evaluation at a point of W gives a quasi-inverse to the constant
   map. Instantiate W with the actual three pushouts in `TT.walking`,
   using the final right injection for its point.

`Pointed.atStart` specializes the conclusion to the very same fiber
`LocalSelection.pointed` used in the uniqueness criterion.
`Pointed.diagrams` applies the result of [WalkingIso](../WalkingIso/)
to this fiber, including the equality at zero.

The first preprint's Lemma 3.10 uses an isomorphism between the targets
of two lifts. To finish published Lemma 31 one still needs the two
inverse diagrams and their compatibility at the starting point. The
construction in this experiment supplies the receiving Rezk type.
