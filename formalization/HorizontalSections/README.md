# From vertical sections to the actual identity evaluation

The comparison concerns simplicial sets of sections, before taking
connected components. In particular, `RSTT.HorizontalSections.join hp x`
gives a geometric weak equivalence for restriction along the identity
in a point undercategory, for any left fibration on a quasicategory.
`over` allows coefficients given by a map into another base.
`identity x y` uses HCFP's literal strict-slice evaluation for presheaves.

## Review of the pilot

A direct appeal to the external Yoneda evaluation would miss the
transfer claim. The vertical theorem used here is
`External.Native.yonedaWeak`, which already uses the internal proof.

1. Test the coherent nerve on a discrete horizontal object times a
   vertical simplex. This gives the horizontal object times the
   corresponding ordinal groupoid nerve. The comparison is natural
   in the ordinal, the horizontal object and the target.
2. Apply this comparison in the slice. Vertical sections with discrete
   horizontal source identify with the object space of the coherent
   nerve of ordinary sections. Restriction is preserved. Section spaces
   for left fibrations are Kan, so the two axes and diagonal reflect
   geometric weak equivalences here.
3. The row counit is not assumed to be a levelwise weak equivalence.
   Its product with a vertical parameter inclusion is tested column by
   column, via `DiagramTransport.counitBox`. This gives a trivial Kan
   fibration on vertical sections for the coefficients used here.
4. Use the transferred evaluation on the coherent nerve, descend
   through the counit, and compare the identity and projection under
   the canonical base isomorphism. Finally change coefficients by
   pullback and change the presentation of the strict slice.

The result is a weak equivalence. The proof does not assume a choice
of fillers natural for every family. The relative lifting theorem used
for the counit is separate from the conclusion for evaluation.

Run `lake build` and `lake env lean -j1 Checks.lean`. The dependency
audit follows private and opaque proofs in the two external libraries.
It requires the transferred §9 theorem and excludes the named external
Yoneda evaluation and full faithfulness results.
