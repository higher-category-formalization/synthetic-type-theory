# A single test for LICS Lemma 32

Run `lake env lean -j1 ../../experiments/SubtypeTest/Examples.lean`
from [FlatParameters](../../formalization/FlatParameters/). All statements
below are derivability statements for the open ordinary and flat syntax.

Write D(A) for the four fields in `TT.cat`, with the projections held
fixed by `Categories.fieldConversion`. Let

* P = Σ(A : U₀). D(A) × D(A),
* p : P → U₀ be the first projection,
* L(p) = Π(u : I → P). hasCohLCCLifts(p ∘ u).

The new `SubtypeTest.criterionTyped` gives a closed term of

$$
  \flat(\prod_{A:U_0} \mathrm{isProp}(D(A))) \simeq
  \flat(\mathrm{isProp}(\flat L(p))).
$$

This is a reduction. It does not yet supply either endpoint.

## Experiments and review

1. `PointProperties` verifies proof irrelevance for the two actual
   point conditions. A generic proof about the constant map specializes
   to the walking isomorphism built with pushouts. For simpliciality,
   dependent products also range over the two interval coordinates.
   `StructuralProperties` proves uniqueness on all triangles by the
   restriction argument and mixed function extensionality.
2. The first field of the pair of labels gives a section. Transport
   this section by the four-condition comparison and the retraction of
   the triangle. The resulting `evidenceTyped` gives the hypotheses
   of Lemma 31 at p, together with an actual lift operation, without
   assuming Lemma 32.
3. The original attempt used uniqueness of ordinary lift choices. The
   second attempt only compares flat choices. Split flat binary products,
   combine the four uniqueness proofs, and pull back through the two
   comparisons. Evaluation of the resulting section path on (A,u,v)
   compares u with v. In fact the unboxed implication from
   isProp(♭L(p)) to the subtype property holds. It implies uniqueness
   of names over ordinary bases as well.
4. In reverse, a flat proof of the subtype property implies uniqueness
   of flat sections. Use the comparisons in the other direction.
   Projecting away each of the first three factors requires an element
   of that factor. Step 2 supplies all three. The consequent can be
   boxed under the flat binder. Finally contract paths at a chosen
   point and use function extensionality twice to get proof irrelevance
   of isProp itself. This upgrades the two maps to an equivalence.

Lemma 31 for all iso-inner families would suffice by step 2.
[Pointed comparisons](../LocalSelection/) for this particular family
also suffice. The proof never upgrades a pointwise existence statement
to a coherent choice. Neither the category property of the code nor
simpliciality of P is postulated.
