# Straightening and the category-valued Grothendieck construction

The original seven pilot modules now live in
[the Straightening package](../../formalization/Straightening/).
[Examples](Examples.lean) uses the public import to check a composite
round trip, evaluation of a parameterized derived map and simultaneous
restriction of the comparison and the mapping-space theorem.

Run from the repository root with the pinned dependencies of
[OppositeCode](../../formalization/OppositeCode/).

```bash
set -eu
export LEAN_NUM_THREADS=1
cd formalization/Straightening
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/Straightening/Examples.lean
```

## Stage 1. A comparison over the base

HCFP 43d9eb0e contains the corrected covariant classifier for every
cocartesian fibration between small simplicial sets. It uses the
objectwise opposite followed by a change of base variance. In this
presentation the classifier agrees by definition with
`Diagram.code` on a lifted base.

The experiment composes the small-base classifier comparison
with `Construction.classified_iff`. The map in the resulting marked
slice is an actual equivalence to the projection defined by our
Grothendieck construction. HTT 3.1.3.5 supplies an inverse and two
strong homotopies in that slice. This validates the chosen variance
for noninvertible fibers and makes the two maps available to the
mapping-space experiment.

The resulting assignment `straighten p hp` makes one choice.
Its comparison with other choices is a homotopy of diagrams.
The derivation does not give a contractible space of choices.

## Stage 2. Size, base change and transport

The large-base test uses HTT Remark 3.3.2.3 in the opposite
orientation and transports the essential-smallness test across
the actual fiber isomorphism. Essential smallness is required of the
fibers of the input map, even when the base is large. No local
smallness of the base is imposed.

For small projections we can test the chosen diagram directly.
A pullback square gives a homotopy of classifying diagrams and a
comparison at each point with the old fiber. Each edge of the new
diagram supplies one functor. Every transport on the original
projection witnessed by a cocartesian cylinder is equivalent to
that functor. The two equivalences in the square can depend on the
edge and the chosen cylinder functor. The theorem does not impose
the endpoint identifications obtained separately by evaluating the
classifier at vertices.

## Stage 3. Higher maps

The first comparison conjugates actual marked maps over the base
by the maps from stage 1. It uses simplicial mapping spaces and
computes on families over every test object. It does not replace
the maps of the fibers by their isomorphism classes.

In the first pilot, identifying enriched whiskering with the explicit
postcomposition map exhausted the kernel's available resources.
The enriched adjunction and the parameter adjunction have the same
left adjoint. Its preservation of cofibrations and trivial cofibrations
therefore supplies the Quillen property for the parameter adjunction.
Its right adjoint acts by the required postcomposition by definition.
For precomposition, tensor-Hom naturality gives the computation before
forgetting the slice structure.

For a second presentation we use HCFP's enriched marked
unstraightening on bifibrant diagrams. The identity-label case
of HTT 3.2.0.1 suffices over every simplicial set. The comparison
to the underlying right adjoint lets us apply HTT 3.2.4.1 and test
both the map of Hom objects and the map of coherent nerves.

We attach a specific diagram to F by taking the transpose of its
classifier and restricting the marked evaluation diagram. This
removes a potential ambiguity at the endpoints of the mapping
comparison. The pullback formula before cofibrant replacement gives
an isomorphism in the marked slice. After cofibrant replacement,
the lifting property gives a strict section of the map from the
unstraightening of the replacement. The section uses a choice of
lift for each F. One composite is strictly the identity. The same
section gives a strong homotopy from the reverse composite to the
identity, by cancellation against a strong inverse. This compares
the maps before localization.

For any simplicial parameter K, `Canonical.inputMapping_family` computes
the derived map in the original slice. First apply the comparison and
the chosen section at the source. Apply enriched unstraightening to
the family, then the projection and the inverse comparison at the
target. The proof uses the two tensor-Hom naturality equations and
associativity. The audit checks separately that this computation is
independent of the proof of weak equivalence and that the weak
equivalence uses the representative attached to F.

The enriched presentation is an intermediate step. An equivalence
with the ordinary functor quasicategory still has to identify its
action on morphisms and higher simplices with these derived mapping
spaces, including the change of universe.

## Higher Algebra

The [Higher Algebra library at addfa357](https://github.com/higher-category-formalization/higher-algebra/tree/addfa357887dd671a8d7971c021bef089d82b6fa/HigherAlgebra)
uses Lean 4.36.0 and a [later HTT pin](https://github.com/higher-category-formalization/higher-algebra/blob/addfa357887dd671a8d7971c021bef089d82b6fa/lakefile.toml).
This review compares the public sources. We did not add HA as a dependency.

- [ClassifierBaseChange](https://github.com/higher-category-formalization/higher-algebra/blob/addfa357887dd671a8d7971c021bef089d82b6fa/HigherAlgebra/Fibrations/ClassifierBaseChange.lean)
  accepts an arbitrary classifying diagram for the pulled-back fibration.
  The experiment specializes the same geometric comparison to the
  straightening chosen here.
- [CocartesianTransport](https://github.com/higher-category-formalization/higher-algebra/blob/addfa357887dd671a8d7971c021bef089d82b6fa/HigherAlgebra/Quasicategory/CocartesianTransport.lean)
  constructs an explicit cylinder given lifts over a single edge.
  This is useful for inert edges in an ∞-operad, where cocartesian
  lifts need not be available over active edges.
- [CocartesianFamilies](https://github.com/higher-category-formalization/higher-algebra/blob/addfa357887dd671a8d7971c021bef089d82b6fa/HigherAlgebra/Quasicategory/CocartesianFamilies.lean)
  studies mapping spaces over an edge of an ordinary nerve.
  Its comparison differs from our mapping spaces of marked maps
  between entire families.
- [Operads/CocartesianLifts](https://github.com/higher-category-formalization/higher-algebra/blob/addfa357887dd671a8d7971c021bef089d82b6fa/HigherAlgebra/Operads/CocartesianLifts.lean)
  compares cocartesian edges along composites. It is a candidate for
  a separate bridge after aligning the two HTT revisions.

## Remaining strictification comparison

For the comparison with functors into Cat∞, the useful template in
HCFP is Chapter 5, `PresheafStrictificationModel`. The
`opRealizationMap` and its Bergner equivalence handle the variance of
the index. The candidate for the absolute target is Chapter 4,
`CatInfinityMarkedSimplicialModel.exists_absoluteSimplicialModelNerveIso`.
The intended comparison uses the whole ambient model case
`projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient`
of the corrected HTT 4.2.4.4.

Several identifications remain. The ordinary equivalence
`MarkedSimplicialPresheafDiagram.enrichedFunctorEquivalence` has to
respect the specified projective model structures. Use the original
`diagramSharpMap` to check the enriched composition and identity
comparisons. The coherent nerve on lifted bifibrant objects and the
enriched nerve used by the restriction theorem then have to agree.
Over B in universe u+1, the enriched model sees diagrams with values
in categories of size u+1. The classifier in the size test takes
values in categories of size u. The interpretation of the comparison
must therefore include a change of size, even when each original
fiber was small.

## Further test 1. Moving a parameter through unstraightening

The previous computation stops at the enriched map on Hom objects.
To reach a specific vertex, we first separated the varying map from
the comparison of tensors. The latter is the adjoint of the composite
of the straightening tensor comparison and the tensored counit. The
resulting factorization is an equality over the base for arbitrary K.
It uses the computation of the enriched right adjoint in HCFP at the
pinned revision. Checked as a separate Lean module. The comparison
of tensors need not be inverted for this computation.

## Further test 2. The one component used at the vertex

The ordinary naturality of the marked unstraightening fiber isomorphism
applies to the transposed map of diagrams with source the tensor.
Its component is the sharp family evaluated at the chosen vertex,
with a braiding to account for the order of the two tensor factors.
After the tensor comparison this gives a strict equality of marked
maps for every parameter. Checked in Lean before specializing to the
chosen representatives. The right adjoint over a point remains in
the statement, as the fiber formula requires.

## Further test 3. Returning to the input projections

After composing with the two chosen comparisons, the resulting identity
uses only one component of the original family. This also proves
equality on the specified fiber for families which agree only at that
object. To check that the comparison into the value is itself uniform
in K, first prove naturality of the adjoint tensor comparison, then
apply the fiber isomorphism to the map of tensors. All parameter maps
are allowed. These proofs passed in the pilot before moving Strength,
Fiber and Evaluation to the library. The example tests agreement on
a single component after a further change of parameter.

## Quasicategory comparison, stage 1. The universe of the target

For S in universe u, the sharp model of marked simplicial sets has
objects in u+1 and mapping spaces in u. We applied the corrected,
whole-ambient version of HTT 4.2.4.4 along the isomorphism
C[Sᵒᵖ] ≅ C[S]ᵒᵖ. This avoids the arbitrary-chunk claim in the printed
proposition. The target is the internal hom out of the lifted Sᵒᵖ.
The first test passed after comparing the explicit sharp enrichment
to the transported enrichment field by field, then using HCFP's
nerve isomorphism for Cat∞. This identifies the entire target with
the usual functor quasicategory for u-small values.

## Quasicategory comparison, stage 2. The common source

The projective model in the previous test uses enriched functors.
The original marked adjunction uses marked presheaves. Their conversion
detects weak equivalences and fibrations componentwise. The lifting
characterization of cofibrations then detects cofibrancy. On objects
the conversion is bijective. On enriched homs it uses the identity of
the end and preserves both units and composition. Lean verified that
this gives an isomorphism on all coherent nerve simplices, including
the change of universe for the enrichment.

## Quasicategory comparison, stage 3. The two functors

Taking S = Bᵒᵖ gives the marked Cartesian presentation over the
opposite base. The classifier is precomposed with the canonical
B → Bᵒᵖᵒᵖ and postcomposed with the opposite equivalence of Cat∞ to
correct the fibers. Both ends of the comparison span are categorical
equivalences. We verified the quasicategory hypotheses and chose an
inverse on whole simplicial sets. Both composites are naturally
equivalent to the identities and both comparison triangles commute
up to natural equivalence. This test passed before integration of
Strictification, Projective and Equivalence. The previous smallness
criterion for a fixed classifier universe and a larger base remains
a distinct objectwise result.

## Geometry, stage 1. Comparison of the projections

Transporting only the object labels would miss the action of a family
of arrows. We placed the whole presheaf in the collage with one apex.
Representability of the resulting Hom presheaf gave a slice isomorphism
after lifting, even for presheaves with non-Kan values. We then checked
the full sharp action against the exponential comparison in the raised
universe. For a label realizing that action, restriction of the ambient
diagram yields the lifted presheaf up to isomorphism. The test in
`LiftedUniversal` produced an isomorphism over the base to the literal
pullback of the ambient projection.

## Geometry, stage 2. Identifying the label

Evaluating strictification at a bifibrant vertex computes a simplicial
map on the entire lifted opposite base. The identity transformation
at that vertex gives the original enriched action after precomposition
by coherent reversal. We tested the compatibility of path reversal
with universe change for every ordinal in `LiftedReversal`. In `Factor`
we factored the raised functor through the comparison of naturally
marked quasicategories with bifibrant objects. To control reduction
of the two sharp enrichments we generalized the source and target
of their change isomorphism before eliminating the equalities.
This gave the required object and action identities for the label.

## Geometry, stage 3. Variance and classification

The test in `Geometric` coupled the preceding calculations. The
simplicial opposite of the evaluated classifier gives the label for
the universal pullback, with the canonical double reversal of the
base. In the covariant comparison this reversal cancels. Taking
pointwise opposites twice is homotopic to the identity. Transporting
classification along that homotopy proves the classification claim
for the projection of the actual enriched right adjoint.

## Pullback, stage 1. Recognizing arbitrary inputs

An inverse of a simplicial equivalence gives a natural equivalence
on the marked nerve, hence isomorphisms of vertices in its homotopy
category. The test in `Reflect` maps each such isomorphism to the
category of components and lifts its two arrows to the model category.
After localization the arrows are inverse. This works with the actual
universe lift used by the enriched right adjoint. Applied to the
counit, it shows that `straightenFunctor` classifies every vertex,
including vertices outside the strict image of the right adjoint.

## Pullback, stage 2. Transport of precomposition

The `BaseChange` test transported ordinary precomposition across the
equivalence. It proved the two naturality squares, the identity law
and the composition law up to homotopy of simplicial maps on the full
nerves. For each vertex the result is classified by precomposition.
Given any pullback square we compared the resulting projections by a
Cartesian equivalence. Using the natural-marking pullback theorem also
gave a comparison to the actual marked object chosen by the slice
pullback functor.

## Pullback, stage 3. The enriched operation itself

The sharp family comparison into a literal pullback is forced by
its two projections. Testing the first projection on the product
of the two Hom objects proves preservation of composition. Testing
the identity family proves preservation of the unit. The unit and
composition functions are rewritten before specialization to keep
the kernel from reducing large marked Hom expressions. We verified
that the resulting enriched functor preserves bifibrancy, so it has
an actual nerve map `markedPullback`. The comparison with `reindex`
at every vertex has strong homotopy inverses in the marked slice.
This comparison by itself gives no natural transformation between
the two nerve maps.

## Naturality, stage 1. Simultaneous replacement

Restriction along a map of bases is enriched for the sharp Hom spaces.
It preserves projective fibrancy, since projective fibrations are
detected at each object. To replace restricted diagrams, we tested
HCFP's enriched projective factorization with the entire category
of bifibrant diagrams as index. The index has objects in universe
`u + 1` and Hom objects in `SSet.{u}`. We transported the resulting
family of trivial fibrations from the raw strict functor category
to marked presheaves and checked naturality before taking any
components. No preservation of projective cofibrancy is required.

## Naturality, stage 2. Equivalences of enriched families

For an arbitrary simplicial model category with the specified model
tensors, we tested the passage from an objectwise weak equivalence
between enriched functors to a homotopy on the coherent nerves. For
a component between bifibrant objects, a representative of its
localized inverse gives the two required edges in the Kan Hom spaces.
The proof checks compatibility with the lifted monoidal product before
applying the enriched collage cylinder theorem. It works for both
versions of the nerve used in the span.

## Naturality, stage 3. Comparing two evaluations

The right adjoint applied to the enriched replacement has a natural
weak equivalence to its value on the restricted diagram. We verified
this first for a general simplicial right Quillen functor with all
target objects cofibrant. The instance for the original marked
unstraightening uses only the existing slice and projective models.
The classifier test uncurried both composites and compared evaluations
on the product of the projective category and the new label category.
The enriched square checks compatibility with transformations of
diagrams and with simplices of the label Hom objects.

## Naturality, stage 4. Rectified covariant diagrams

The double-opposite correction commutes strictly with precomposition
by naturality of the double-opposite isomorphism. Pasting the classifier
square with the unit and counit of rectification gives a homotopy of
the two functors on the entire diagram quasicategory. Combining with
the right adjoint square compares unstraightening after restriction
with the direct unstraightening of each restricted strict diagram.
The remaining comparison is with pullback of marked objects.

## Naturality, stage 5. Variable bases and literal pullback

The action of the internal Hom of bases on the cocartesian categories
was tested as a map on a product. Associativity of internal composition
and the straightening unit give one homotopy on the entire triple
product for two varying maps and a varying family. We also checked
specialization at a fixed map and invariance under homotopies of maps
into a quasicategory. The proof uses left homotopy under currying to
allow an arbitrary simplicial parameter.

We tested the marked square separately with a natural isomorphism
before passing to the nerve. Both the projective restriction and
marked restriction now use the same lift of a functor on bifibrant
objects. The result combines with the comparison of rectified diagrams
from stage 4. This makes precise which step requires naturality of
the original pullback mate on the whole sharp Hom.

## Naturality, stage 6. The actual mate

The [diagram restriction review](DiagramPullback.md) records the
parameterized calculation for the projections. Applying it at the
identity of the mapping space supplies the enriched naturality square
in the inverse direction. Conjugating by the two isomorphism components
gives the forward direction. The tested theorem `marked_unstraighten`
uses this square and simultaneous projective replacement, with neither
as an input. The composition law for actual pullbacks follows by
comparison with the transported action. Exponentiating the resulting
square checks compatibility on K-shaped diagrams.
