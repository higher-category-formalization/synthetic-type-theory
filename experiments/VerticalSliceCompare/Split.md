# Split diagram codes and paths in the unrestricted core

This experiment continues [the geometric calculation](README.md) in
[CategoryUniverse](../../formalization/CategoryUniverse/). All statements
use the external category of small quasicategories as the category code.
The split diagram is an actual map of double presheaves from a vertically
discrete context. Its zeroth row is the ordinary functor category up to
the isomorphism `Diagrams.comparison`.

## Review 1. Changing the source

Postcomposition with the row comparison induces an isomorphism on the
cores of L-diagrams. Applying the mapping-path construction to the
corresponding arrow square and pulling back along any family z gives a
strict isomorphism `changeChoices`. It preserves the entire ambient
path and the parameter. Composing with the previous geometric
comparison gives `toLifts_weak`. The new initial isomorphism uses
the definition of the comparison. The subsequent weak equivalence
uses the external straightening theorem.

## Review 2. Computing the name

`readCode` first evaluates a split section on the product with the
lifted base and then transposes its category name. The calculation
`readCode_eq` uses the evaluation theorem. `code_iff` tests diagrams
in the ambient marked slice for representation by such a section.
Two representing sections have homotopic rows. Restricting either the
diagram parameter or the base acts on the section itself, by
substitution or by precomposition respectively. The second law uses
marked pullback on the preserving subcategory.

## Review 3. One section over all parameters

Given z from T into the unrestricted core of L-diagrams,
`familyCode_iff` compares the pointwise condition with a single split
section over L × T and one path of families. For existence, a section
of the trivial Kan fibration of choices yields the classifier and the
path simultaneously. Uncurrying its first component and lifting the
row yields the split section. The converse evaluates the path at an
arbitrary vertex of T and uses invariance of the arrow test along
that edge. Neither T nor L needs to be a Kan complex. All objects in
the unrestricted category already satisfy the vertical object test.

The proof of this result uses `Diagrams.transfer`, which is defined by
composing the row isomorphism with standard unstraightening. In
particular the experiment does not interpret the gluing construction
of LICS §6 or prove the synthetic classification.

The [full graph audit](../../formalization/CategoryUniverse/Independence.lean)
checks the distinction. Of the eight monitored declarations,
`readCode_eq` reaches just `catInfinity`. The path equation for
`changeChoices` also reaches `unstraightenFunctor`. The weak
equivalence and `familyCode_iff` additionally reach
`unstraighten_equivalence`. The ambient criterion `code_iff` also
uses `straightenFunctor`.

## What the synthetic comparison still requires

1. [The closed programs](../../formalization/TriangulatedSyntax/TriangulatedSyntax/Applications.lean)
   give the sum and projection. The original
   [gluing schema](../../formalization/TriangulatedSyntax/TriangulatedSyntax/Gluing.lean)
   binds X in the small universe, whereas C → Cat belongs to the next
   universe. Construct the small gluing family in that larger context.
   Its canonical edges must compute to the identity and the projection,
   and its terminal identification has to be the univalence path of
   the endpoint projection.
2. Show that the sum and constant families over C → Cat have the
   required structure and that the projection preserves lifts.
   Establish the directed gluing closure and transport obligations
   of LICS 27–30 and 36–38.
   [The four tests](../../formalization/FlatParameters/FlatParameters/FourConditions.lean)
   and [the decoder](../../formalization/FlatParameters/FlatParameters/DecodedCategory.lean)
   expose specific targets for this step. Construct a Cat-valued
   line and an identification of its terminal **code** with C.
   An identification of the underlying types alone leaves the
   structure part of that path open.
3. For Lemmas 49–50, compute the flat fibers of this particular
   slice term. Retain both comparison equivalences for an arrow,
   the square with transport and the path over C. Then prove the
   embedding using simpliciality and the cube tests, and obtain
   the lift in the stated slice of Corollary 52. The unrestricted
   presentation used here already requires the vertical object test.
   The larger ambient marked slice enters through strict presentation.
   No fibrant comparison of the entire slice Cat/C is inferred.
4. For proof transfer, identify the actual interpreted slice term
   with the comparison on all parameters. In the vertical presentation
   the target map is `toAll B`, followed by `fullInclusion B.op` when
   an ambient map is needed. The identification must also compare
   substitutions with precomposition and base change with marked
   pullback. [Computation](../../formalization/CategoryUniverse/CategoryUniverse/Computation.lean)
   treats fixed endpoints. [Transfer](../../formalization/CategoryUniverse/CategoryUniverse/Transfer.lean)
   compares a given total projection and the actual classified output.
   [ReedyTotal](../../formalization/CategoryUniverse/CategoryUniverse/ReedyTotal.lean)
   compares the whole decoded total to the coherent nerve over its base.
   These results provide targets for the computation on terms.
   They do not identify the gluing program with the external functor.

## Reproduction

From the root with the pinned toolchain, run

```sh
cd formalization/CategoryUniverse
lake build CategoryUniverse
lake env lean -j1 Checks.lean
lake env lean -j1 Independence.lean
lake env lean -j1 ../../experiments/VerticalSliceCompare/SplitExamples.lean
```
