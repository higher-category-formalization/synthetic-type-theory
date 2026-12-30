# Dependent horns and the Grothendieck family

`import HornLifts` and open `RSTT.Grothendieck.HornLifts`.
The package compares a path-dependent horn formulation of local lifts
with the quasicategorical and complete Segal space presentations of a
family. [Examples](../../experiments/HornLifts/Examples.lean) use the
public interface. The [pilot record](../../experiments/HornLifts/README.md)
includes build and audit commands.

## The interval test

The [input](HornLifts/Transport.lean) is written in Cartesian orientation
over the interval. It consists of another arrow over the identity and
a path in the fiber at 1 from its target to the fixed target. A path is
represented by a map from the walking isomorphism. The forward leg
specifies one side of the transport triangle. The two triangles in
[`Input.pairs`](HornLifts/Pairs.lean) have a common long edge, and their
base triangles repeat 1 and 0 respectively.

* `Data.triangles` identifies vertices of each extension space. The
  spaces themselves use the simplicial join and full simplicial
  pullbacks, retaining higher choices.
* `Input.kan_fillers` and `Input.trivial_iff` use an inner fibration.
  Contractibility of the pair space detects the trivial Kan fibration
  over the space of transports. That base is already contractible.
* `pathTest_iff` detects Cartesian edges over the identity. Its reverse
  test recovers every strict boundary using a constant path and a
  degenerate transport. `local_iff` applies this to the pullback along
  the base edge. `LocalEdge` reverses orientation for the covariant
  statement.

## Sections and maps of families

[`Section`](HornLifts/Families.lean) carries a lift in context T and
the path test at each vertex. For an inner fibration, `families` and
`families_pre` compare all K-parameter sections with the simplicial
space of [local witnesses](../LocalLifts/README.md). A term of
`Coherent p` chooses a lift naturally for every context and request
in the opposite presentation. `coherent_iff` identifies existence with
cocartesian fibrations. `global` upgrades each local edge and `closed`
derives closure under composition. `choices_trivial` gives the
extension property along all monomorphisms once there is a choice.

[`Family B`](HornLifts/Grothendieck.lean) stores the underlying
projection, innerness and existence of the coherent choice. For any
simplicial base, `Family.represented` covers the vertices of the
bifibrant nerve up to strict isomorphism in the marked slice. `edges`
identifies all edges with prescribed natural endpoints with
`MapOver p q`, whose maps preserve cocartesian edges. `preserves_iff`
tests this by carrying dependent sections in all contexts.
`MapOver.action_eval` computes the induced action on arbitrary families
of local lifts. This action is a simplicial homotopy equivalence.
The `MapOver.restrict` laws include iterated pullback.

## The image on mapping spaces

[Higher](HornLifts/Higher.lean) keeps the full simplicial parameter.
For Cartesian fibrations p and q, `Higher.forget` takes the sharp
mapping space of naturally marked objects to the sharp mapping space
with only degenerate edges marked on the source. Both use the same
target. This map is a monomorphism and a Kan fibration. For every
simplicial set K, a K-family in the target lifts uniquely precisely
when each vertex preserves the path-dependent local horn condition
(`Higher.image_iff`). A triangle with a vertical last side supplies
the condition on edges where both the parameter and source move.
`Higher.restrict_iff` allows testing on an anodyne subobject of K.

On opposite bases, `Higher.sections_iff` formulates the same criterion
for the actual enriched Hom between `naturalObject`s by asking that each
vertex carry sections to sections in all contexts. See the
[path example](../../experiments/HornLifts/Higher.lean).
This is the mapping-space part of the image condition in LICS
Corollary 52 in the marked model. It does not identify all objects of
a syntactic slice category.

## Lifting coherent diagrams

[Diagrams](HornLifts/Diagrams.lean) uses the coherent nerve of the
entire marked slice in the next universe. At the vertices require a
Cartesian fibration with exactly its vertical Cartesian edges marked.
This choice admits every map over the base, by
`Diagrams.arbitrary`. In fact `Diagrams.compare_iso` identifies the
whole ambient mapping space between such presentations with
`Higher.All`. At an edge require that the underlying map carry local
horn witnesses. [Vertical](HornLifts/Vertical.lean) proves that the
naturally marked mapping space embeds with exactly this
vertex-spanned image (`Diagrams.map_range`).

For every simplicial set K in the larger universe, the diagram lifts
uniquely to the nerve of this enriched subcategory if and only if
the conditions hold on each vertex and each edge
(`Diagrams.diagram_iff`). This uses HTT's theorem on nerves of
simplicial subcategories.

## The non-full subcategory and ordinary straightening

Following LICS Remark 48, open `Diagrams` and fix a simplicial base B.
[Embedding](HornLifts/Preserving/Embedding.lean) and
[Unrestricted](HornLifts/Preserving/Unrestricted.lean) construct two
quasicategories of the very same vertically marked projections. The map

```
wide B : preserving B ⟶ unrestricted B
```

is a monomorphism and a bijection on vertices. A diagram in the second
quasicategory lifts uniquely precisely when every arrow carries local
horn witnesses (`wide_iff`). [Proper](HornLifts/Preserving/Proper.lean)
shows that the inclusion misses an actual edge over Δ[1]. The diagonal
section into the square fails the test on the generating edge.

[Composition](HornLifts/Preserving/Composition.lean) and
[VerticalIso](HornLifts/Preserving/VerticalIso.lean) compare enriched
composition and identify the selected category with projections and
their naturally marked maps. All of this uses the geometry of the
marked mapping spaces. [Comparison](HornLifts/Preserving/Comparison.lean)
then gives a strict isomorphism of simplicial sets

```
comparison B : Straightening.Cocart B ≅ preserving B.op
```

by identifying the projection presentation with the chosen bifibrant
presentation. The forgetful map `toSlice B` computes on the opposite
of the given projection (`on_vertex`). Only the chosen model structure
enters this identification. The ambient marked slice is used to state
the lifting test, with no claim that its whole nerve is a quasicategory.

[Equivalence](HornLifts/Preserving/Equivalence.lean) compares the two
directions of standard straightening with this isomorphism and the
nerve of marked pullback. The pullback comparisons include identities
and composites up to homotopy. For every simplicial parameter K in
the larger universe, [Images](HornLifts/Preserving/Images.lean) cuts
out a subcomplex of the ambient K-diagrams by testing vertices and edges
of the uncurried family. [Classification](HornLifts/Preserving/Classification.lean)
gives a categorical equivalence from the full functor category
of K-diagrams in `Straightening.FunCat B` to this subcomplex over Bᵒᵖ.
Its composite into the ambient diagram space agrees strictly with
postcomposition by the standard unstraightening followed by `toSlice B`.
Classifiers are unique up to homotopy and restrict in both variables.
The [review and examples](../../experiments/VerticalSliceCompare/README.md)
distinguish this external result from an internal classification proof.

[Independence](Independence.lean) traverses the full kernel dependency
graph for both sides. In particular the two quasicategory constructions,
the lifting criterion and non-fullness avoid the classifier existence
theorems, the chosen model structures and the standard equivalence.
The bifibrant comparison reaches the HTT identity-label theorem via the
chosen slice model. The final external equivalence uses the standard
unstraightening functor explicitly.

## Comparison paths and homotopy fibers

A strict monomorphism of simplicial sets alone would not settle the
fiber calculation in spaces. Here the actual comparison paths are
allowed to vary in the core of the unrestricted category. The object
type throughout this step already consists of Cartesian fibrations
in the vertical presentation. We do not take paths in the entire
marked slice or assume it presents a fibrant model of Cat∞/B.

* [Core](HornLifts/Preserving/Core.lean) proves that `wide B` induces
  an isomorphism of maximal subgroupoids. The two inverse triangles
  give paths in the sharp mapping spaces. [Cylinder](HornLifts/Preserving/Cylinder.lean)
  turns them into coherent cylinders over B. A map with such an inverse
  preserves Cartesian edges, hence carries the local horn witnesses.
* For any simplicial set L in universe u+1,
  [DiagramCore](HornLifts/Preserving/DiagramCore.lean) identifies the
  image of `coreInclusion B L` on L-diagrams. It is exactly the
  subcomplex spanned by diagrams passing the arrow test. Mixed arrows
  follow from the two coordinate tests via the triangle in a product.
  [Saturation](HornLifts/Preserving/Saturation.lean) uses a second
  triangle, involving the inverse of the comparison edge, to show that
  the test is constant on connected components. The inclusion of the
  resulting union of components is a Kan fibration. These arguments
  are independent of the straightening equivalence.
* [Fibers](HornLifts/Preserving/Fibers.lean) then applies the external
  equivalence. The map `coreToAll B L` acts by postcomposition with
  unstraightening and the inclusion. Its mapping-path target factors
  through the selected core by a trivial Kan fibration. For an arbitrary
  parameter T and map z into the unrestricted core of L-diagrams over
  Bᵒᵖ, the pullback of that target over z is a trivial Kan fibration
  exactly when every vertex of z passes the test (`choicesOver_iff`).
  In particular a point has either an empty fiber or a contractible Kan
  fiber. The comparison path is a simplex of the unrestricted core.
* [Point](HornLifts/Preserving/Point.lean) computes this criterion on
  actual diagrams. For a diagram in the ambient marked slice,
  `ambient_fiber` first asks for its unique strict presentation by
  vertically marked fibrations. The homotopy fiber over that presentation
  is inhabited and contractible precisely under the additional test on
  arrows. The two tests together correspond to the shape of LICS
  Corollary 52 in this model.

## Geometric lifts and the standard comparison

[Pullback](HornLifts/Preserving/Pullback.lean) starts with the
inclusion of the preserving diagrams. It computes the space of all
lifts with a comparison path in the unrestricted core, independently
of the standard classification. Its endpoint factors through the
selected diagram core by a trivial Kan fibration. Thus
`liftsOver_iff` treats arbitrary families, and `liftFiber_iff` and
`liftFiber_contractible` treat points.

[Restricted](HornLifts/Preserving/Restricted.lean) sends a functor
diagram to its ordinary unstraightening and keeps the entire comparison
path. Over any parameter map into the unrestricted diagram core, this
gives a geometric weak equivalence `compareFibers_weak` from classifier
choices to geometric lifts. The parameter may also include diagrams
that fail the test. Both spaces map by trivial Kan fibrations to the
same strict pullback of the selected core. Monicity and two-out-of-three
give the result. The source, path and parameter equations make the
comparison explicit.

## Comparing the constructions

* `familyOf F` uses the pullback of the HTT classifier after reversing
  both the base and the fibers. `universal_square F` realizes this same
  projection as a pullback of `universal` along F itself.
* `Presents p F` consists of a categorical equivalence on total spaces
  over the base carrying sections to sections. `Presents.realize`
  constructs a marked inverse and both strong homotopies, keeping the
  given forward map. `Presents.restrict_equivalence` works after every
  change of base.
* For a family of u-small simplicial sets, `classified` presents its
  universe lift. `unique` characterizes the classifiers up to homotopy.
  At the larger level, `large_iff` requires exactly essentially u-small
  vertex fibers. `recover_iff` compares two diagrams at that level.
* [Transport](HornLifts/Pushforward.lean) in the covariant universal
  family agrees with the universe lift of `catInfinity.edgeToFunctor`,
  up to equivalences of the endpoint categories and a homotopy of the
  resulting square. `universal_transport`, `family_transport` and
  `pullback_transport` apply to every associated left functor. The
  endpoint equivalences may depend on that functor.
* `category_family` takes a cocartesian fibration over a quasicategory
  to a Reedy fibration of complete Segal spaces. `Relative` records
  the relative Segal and completeness tests. `nerve_square` and
  `universal_relative` extend the relative tests for the classified
  family to arbitrary simplicial bases. `recover_choices` identifies
  actual coherent choices before and after taking row zero.
  `universal_row_local` detects local edges on the universal family.
  [`universal_recover`](HornLifts/Naturality.lean) shows that pulling
  back a chosen system of lifts and recovering it commute strictly.

## The output of the actual functor

[`output F`](HornLifts/Output.lean) reads the vertex produced by
`Straightening.unstraightenFunctor` and turns its marked opposite
projection back into a small covariant projection. `output_present`
gives a comparison with `familyOf F` after lifting universes.
`output_transport` identifies each transport of the small projection
with the corresponding small edge functor. `output_pullback` compares
the pullback of that projection with the output for the reindexed
diagram by a categorical equivalence preserving cocartesian edges,
in the original small universe. This is an existence statement over
each base map. It does not supply a simultaneous choice of natural
transformations over all base changes.

## Scope and editions

Compare §3.1 in arXiv v1 with §3.1 in the LICS paper.
The implementation follows the uniform choice in LICS Theorem 26 and
derives the composition condition assumed by the preprint. The
contractibility result for choices gives the geometric form of Lemma
31. The construction uses simplicial bases. The paper's classification
statement in Theorem 33 concerns flattened types over a flat simplicial
base. The calculations here concern the given geometric models. They
do not establish a syntactic interpretation of arbitrary path types
or a modal transposition principle. The comparison with transport
addresses the action on edges in Corollary 38. Simplicial reflection
in Corollary 46 is a separate issue. The preservation condition for
maps is retained throughout, as in Corollaries 51 and 52.

The package uses the same `.lake/groth` pins as
[Straightening](../Straightening/README.md). It builds the
`LocalLifts` sources with these pins in its own build directory.
