# Straightening cocartesian fibrations

For every simplicial set B in universe u this package constructs an
equivalence of quasicategories between `FunCat B` and `Cocart B`.
The base can be empty or fail to be a quasicategory.

* `FunCat B` is the internal hom from the universe lift of B to the
  ordinary Cat∞ of u-small quasicategories.
* `Cocart B` is the coherent nerve of the bifibrant objects in the
  Cartesian marked slice over Bᵒᵖ with its sharp enrichment. The totals
  and fibers are u-small. Both nerves are in universe u+1.
  In particular, morphisms preserve the marked edges.

`unstraightenFunctor B` and `straightenFunctor B` are simplicial maps.
`straightening_equivalence B` gives natural equivalences on both composites,
so whiskering works for diagrams with any simplicial parameter. The
construction and its two comparison triangles are in
[Equivalence.lean](Straightening/Equivalence.lean).

```lean
import Straightening

open CategoryTheory SSet HigherToposTheory RSTT.Grothendieck

universe u

example (B : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (Straightening.unstraightenFunctor B) :=
  Straightening.unstraighten_equivalence B

example {E S : SSet.{u}} (p : E ⟶ S) (hp : IsCocartesianFibration p) :
    Nonempty (Straightening.Comparison (Straightening.lift.map p)
      (Straightening.straighten p hp)) :=
  ⟨Straightening.compare p hp⟩
```

## The comparison span

The common source `Strictification.Presentation B.op` is the coherent
nerve of projectively bifibrant marked presheaves on the coherent
realization of Bᵒᵖ.

1. `realize B` uses the enriched marked unstraightening functor.
   `Enriched.models_exist` obtains the projective and Cartesian slice
   structures together from the identity-label Quillen equivalence of
   HTT 3.2.0.1. The enriched nerve comparison uses HTT 3.2.4.1.
2. `covariant B` uses the [projective comparison](Straightening/Projective.lean)
   to identify marked presheaves with strict enriched functors, including
   their enriched Hom objects. [Strictification](Straightening/Strictification.lean)
   applies the whole-ambient version of HTT 4.2.4.4 to the opposite of
   the coherent realization. The absolute marked model, its generators,
   the sharp projective model, and the Bergner structure all come from
   HCFP existence or construction theorems. The nerve isomorphism for
   the absolute model uses naturally marked quasicategories. Lifting
   the mapping spaces leaves the fiber size unchanged. A double opposite
   corrects the base and the opposite involution of Cat∞ corrects the
   variance in the fibers.

Neither leg requires a model structure or a choice of presentations
as input. `rectify B` chooses an inverse of the entire second leg and
`unstraightenFunctor B` then applies the first leg. This use of choice
is separate from choosing a classifier for each projection below.

## Recovering the prescribed diagram

For `F : lift.obj B ⟶ catInfinity.{u}`, `result B F` is the value of
`unstraightenFunctor B` at F. Its structure map over Bᵒᵖ is
`projection B (result B F)`. The [classification theorem](Straightening/Result.lean)
`result_classifies B F` proves that this map is Cartesian and its lift
is equivalent over the lifted base to the literal pullback of the
ambient universal projection along `Diagram.code F`.

The calculation on projective diagrams is particularly explicit.
[Vertex](Straightening/Vertex.lean) computes the classifier on every
simplex of the base. [Factor](Straightening/Factor.lean) identifies its
lifted action with the restriction of ambient evaluation, using the
opposite and universe comparisons. The resulting [slice isomorphism](Straightening/LiftedUniversal.lean)
uses the collage with a single apex. [Geometric](Straightening/Geometric.lean)
applies it to the right adjoint and corrects the fiber variance up to
homotopy. Finally the counit of the chosen inverse identifies the
computed classifier with F up to natural equivalence.

## Change of base

For `t : T ⟶ S`, [BaseChange](Straightening/BaseChange.lean) transports
ordinary precomposition along the equivalence to obtain
`reindex t : Cocart S ⟶ Cocart T`. Both comparison squares commute up to
natural equivalence. `reindex_id` and `reindex_comp` give the identity
and composition laws up to natural equivalence. All these statements
are on the whole nerves. `straightened_classifies` recovers the geometric
classifier of every input vertex. The argument uses the comparison
between the homotopy category of a nerve and the category of components
to turn a vertex isomorphism into a weak equivalence of marked objects.
For any chosen pullback square, `reindex_pullback` compares the new
projection with the prescribed base change. `reindex_marked` compares
the marked objects themselves.

On the projective presentation, [restriction](Straightening/DiagramPullback.lean)
preserves fibrancy. To compare the full nerves, [replacement](Straightening/ProjectiveReplacement.lean)
produces a single enriched functor Q equipped with a natural objectwise
trivial fibration to restriction. Its source indexes **all** projectively
bifibrant diagrams. The construction uses the generators of the sharp
projective model. The [enriched homotopy theorem](Straightening/EnrichedHomotopy.lean)
turns an enriched transformation by weak equivalences between bifibrant
objects into a natural equivalence on coherent nerves, taking the size
of the Hom objects into account.

* [Classifier naturality](Straightening/ClassifierNaturality.lean) compares
  the two uncurried evaluations on both diagrams and labels. The double
  opposite correction then gives `rectify_naturality` for any such Q.
* [Right adjoint naturality](Straightening/RealizeRestriction.lean) compares
  the image of Q with direct unstraightening of restriction.
  [The combined comparison](Straightening/CovariantNaturality.lean)
  `realize_restriction` uses the same Q on both sides and requires no
  choice of replacement as input.

The [literal marked pullback](Straightening/MarkedPullback.lean) also
defines a simplicial map `markedPullback t`. It is the coherent nerve
of an enriched functor. `SharpPullback.family` describes its action on
sharp maps with any simplicial parameter and `SharpPullback.comp_families`
computes composition with a common parameter. `pullback_comparison`
compares the two constructions at every vertex by strong homotopy
inverses in the marked slice.

The [pullback isomorphism](Straightening/EnrichedPullbackIso.lean)
compares marked unstraightening after diagram restriction with literal
marked pullback after unstraightening. Its components are the original
right-adjoint mates. The proof of `pullbackIso_inv_family` transposes
the action on an arbitrary sharp family and checks both projections
of the pullback. Thus `enrichedPullbackIso` is an isomorphism of
enriched functors, even before restricting to bifibrant inputs.

The [naturality theorem](Straightening/Naturality.lean) `marked_reindex`
gives a natural equivalence between `markedPullback t` and `reindex t`
on the **whole nerve**. The two comparison squares are
`marked_unstraighten` and `marked_straighten`. The same file proves
identity and composition laws up to natural equivalence, preservation
of categorical equivalences of bases and invariance under homotopies of
maps into a quasicategory. For every K in universe u+1, the equivalence
and naturality square on K-shaped diagrams are `parameter_equivalence`
and `parameter_naturality`.

## Varying the map of bases

The [internal action](Straightening/BaseAction.lean) `baseAction S T`
accepts a simplex of `Fun(lift T, lift S)` together with a simplex of
`Cocart S` of the same dimension. It uses internal composition of
diagrams transported across straightening. At a fixed map t its value
is exactly `reindex t` and is naturally equivalent to `markedPullback t`
by `baseAction_marked`. The homotopy `baseAction_comp` lives on the
full product of the two internal Hom objects with `Cocart S`. This
proves the binary composition law with varying parameters. We do not
package the homotopies into a separate construction of a functor on
a category of all bases.

## Comparing projections

In `RSTT.Grothendieck.Straightening`, `straighten p hp` has type
`lift.obj S ⟶ catInfinity.{u}`. The [variance conversion](../OppositeCode/README.md)
takes pointwise opposites and reverses the base. For `c : Comparison p F`,
`c.toDiagram` and `c.fromDiagram` compare the naturally marked opposites of
p and `Diagram.grothendieck F` over `B.op`. The markings record the original
cocartesian edges. Both composites are strongly homotopic to the identity
in that marked slice.

* `roundTrip F` supplies a comparison for the construction of F itself.
  `Comparison.unique` identifies classifiers up to homotopy.
* `baseChangeFiber` compares a value after reindexing with the original
  fiber. `action` compares the functor on an edge with every transport
  witnessed by a cocartesian cylinder. The endpoint equivalences may
  depend on that transport.
* For `p : X ⟶ B` with X and B in `SSet.{u+1}`, `exists_comparison_iff hp`
  requires precisely that each vertex fiber be essentially u-small.
  `c.restrict_categorical t` restricts the same total-space equivalence
  along any map t into B.

## Mapping spaces

`Comparison.mapping_family` computes conjugation on arbitrary simplicial
families of marked maps. `Comparison.mapping_weak` proves that this map
of sharp mapping spaces is a geometric weak equivalence.

`Canonical.representative F` uses the classifier of F to construct a
projectively bifibrant enriched diagram. For `r := Canonical.resolution F`,
`r.fromSlice ≫ r.toSlice` is the identity by `Canonical.resolution_section`.
The reverse composite is strongly homotopic to the identity by
`Canonical.resolution_retraction`. Given two comparisons c and d,
`Canonical.inputMapping_weak c d` compares the derived Hom of these
representatives with the sharp mapping space between the input projections.
`Canonical.inputMapping_family c d a` computes the result on a family
a over any simplicial set K. Its conclusion is an equality of marked
maps out of the sharp tensor with K, over the opposite base.

## Evaluating at a vertex

For any vertex s of the opposite base, `Canonical.inputMapping_fiber`
computes the strict marked fiber of that same map from the sharp tensor.
It factors through the actual s-component of the given family of maps
between the chosen projectively bifibrant representatives.

1. `intoValue c s K` takes the fiber of the sharp tensor to the
   unstraightening over a point of the source value tensored with K♯.
   It uses the chosen section and the [tensor comparison](Straightening/Strength.lean).
   `intoValue_natural` proves compatibility with every change of K.
2. Apply the right adjoint over a point to the transposed s-component.
3. `fromValue d s` returns to the strict marked fiber of the target
   input projection using the projection from its representative.

The first and last maps are independent of the family. Thus agreement
of just one component gives equality on that marked fiber, even for
a parameterized family (`inputMapping_fiber_ext`). The
[fiber computation](Straightening/Fiber.lean) uses the natural
isomorphism in HTT Lemma 3.2.3.2. It does not identify point
unstraightening with the identity or assume the tensor comparison
invertible. The public [evaluation formula](Straightening/Evaluation.lean)
uses the replacement of the diagram attached to F. It does not identify
this value with the raw value of F by a strict equality.

The choices of classifiers and sections used in `Canonical` carry no
claim of functoriality. The equivalence of quasicategories above uses
a single inverse on the full nerve.

## Build and check

This package inherits the HCFP revision of [OppositeCode](../OppositeCode/).
See the [reviews](../../experiments/Straightening/README.md) for
the size and strictification questions.

Run these commands here to build the library, audit axioms and proof
dependencies, and check the [examples](../../experiments/Straightening/Examples.lean).

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/Straightening/Examples.lean
```
