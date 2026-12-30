# Grothendieck constructions and higher operations over finite pointed sets

Run `lake build` and `lake env lean -j1 Checks.lean` here. Import
`OperadGeometry` and open `RSTT.OperadGeometry`. The package reuses
[FinLifts](../FinLifts/) and the repository pins of Mathlib, HCFP and
LeanFormalizations.

## A strict comparison for every small ordinary diagram

For a small category C and a strict functor F from C to small categories,
`comparison F` is an isomorphism of simplicial sets

$$
N(\textstyle\int_C F) \cong N_{N\circ F}(C).
$$

The left side uses Mathlib's `Grothendieck`. The right side is HCFP's
relative nerve, as in
[HTT 3.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=213).
Both projection triangles commute as equalities in Lean. For example,
the following statement needs no choices of quasi-inverses.

```lean
import OperadGeometry
open CategoryTheory HigherToposTheory RSTT.OperadGeometry

universe u
example {C : Type u} [SmallCategory C] (F : C ⥤ Cat.{u,u}) :
    (comparison F).hom ≫ relativeNerveProjection (F ⋙ nerveFunctor) =
      nerveMap (Grothendieck.forget F) :=
  comparison_over F
```

* [Basic](OperadGeometry/Basic.lean) pushes each prefix of a string in the
  total category into the fiber at its last vertex. The proof checks transport
  along composites and compatibility with arbitrary ordinal maps.
* [Decode](OperadGeometry/Decode.lean) recovers each object at the end of
  its own prefix. An arrow is read in the target prefix. The source object
  is identified by compatibility with the shorter prefix. The two inverse
  laws account for the `eqToHom` terms in the Grothendieck construction.
* [Classification](OperadGeometry/Classification.lean) transports HCFP's
  HTT 3.2.5.21 along the isomorphism. `cocartesian` proves that the projection
  is a coCartesian fibration. `edge_test` uses the equivalence test in the
  target fiber. `classified` transports the marked Cartesian equivalence to
  the universal pullback for the lifted opposite projection. The classifier
  is `strictQuasicategoryDiagramOppositeNerve`, with the objectwise opposite
  taken before forming the nerve, following the convention in the
  [HCFP classification theorem](https://github.com/higher-category-formalization/higher-topos-theory/blob/937790821e8f0b22ef070743f3eaa8abfab7d1d9/HigherToposTheory/Chapter3/QuasicategoryRelativeNerveClassification.lean#L1338-L1388).
  These results concern strict diagrams on ordinary bases.

[Operators](OperadGeometry/Operators.lean) specializes to the diagram of
categories `FinLifts.Palette.family A` over the skeleton of finite pointed sets.
The original comparison functor has a strict inverse. `Operators.markedOver`
gives an isomorphism in the category of marked simplicial sets over the
inert-marked base. `Operators.canonical` identifies the chosen lift with the
Grothendieck transport edge. `Operators.inert_iff` computes its marking.
[Comparison](OperadGeometry/Comparison.lean) also proves
`comparison_reindex` and `grothendieck_reindex` for every ordinary functor
$G:D \to C$. The isomorphism commutes with reindexing, and the square
of nerves of Grothendieck constructions is a pullback. The theorem
`Restricted.pullback` specializes this to the inert-only example. Over the
inert subcategory it is a coCartesian fibration. Composing that projection
with the inclusion into the full base destroys this property.
`Restricted.contrast` checks both claims.

## Moving the higher homotopy into operation spaces

Fix two abelian groups A and B in `Type 0`. Objects over arity n are tuples
of n integer weights. Given X of arity n and Y of arity m, a vertex over
a pointed map f consists of a label in $A^m$, subject to $f_!X \le Y$
coordinatewise. Here $f_!$ sums over the fibers of non-basepoint outputs.
Every such operation has automorphism group $B^m$ and there are no arrows
between distinct operations. Thus the operation space over f is empty when
the inequality fails. When the inequality holds and f is admitted it is a
disjoint union indexed by $A^m$ of copies of the classifying space of $B^m$.

The higher labels matter for composition. Under a second operator over g
the two label systems compose by $(a,b) \mapsto g_!a+b$, separately on
vertices and on loops. In particular an inert projection selects one
coordinate and a binary fold adds two coordinates. This defines a
simplicial enrichment in [Tracks](OperadGeometry/Tracks.lean) and
[Enriched](OperadGeometry/Enriched.lean). The mapping complexes are
nerves of groupoids. `Higher.operations_loop` detects a nonidentity
automorphism in the fundamental groupoid whenever B is nontrivial, there
is at least one output, and an operation exists. The concrete tests
`Higher.Binary.loop`, `Higher.Binary.add` and `Higher.Binary.moved` give
a loop over the binary fold for B = ℤ/2, addition of loop labels under
whiskering by the fold, and a loop label moved by the transposition.

The implementation applies the Cartesian form of HTT 2.4.1.10 to the
opposite enrichment. [Enriched](OperadGeometry/Enriched.lean) then
reverses the simplicial nerve and identifies its base with the ordinary
nerve of finite pointed sets. `Higher.over`, `source` and `target` compute
the projection and endpoints of the actual edge.

| `Higher.p q A B` | Base maps admitted | Inert lifts | CoCartesian fibration | Left fibration |
| --- | --- | --- | --- | --- |
| `q = True` | All | Yes | Yes | No |
| `q = False` | Inert | Yes | No | No |

The missing fold proves `Higher.restricted`. The strict increase from weight
zero to weight one over an identity proves `Higher.not_left`.

## Comparison with the operad conditions

The following tests follow
[HA 2.1.1.10](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=174)
and the approach to operadic nerves in
[HA 2.1.1.22–27](https://www.math.ias.edu/~lurie/papers/HA.pdf#page=176).

1. **Inert lifts.** [Enriched](OperadGeometry/Enriched.lean) proves a
   strict pullback of enriched mapping complexes in all degrees whenever
   $f_!X=Y$. A factorization is unique on ordinary operators. Precomposition
   preserves the loop labels, so the same calculation works on strings in
   the operation groupoids. The projection on mapping complexes is a Kan
   fibration. HCFP therefore applies to the resulting homotopy pullback.
   The theorem `Higher.lifts` gives a lift from any specified source
   vertex. The converse in [Marking](OperadGeometry/Marking.lean) uses a
   homotopy inverse to the comparison into a pullback. The resulting
   factorization lies over the required base map because a homotopy into a
   discrete complex has equal endpoints. This forces the reverse weight
   inequality. `Higher.edges` accounts for every edge and `Higher.marking`
   detects exactly the coCartesian ones over inert maps.
2. **Operations over a fixed map.** [Operations](OperadGeometry/Operations.lean)
   computes the strict fiber of the actual enriched Hom projection over f.
   `Higher.decomposition` proves an isomorphism with the product over all
   outputs, including the empty product. It allows arbitrary choices of the
   projection lifts expressed as `FinLifts.Projections`. The earlier
   criterion in ordinary nerves and `Higher.criterion` impose the same
   condition on these choices. `Higher.post` identifies the components with
   enriched whiskering by the chosen lifts. The proof includes the action
   on all simplicial degrees.
3. **Arity.** [Marking](OperadGeometry/Marking.lean) gathers any list of
   unary colors into one object and supplies marked projection edges
   with the prescribed targets.

## Fixed-map fibers in the quasicategory

[Strict](OperadGeometry/Strict.lean), in the namespace `Higher.Strict`,
works with HCFP's
`rightMappingSpaceMapFiber` in the opposite simplicial nerve. Thus an
operation from X to Y is read from Y to X, over the reversed base map.

* `Strict.General.natural` compares the actual map on right mapping spaces
  with the Q-singular complex of the map on enriched Homs. This applies
  to any simplicial functor in the chosen universe. To identify the actual
  edge of a given enriched arrow, `Strict.General.read_point` checks the
  generating edge of the thickened interval, whose forward Hom is terminal,
  and uses naturality. `Strict.vertex_read` computes the base vertex as the
  image of the specified edge f under reversal.
* `Strict.identify` identifies the strict fiber with the Q-singular complex
  of the operation groupoid's nerve. `Strict.homotopy` checks that the
  strict pullback also computes the homotopy fiber. The natural map in the
  other direction, from the operation groupoid's nerve to the strict fiber,
  is a geometric weak equivalence by `Strict.weak`. Its construction uses
  the mate of HCFP's projection from Q-realization. `Strict.include_read`
  identifies its value on each operation with the actual nerve edge.
  `Strict.loop` detects nonidentity endomorphisms in the homotopy category
  of the resulting Kan complex under the same hypotheses as above.
* `Strict.decomposition` is an isomorphism from this fiber to the product
  of the strict fibers over the unary output maps. For each component,
  `Strict.post` checks compatibility with enriched whiskering and
  `Strict.include_project` gives a commuting square of the two weak
  equivalences. The chosen postcomposition on strict fibers uses the
  Q-comparison. We have not shown that a separate construction by filling
  inner horns yields the same operation up to coherent homotopy.

For example, with an output at hand we can ask for a nonidentity loop
in the strict fiber of the actual map on right mapping spaces.

```lean
open RSTT.OperadGeometry RSTT.FinLifts RSTT.Simplicial.Transfer.FinStar

example {q : Prop} {A B : Type} [AddCommGroup A] [AddCommGroup B] [Nontrivial B]
    (X Y : ListObj q A) (f : Based X.arity Y.arity)
    (u : Projections.Ops X Y f) (j : Fin Y.arity) :
    RSTT.ClassifyingDiagram.Higher.hasLoop (Higher.Strict.fiber B X Y f) :=
  Higher.Strict.loop B X Y f u j
```

These tests cover this pair of examples. A generic library of ∞-operads
and a formal proof of HA 2.1.1.27 are still open.

## Comparison with the ordinary operators and the Reedy model

In [Comparison](OperadGeometry/Comparison.lean), the original operators
map to the enriched nerve with zero higher labels. `Higher.include_over`,
`Higher.include_edge` and `Higher.preserves_marking` compare the projection,
the edges and the inert markings. The inclusion reaches every vertex.
Thus the walking-isomorphism lift in the ordinary example supplies such a
lift in the enriched one. `Higher.reedy` and `Higher.complete` give a Reedy
fibration of the associated complete Segal spaces in each example.
`Higher.row_zero_criterion` transports the coCartesian criterion across
the row-zero isomorphism. An independent test in the bisimplicial model
using dependent triangles remains open.

## Synthetic comparison

[sHoTT's cocartesian arrow](https://github.com/rzk-lang/sHoTT/blob/f3176d918c293faa42efbdda729963aba05bbf7e/src/simplicial-hott/13-cocartesian.rzk.md#L28-L95)
requires contractibility of the type of factorizations through a fixed
dependent edge for each base triangle and lifted diagonal. A cocartesian
family combines the isoinner condition with lifts for every base arrow.
The inert-only projection tests a weaker existence requirement. In
[rzk-formalizations](https://github.com/higher-category-formalization/rzk-formalizations/blob/086b01d72e67686d3f582d55c7b1e2ebf345595a/src/categories/51-cocartesian-lift-uniqueness.rzk.md#L142-L151),
contractibility of lifts assumes a lift, function and extension extensionality,
innerness and a Rezk target fiber. Related arguments concern
[variable factorizations](https://github.com/higher-category-formalization/rzk-formalizations/blob/086b01d72e67686d3f582d55c7b1e2ebf345595a/src/categories/56-cocartesian-flat-factorizations.rzk.md)
and [dependent outer tetrahedra](https://github.com/higher-category-formalization/rzk-formalizations/blob/086b01d72e67686d3f582d55c7b1e2ebf345595a/src/categories/57-cocartesian-outer-tetrahedra.rzk.md).
Those sources were read for comparison. No Rzk code was executed.

For Proof Transfer one would still need to compare the interpretation of
the dependent factorization type with the homotopy fiber of the comparison
map for that same triangle, in families over all choices of data. The
coCartesian calculation here is external. In particular, a proof in
`Higher` uses HCFP's nerve theorem directly. It does not derive this
theorem from an internal synthetic proof.

## Checks

[Checks.lean](Checks.lean) audits package declarations against `propext`,
`Classical.choice` and `Quot.sound`. It also follows opaque proof bodies to
check selected dependencies, stopping at the boundary of the package.
The legacy-format Mathlib import in `Basic` can produce a
`requiresModuleSystem` warning, as can earlier experiments.
