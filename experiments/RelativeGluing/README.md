# Relative directed gluing

Import `FlatParameters.RelativeGlueSquare` and open
`RSTT.FlatParameters.Derivation.RelativeGluing`. This experiment treats
the iso-inner conclusion of Lemma 27 in the LICS 2026 paper.

For a base X in U₀ or U₁, two small families F and G, and any fiberwise
map h from F to G, `Glue` is the open expression

    Gl(x,i) = Σ (y : G x), ((i = 0) → Σ (z : F x), h x z = y).

`Map` is the dependent function type of h. `glueTyped` checks formation.
`Tests` combines pointwise simpliciality, pointwise Rezk completeness,
and the relative inner horn test over **every** triangle in the base.

* `small` and `large` type the universal terms `proof 0 v` and `proof 1 v`.
  Their only input v is a derivation of `GluingHorn.LocalCut.localUnary`.
  `applyTo` specializes either term to an arbitrary open X, F, G and h,
  with a witness of `Tests` for each input family.
* `fromTests` obtains both universal terms from the comparison descent
  inputs. These are A6 at level one for the derivability predicate,
  `Comparison.Units` for the inclusion of comparable pairs, and the A7
  unit tests `Descent.checks` on the clipped simplices. These are explicit
  premises. See [ComparisonDescent](../ComparisonDescent/README.md) for
  their precise scope. The interval calculations use A8 internally.
* `fromFamilies` applies this to the existing level-one
  `Categories.four` records. It keeps the first three tests after
  promotion to triangles. `squareInner` returns the inner witness in
  the original square presentation. `Examples.lean` applies both the
  universal term and the square result to the actual decoder
  `TT.objects` over `TT.cat` with the fiberwise identity.

## Proof and checks on assumptions

1. **Variable families.** For j from A to B, a family T on B is
   orthogonal to j when restriction on dependent sections is an
   equivalence. `relativeSumTyped` proves the dependent sum rule. Extend
   the first component, transport the second along the path produced by
   the first extension, and check both triangles by repacking sections.
   The first family may vary over B. `restrictions` uses the independent
   [path restriction proof](../RelativePaths/README.md) for pointwise
   identity families.
2. **Geometry.** Take j to be the actual horn inclusion. Over a section
   y of G, the family of fibers of h is inner by the relative sum rule
   for F and path restriction in G between h z and y. This uses the inner
   hypotheses of **both** families. For a section y, apply the local
   cut rule to its now simplicial inner fiber. Finally use the sum rule
   again with G as first component. `innerTyped` applies this proof to
   a triangle in X × I. Its X component indexes the two inner hypotheses
   directly. Its I component extends to a square by sorting, and the
   actual retraction `Triangle.restrictedPath` plus function
   extensionality transports the answer back.
3. **Pointwise tests and use.** `atGluedTyped` closes locality under
   this gluing for any test type without a chosen point in it. Apply
   this separately to truncated comparability and to the walking
   equivalence. `applyTo` checks capture-avoiding substitution through
   all four binders. `restrictSquare` reads the triangle answer on each
   square by restriction along the two coordinates.

Neither cocartesian lifts nor preservation of lifts by h is used in the
iso-inner proof. Simpliciality of X and flatness of the four data are
also unnecessary under the stated premises. The result does not prove
the existence of cocartesian lifts on Gl or identify transport along
the interval.

## Matching sections

The independent module `FlatParameters.ShortEta` imports
`FlatParameters.ShortSeam`. In the namespace `Derivation.ShortSeam`,
`typed` constructs a path between matching section triples from two
homotopies and their commuting endpoint square. It performs dependent
homotopy induction on both homotopies using `Relative.strongChecked`
and `Seam.descentChecked`. The square then identifies the two endpoint
paths by the unit laws. `etaTyped` repacks a triple by two dependent pair
eliminations. This argument keeps the endpoint path as data throughout.

## Reproduction

The variable sum rule, horn specialization and open application were
first checked as separate pilot modules here, then moved into
`formalization/FlatParameters`. Run the following there.

```sh
lake build FlatParameters.RelativeGlueSquare FlatParameters.ShortEta
lake env lean -j1 ../../experiments/RelativeGluing/Examples.lean
lake env lean -j1 ../../experiments/RelativeGluing/Checks.lean
```

The audit follows dependencies through declarations in the imported
packages. It rejects reliance on earlier unrestricted unary estimates
and checks that both relative closure proofs, the local cut, the
retraction, and the required input and output conversions are used.

The combined target passed 899 build jobs. The examples passed and
the isolated audit covered 8,038 declarations and 13 dependency checks.
