# The internal category of small categories

Import `CategoryUniverse` and open `RSTT.CategoryUniverse`.
The ambient model is the split Reedy interpretation of modal simplicial
type theory. A small category is a quasicategory in universe u. Its
classifier and universal projection live in u+1. The ordinary Tarski
universe containing **both** of these objects lives in u+2.

The
[examples](../../experiments/CategoryUniverse/Examples.lean) are clients
of the installed library.

## Main classification theorem

For a complete Segal context T and an arbitrary ordinary name
`a : Hom T Codes.U`, use
[`OrdinaryFamilies.criterion`](CategoryUniverse/Criterion.lean).
The following conditions are equivalent.

1. The whole display satisfies the relative inner and Rezk tests
   and the local lift display on its horizontal row passes the relative
   tiny interval test.
2. There is a name `d : Hom T codes` and a vertical deformation
   from a to `SmallCodes.forget.comp d` in the ordinary universe.
3. For some such d there is a field from the decoded ordinary family
   to the displayed category family with a term of its internal
   equivalence type over T.

The second and third conditions are equivalent even for a **fixed** d
by [`OrdinaryFamilies.path_iff`](CategoryUniverse/Principle.lean).
For a fixed d the second condition says precisely that the first
holds and the external marked family is classified by the zeroth row
of d (`OrdinaryFamilies.fixed`). `determines` recognizes other names by
homotopy into Cat∞ and `stable` handles change of complete Segal base.
No completeness assumption on the total space is needed as input.

For the presentation using coherent families over a point, use
[`Intrinsic.criterion`](CategoryUniverse/IntrinsicNames.lean).
The same test on a characterizes the existence of a name in this
second category and a path in the ordinary universe. `Intrinsic.terms`
identifies its sections. `Intrinsic.determines` tests equality of
classifications by homotopy of maps to the marked nerve over the
point. `Intrinsic.internal` inhabits the internal equivalence predicate
for the comparison of the two categories.

[OrdinaryProof](CategoryUniverse/OrdinaryProof.lean) constructs a
field giving the prescribed comparison on the horizontal row.
[RelativeSpace](CategoryUniverse/RelativeSpace.lean) proves that the
space of compatible extensions is contractible and that families of
extensions retain prescribed boundaries.
[Detect](CategoryUniverse/Detect.lean) proves the comparison between
categorical equivalences on the row and levelwise weak equivalences.
[PathReading](CategoryUniverse/PathReading.lean) uses the J-induced
map of ordinary univalence in the reverse direction.
The resulting field both preserves and reflects cocartesian edges.

## Codes, terms and coherence

* [CatModel](../ModalUniverses/ModalUniverses/CatModel.lean) constructs
  `World.Categories.category` as a closed family, proves the interpreted
  Rezk judgment, identifies its global terms with small quasicategories
  and computes its horizontal zeroth row. [Intrinsic](CategoryUniverse/Intrinsic.lean)
  also builds the object from the marked category of families over a point.
  `Intrinsic.rezk` uses fibrancy of that nerve. The comparison
  `Intrinsic.realizes` then uses straightening over the point.
* [Elements](CategoryUniverse/Elements.lean) constructs the universal
  display. For any context T and code F, `Elements.decode F` is the
  pullback family. `Elements.coherent` proves the relative Reedy,
  inner horn and completeness tests. On the horizontal row
  `Elements.cocartesian` supplies cocartesian transport and
  `Elements.local_test` identifies the local edge test.
* [Selection](CategoryUniverse/Selection.lean) and
  [Derived](CategoryUniverse/Derived.lean) apply the interval transpose
  to **any** inner fibration. `Reflection.tiny` identifies relative
  extension of the actual transposed local witness display with existence
  of a classifying term for the changed family. `Intrinsic.tiny` uses
  the alternative codes. `Selection.generic` works over the whole
  subcomplex of passing names and `Selection.unique` gives uniqueness
  up to homotopy there. `Reflection.arbitrary` uses the coherent realization
  of a cubical parameter, while `Reflection.relative` retains prescribed
  witnesses along every monomorphism. `Reflection.extend_codes` and
  `extend_terms` extend across the unit of homotopical reflection.
  The further adjoint lives in [cubical diagrams](../CubicalReflection/).
* [Syntax](CategoryUniverse/Syntax.lean) gives a raw signature with
  two type declarations and a sound interpretation. Alternatively,
  [Ordinary](CategoryUniverse/Ordinary.lean) uses two term parameters
  in the existing ordinary universe. [Encoding](CategoryUniverse/Encoding.lean)
  constructs their interpretations using the existing universe classifier.
  `Encoding.application` evaluates the raw term substitution and
  `Encoding.sections` identifies the resulting sections compatibly with
  reindexing. The univalence and classification proofs below concern
  these model objects. The syntax results establish sound instantiation.
  They do not derive the LICS calculus from the rules of the fragment.

## Directed univalence

For global a and b the source of `Interval.dua a b` is the universe
lift of the actual flat resolution of the **internal exponential** of
their small decoded nerves. The target is the type of horizontal lines
with both endpoints fixed. [Restriction](CategoryUniverse/Restriction.lean)
and [Exponential](CategoryUniverse/Exponential.lean) compare the row of
the exponential to the ordinary functor category. [Hom](CategoryUniverse/Hom.lean)
identifies the row of the target with the cylinder mapping fiber for
every simplicial parameter. [Discrete](CategoryUniverse/Discrete.lean)
proves that this entire target is a groupoidal complete Segal space.

`Interval.directed` in [Univalence](CategoryUniverse/Univalence.lean)
inhabits the interpreted equivalence type of this map.
[Computation](CategoryUniverse/Computation.lean) identifies its zeroth
row and proves the vertex formula `Interval.beta`. The universal
transport agrees with the input functor up to equivalence of functors.
[ReedyTotal](CategoryUniverse/ReedyTotal.lean) proves `decodes` for the
actual fiber of the universal display over the point, with the universe
lift taken before forming its nerve.

## Classification and comparison with ordinary mathematics

[SpaceTransfer](CategoryUniverse/SpaceTransfer.lean) supplies interpreted
`isEquiv` witnesses for the two space-valued results of
[ModalUniverses](../ModalUniverses/README.md). Use `SpaceTransfer.natural`
for the component map on fixed-endpoint arrows and `SpaceTransfer.yoneda`
for evaluation at the identity. The section objects represent dependent
terms over a varying base. Both witnesses work for arbitrary diagram shapes.

| Result | Scope |
| --- | --- |
| [Elements.size](CategoryUniverse/Representation.lean) | A coherent family over a u+1 base has a name exactly when each fiber is essentially u-small |
| [Diagrams.comparison](CategoryUniverse/Diagrams.lean) | Isomorphism of the zeroth row of the internal exponential for the vertically discrete base with the ordinary functor simplicial set, with evaluation on all parameters |
| [Diagrams.equivalence and inverse](CategoryUniverse/Transfer.lean) | Equivalence of quasicategories for any u-small simplicial set B with both composite homotopies |
| [Diagrams.classification](CategoryUniverse/Classification.lean) | Interpreted equivalence from the flat of the internal diagram type to the nerve of the maximal Kan subcomplex of the marked category of families |
| [Mapping.reedy_equivalence](CategoryUniverse/Mapping.lean) | Comparison using the complete Segal presentation of a quasicategory as base |
| [Mapping.agreement](CategoryUniverse/Agreement.lean) | The comparison through enriched derived Hom and the action on right mapping spaces agree up to simplicial homotopy |
| [Elements.comparison_natural](CategoryUniverse/Change.lean) | The comparison with the external total commutes with substitution in every context |
| [Diagrams.marked_natural](CategoryUniverse/OrdinaryProof.lean) | Naturality of the internal transfer with respect to literal marked pullback on the full coherent nerve |
| [Diagrams.code_iff](CategoryUniverse/RowComparison.lean) | A diagram in the ambient marked slice has a split name exactly under the object and arrow tests. The row of a name is unique up to homotopy. Substitution and change of base act on the actual section. |
| [Diagrams.familyCode_iff](CategoryUniverse/RowComparison.lean) | For a family of L-diagrams parametrized by T in the unrestricted core, the pointwise arrow test gives a single split name over L × T and a comparison path of families, and conversely |
| [ReedyTotal.compare and output_comparison](CategoryUniverse/ReedyTotal.lean) | Isomorphism of the whole split total with the coherent nerve of the Grothendieck construction, and a levelwise weak equivalence from the nerve of the actual marked output for a quasicategory base |

The marked category is constructed in [Straightening](../Straightening/).
The image condition on mapping spaces is in [HornLifts](../HornLifts/).
The two assertions about totals have different strengths. For an arbitrary
small simplicial base `Diagrams.total_comparison` produces a map over
the lifted base preserving cocartesian edges and inducing a categorical
equivalence. For a quasicategory base `ReedyTotal.transfers` also
inhabits the internal equivalence type on the total objects.

The [comparison of diagram cores](CategoryUniverse/RowComparison.lean)
uses the external `transfer` on the zeroth row of the split exponential.
For B in universe u and arbitrary L and T in u+1, `changeChoices` is a
strict isomorphism over T to the space of ordinary classifier choices,
preserving the comparison path. Then `toLifts_weak` compares these choices
with the independent geometric lifts by a weak equivalence over T.
The unrestricted presentation already requires Cartesian fibrations
over the opposite base as objects. `rowFiber_iff` and
`rowFiber_contractible` identify the inhabited fibers and prove their
contractibility. The argument uses ordinary unstraightening in the
definition of `transfer`. Interpreting the synthetic map built by gluing
and identifying its action with this comparison remain separate steps.
See the [experiment and scope](../../experiments/VerticalSliceCompare/Split.md).

## Reproduction

The Lean toolchain and the manifest agree with the pins of
[Straightening](../Straightening/). The external checkouts are in
`../../.lake/groth`. The [Lake configuration](lakefile.toml) compiles
the split-model source libraries into this package's own build directory.
This isolates the HCFP revisions used by standalone ModalUniverses and
by this comparison.

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 Independence.lean
lake env lean -j1 ../../experiments/CategoryUniverse/Examples.lean
lake env lean -j1 ../../experiments/VerticalSliceCompare/SplitExamples.lean
```

[Checks](Checks.lean) inspects every declaration owned by the library,
including private helpers. The allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. The additional tests inspect
the indicated proof dependencies within the package and its direct
references across library boundaries.

## Ordinary names at the small size

[Sieve](CategoryUniverse/Sieve.lean) starts with the ordinary generic
Reedy family. On its horizontal zeroth row, `Sieve.includeCode` is a
monomorphism. `Sieve.factor` works without a prior assumption of inner
fibrancy of the ambient projection. The selected universal projection
is cocartesian and has essentially u-small fibers by `Sieve.small`.
Its classifier in HTT gives the internal name `Sieve.internal`.

[SmallCodes](CategoryUniverse/SmallCodes.lean) proves that the
universal display itself admits u-small slots on **all** rectangles.
`SmallCodes.forget` lands in the ordinary universe of u-small types
and `SmallCodes.terms` compares sections under substitution. This size
bound is stronger than the one needed to put the two terms of
`OrdinaryCat` in a single universe.

`OrdinaryFamilies.refines_tiny` takes an ordinary name in a Reedy
fibrant context whose horizontal projection is an inner fibration.
The relative tiny criterion is equivalent to existence of a code in
the internal category and a marked comparison on the horizontal row.
`SmallCodes.retract` and `SmallCodes.same` describe the passage back to
chosen presentations. The raw subcomplex of passing names need not be
used as a complete Segal space. Normalizing its names retains their
classified families and compares presentations up to homotopy.
