# Triangulated cubical semantics

The namespace `RSTT.Triangulated` uses the same cubical spaces as
[CubicalReflection](../CubicalReflection/). Horizontal indices are the
nonempty chains and their products with cubes, with all monotone maps.
Each index is a retract of a cube. Values in `SSet.{u}` have the
Kan–Quillen model structure. The diagram model is injective, with
monomorphisms as cofibrations and objectwise geometric weak equivalences.

## Results

Numbering follows [Gratzer, Weinberger and Buchholtz, LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.52),
§2. The distinction between the horizontal interval and the vertical
path interval matters throughout.

* [Cohesion](TriangulatedModel/Cohesion.lean) and
  [Reversal](TriangulatedModel/Reversal.lean) construct constant,
  evaluation at the point, codiscrete, and opposite. They supply the
  adjunctions, the modality composite isomorphisms and the comparison
  between the two composites from flat to sharp.
  [Quillen](TriangulatedModel/Quillen.lean) proves the model properties,
  including the Quillen adjunction flat ⊣ sharp.
* Axioms 2 and 4. [Interval](TriangulatedModel/Interval.lean) implements
  the bounded distributive lattice in each degree with reindexing by
  lattice homomorphisms. Reversal exchanges its endpoints. The two
  endpoints induce the flat isomorphism. [Sets](TriangulatedModel/Sets.lean)
  proves fibrancy of the interval and its diagonal.
* Axiom 3. [Identity](TriangulatedModel/Identity.lean) constructs the
  relative path object as an extension along the two vertices of the
  vertical one-simplex over constant base path. All four modalities
  preserve this construction up to an isomorphism computing on reflexivity.
  [PathInduction](TriangulatedModel/PathInduction.lean) proves that the
  relative diagonal factors by a trivial cofibration and an injective
  fibration, and derives path induction with its computation rule.
* Axioms 5–7. [Detection](TriangulatedModel/Detection.lean) proves the
  equivalence between the flat counit and the constant-interval test,
  detection by all cube powers, and stability on simplices for the
  derived reflection. [Represent](TriangulatedModel/Represent.lean)
  identifies the tests with full simplicial mapping spaces.
* Axiom 8 and Lemma 10. [Mapping](TriangulatedModel/Mapping.lean) uses the
  internal exponential evaluated at the point. The transpose is an
  isomorphism of simplicial sets induced by the actual counit.
  [Sections](TriangulatedModel/Sections.lean) proves the dependent
  comparison for all interval powers and all test maps by taking the
  fiber over the specified point. For injective fibrations these fibers
  are Kan. The test display may carry non-unique witnesses.

## The small injective classifier

* [Codes](TriangulatedModel/Codes.lean) classifies diagrams with small
  fibers. A slot on a cell has type `Type u`. The universe and context
  objects belong to `Cubes.{u+1}`. [Eligible](TriangulatedModel/Eligible.lean)
  restricts this display to those passing the Kan tests in each row.
* [Classifier](TriangulatedModel/Classifier.lean) proves the equivalence
  `Universe.recognized`. A display with arbitrary context is a pullback
  of `Universe.generic` exactly if its fibers are small and it is an
  injective fibration. To see why a second step is necessary, consider
  a diagram with symmetry. Lifts at each object separately need not
  determine a natural lift. Factor the rowwise classifier through an
  injective fibration and add a retraction of the comparison to the
  code. [Rebase](TriangulatedModel/Rebase.lean) shows that this
  comparison remains an acyclic cofibration after any change of base.
  [Split](TriangulatedModel/Split.lean) represents the choice of a
  retraction and proves the reindexing law for its evaluation. The
  extended generic family is a retract of an injective fibration.
* [Realignment](TriangulatedModel/Realignment.lean) extends the code
  of an injective family along a monomorphism when the family already
  extends. This keeps both arrows in the prescribed Cartesian square.
  A pushout argument extends any specified retraction on the boundary.
* [Fibrant](TriangulatedModel/Fibrant.lean) proves injective fibrancy
  of `Universe.U` and `Universe.Total`. [SmallTest](TriangulatedModel/SmallTest.lean)
  reduces lifting to small diagrams. [SmallExtension](TriangulatedModel/SmallExtension.lean)
  extends the given families in the smaller universe before raising
  them back. The four generic [extension modules](../SpaceClassifier/UniverseExtension/)
  are built here against this package's pins.
* [Products](TriangulatedModel/Products.lean) constructs dependent
  products and relative liftings. [Contractible](TriangulatedModel/Contractible.lean)
  compares a center and paths to every point with trivial fibrancy.
  [IsEquiv](TriangulatedModel/IsEquiv.lean) applies this result to the
  mapping path factorization. It gives the internal equivalence type,
  a dependent product of contractions of homotopy fibers. In every
  context, a witness exists exactly for weak equivalences of the
  families. For those maps the whole witness display is trivial.

## Univalence

[Maps](TriangulatedModel/Maps.lean) forms the dependent function space
of the two generic families on a pair of codes. The exact classification
of maps in [MapCode](TriangulatedModel/MapCode.lean) lets
[MapExtension](TriangulatedModel/MapExtension.lean) extend an equivalence
from a small subobject while keeping the target code fixed. Witnesses of
equivalence also extend. Together these prove that the second projection
from the family of equivalences is a trivial fibration.

[Diagonal](TriangulatedModel/Diagonal.lean) performs path induction at
a given term on the diagonal. [Equivalences](TriangulatedModel/Equivalences.lean)
uses the identity map of the generic family, with its equivalence
witness, as this term. The computation law is `Equivalences.refl_map`.
[Univalence](TriangulatedModel/Univalence.lean) proves LICS Axiom 1.
`Universe.univalence` gives the section of the internal equivalence
predicate on the induced map from paths of codes to equivalences at
the generic pair. `Equivalences.univalent` and
`Equivalences.witnesses` give existence and trivial fibrancy of the
witnesses after every change of base.

## Universe levels and modal substitution

[Cumulative](TriangulatedModel/Cumulative.lean) classifies both the
generic display and the universe at the next level. Promotion of
codes commutes with substitution and has a natural decoding
isomorphism. [SmallClosure](TriangulatedModel/SmallClosure.lean)
uses the representables of the product site to prove closure under
dependent products. [SmallPaths](TriangulatedModel/SmallPaths.lean)
and [StablePaths](TriangulatedModel/StablePaths.lean) give small
extensions and the stable diagonal factorization of a small display.
These are the universe conditions of DU, Definition 4.6.

For DU, Proposition 4.7 and Lemma 4.12, [FiniteProducts](TriangulatedModel/FiniteProducts.lean)
proves that sharp preserves trivial cofibrations even on nonfibrant
inputs. [FlatReplacement](TriangulatedModel/FlatReplacement.lean)
factors the modal image over a fixed base. The first map remains
anodyne after a further sequence of modalities and any change of base.
[NamedMode](TriangulatedModel/NamedMode.lean) works with types named
by Cartesian squares over a local universe. The factorization is made
once over that universe and pulled back along the name. The introduction
map commutes with substitution by `Modal.substitute`. This applies to
the univalent universe via `Modal.flatType`.

[SmallReplacement](TriangulatedModel/SmallReplacement.lean) replaces
any objectwise Kan map with small fibers by an injective fibration
whose fibers have the same size bound, even over large bases. Over
each small context the large replacement admits a small model.
The relative extension of equivalences to this large target gives a
trivial fibration of models. A section and the fiberwise embedding
from [Ambient](TriangulatedModel/Ambient.lean) give the required
factorization. [ModalCode](TriangulatedModel/ModalCode.lean) names
the small replacement of the generic modal family. Its reindexing
law is `Modal.code_subst`. The named flat display is small and the
introduction remains anodyne after sharp followed by arbitrary pullback.

[SmallEquivalence](TriangulatedModel/SmallEquivalence.lean) gives
codes for the generic function and equivalence types in the original
universe. [Comprehension](TriangulatedModel/Comprehension.lean) and
[Substitution](TriangulatedModel/Substitution.lean) implement the
split context and term operations using the shared category with
families interface in Foundation.

## Simplicial reflection

[Comparable](TriangulatedModel/Comparable.lean) tests simpliciality
by the restriction of full vertical mapping spaces along every
presentation of the interval comparability subobject. It proves that
right Kan extensions satisfy the test. [MappingGlue](TriangulatedModel/MappingGlue.lean)
gives the corresponding homotopy pullback argument for unions.

[OrderCuts](TriangulatedModel/OrderCuts.lean) cuts the nerve of a
finite poset using two monotone interval coordinates. For two
incomparable points one can arrange that both pieces have fewer
elements. Induction reduces detection of equivalences between
simplicial types to the case of chains, where the test is represented
by a simplex. [Simpliciality](TriangulatedModel/Simpliciality.lean)
uses this argument to prove `Simplicial.criterion`. An injectively
fibrant type satisfies the comparability tests exactly when the unit of
derived simplicial reflection is a weak equivalence.

[MappingOut](TriangulatedModel/MappingOut.lean) passes the universal
property from embedded simplicial spaces to arbitrary fibrant simplicial
targets. [FlatDetection](TriangulatedModel/FlatDetection.lean) uses
the internal equivalence predicate for this result and LICS Axioms
5–7. The tests allow arbitrary injective replacements of the raw flat
types. `Flat.coded` provides these data for a named small type.

[IntervalSquare](TriangulatedModel/IntervalSquare.lean) identifies
every comparison subobject with the pullback of a single display
over the interval square. [InternalSimp](TriangulatedModel/InternalSimp.lean)
forms the dependent product of the internal equivalence predicate
of the constant function map on this display. For a fibrant type,
`Simplicial.Test.reflection_iff` identifies existence of a point
of that dependent type with internal invertibility of the unit.
The witnesses are then contractible. The predicate has a small
code whenever its input is small.

## Split comprehension

The [local universes model](Context.md) instantiates the shared
category-with-families interface over cubical spaces. It proves
substitution for dependent products, dependent sums and path
induction on the equality telescope. The dependent codes and their
term comparisons use the small injective classifier above.

## Small simplicial families

[ChainRestriction](TriangulatedModel/ChainRestriction.lean) proves
that restriction sends injective fibrations to Reedy fibrations.
Each matching family extends to the sieve of nonsurjective maps
to a chain by evaluation at the ordered image. This makes
`Reflect.L` in [Reflection](TriangulatedModel/Reflection.lean)
an explicit left exact reflection on fibrant inputs. It preserves
small maps by the section test and the Kan extension adjunction.

[RelativeReflection](TriangulatedModel/RelativeReflection.lean)
reflects the total space and the base, then pulls the reflected
family back along the unit. A small simplicial family is classified
by [SimplicialCodes](TriangulatedModel/SimplicialCodes.lean).
`Reflect.Codes.recognize` is the exact equivalence between admitting
a name and being a small injective fibration with invertible relative
unit. The universe of these codes is itself simplicial. To prove
this, [CodeExtension](TriangulatedModel/CodeExtension.lean)
extends the family along a mono that restricts to an isomorphism,
and restores the given name and witness on the boundary.

[SimplicialUniverse](TriangulatedModel/SimplicialUniverse.lean)
establishes the internal predicate for the universe of simplicial
types. The chosen reflection of a name factors through the actual
unit by `Reflect.Codes.hat_eq`, and `Reflect.Codes.decode_reflect`
computes its display. `Reflect.relative7` checks LICS Axiom 7 for
the relative unit even when the base is not simplicial.

## Modal identities and small transposition

[ModalPairs](TriangulatedModel/ModalPairs.lean) and
[ModalPaths](TriangulatedModel/ModalPaths.lean) allow arbitrary
replacements of both the modal display and the modal identity display.
First compare the pair of endpoints by two base changes, using
rowwise fibrancy and right properness. The map from modal terms to
paths of introduced terms is then a trivial cofibration. Lifting gives
the comparison with modal identities, and every comparison computing
on reflexivity is an equivalence after every base change.

For LICS Axiom 3, `Context.Locked.applyPath` interprets this comparison
in the split model. `apply_refl` and `applyPath_pull` verify computation
and substitution. `onPaths_weak` compares the actual comprehension
spaces, and `axiom3` proves contractibility of the isEquiv witnesses.
[BoundedPaths](TriangulatedModel/BoundedPaths.lean) constructs the
small boxes and a small witness that commutes with substitution for
each of the four modes.

[TinyCodes](TriangulatedModel/TinyCodes.lean) proves that each finite
tiny right adjoint preserves small maps by transposing the section
test. The witness family over the unit thus has a code at the original
level. For LICS Axiom 8 at fixed A and B, the counit comparison remains
an internal equivalence after independent replacements of the two
flat mapping objects.

## Axiom 8 over flat variables

[Crisp](TriangulatedModel/Crisp.lean) works over a constant cubical
base with an arbitrary simplicial set of parameters. The slice right
adjoint is exactly the display `Tiny.witness` over the unit.
[CrispInterval](TriangulatedModel/CrispInterval.lean) identifies
single-coordinate extension with the actual slice exponential by
the interval, and identifies the counit of the transported adjunction.

For all finite powers `Crisp.point_action` proves that evaluating the
ordinary map `g ↦ ε ∘ gᴵ` at the point yields the slice adjunction
isomorphism. The product comparison in this calculation holds the
parameter fixed in the new interval coordinates. Every extension
across the flat replacements is an internal equivalence, stable
under arbitrary reindexing. `Crisp.apply_intro` computes its action
on introduced terms. `Crisp.proof_code` classifies its equivalence
witnesses in the original universe.

[CrispGeneric](TriangulatedModel/CrispGeneric.lean) takes the parameter
space to be two copies of the point evaluation of the small universe.
Every two names in the flat lock factor through these parameters.
`Generic.represents` and `Generic.pulled_counit` verify that the
chosen code and counit already exist over the first variable alone.
The two-variable witness strictly commutes with substitution by
`Generic.proof_pull`, with contractible witness family by
`Generic.equivalence`.

## A single term of the Axiom 8 specification

The previous comparison treats the representing object as given by
the slice adjoint. [SpecCandidates](TriangulatedModel/SpecCandidates.lean)
now varies the candidate Y and the map ε from its interval power to A.
The parameter space uses the isomorphic coordinates `m : Y → R A`
via `Spec.counits`. All candidates are allowed. The equation
`Spec.computes` computes their action on a family f by raising m ∘ f
to the interval power and composing with the counit.

[SpecProduct](TriangulatedModel/SpecProduct.lean) forms the product
of the isEquiv predicates over an independent flat universe variable.
The base of the product is an arbitrary candidate. Specializing to
a candidate whose transpose is an isomorphism gives an inhabitant of
the product by `Spec.satisfies_good`. The proof checks the comparison
after the two flat function types have been replaced.

[SpecSum](TriangulatedModel/SpecSum.lean) forms the dependent sum
over the two flat variables Y and ε. Its raw display is rowwise
fibrant. The actual injective replacement is stable under pullback
as an acyclic extension. `tuple_code` and `tuple_counit` compute the
projections of the raw choice before introduction. The enclosing
function type over flat A is the annotated product from the split
model. [SpecTerm](TriangulatedModel/SpecTerm.lean) supplies
`Crisp.Spec.Package.closed 1`, a closed term of this specification,
with application and substitution checked by `beta` and
`applied_pull`. This result is in the semantic family model.
Elaboration from a raw expression is a separate judgment.

## Axioms 5–7 in a flat context

[CrispTests](TriangulatedModel/CrispTests.lean) identifies the
relative mapping space from a represented shape with evaluation of
the display, naturally in the slice over an arbitrary simplicial
parameter K. `Crisp.Tests.line` uses the actual slice exponential
of the interval. Its comparison with the constant line is
`Crisp.Tests.line_eq`.

Ordinary substitutions may come from a varying cubical context Γ.
For any `x : Γ ⟶ constant.obj K`, `relative5` and `relative6` prove
the implications between the internal tests over x. In the latter
case the converse also holds. The proof transfers row tests along
maps of parameters using the vertices of each shape. For reflection
`relative7` proves contractibility of the witness type after every
such substitution.

[CrispRules](TriangulatedModel/CrispRules.lean) combines all the
dimensions into a countable product of proof families in the slice.
`rule5`, `rule6` and `rule7` are actual morphisms over the parameter.
[CrispTestsSmall](TriangulatedModel/CrispTestsSmall.lean) classifies
the resulting products at the original level. The map `implication6`,
for example, takes the entire tuple of tests on the small flat boxes
to an equivalence witness for the unboxed map.

## Simpliciality for dependent types

For a fibration p over any context B,
[FamilyInternal](TriangulatedModel/FamilyInternal.lean) forms
`Simplicial.Family.proof p` over B. It is the dependent product over
the interval square of the equivalence predicate of the constant
function map. Its domain is the type of proofs that the family is
simplicial. The construction preserves the bound on fiber size.

`Simplicial.Family.internal` identifies having a section of this
display with the relative unit of p being a weak equivalence.
`contractible` then gives a trivial fibration. This applies directly
to the reflected family, over B itself. No fibrancy condition on B
is required.

The proof first compares vertical mapping spaces in every context
whose projection to B is allowed to vary. Subdividing a finite
poset along incomparable points proves the criterion for these
spaces in [RelativeCriterion](TriangulatedModel/RelativeCriterion.lean).
[FamilyParameters](TriangulatedModel/FamilyParameters.lean)
applies the slice exponential to vertical lifting problems. This
includes homotopies with prescribed boundary. In the reverse
direction [FamilyExtension](TriangulatedModel/FamilyExtension.lean)
uses extension along a union of subobjects which becomes an
isomorphism on simplices.

## Localization and dependent elimination

[SimplicialModel](TriangulatedModel/SimplicialModel.lean) constructs
the localized model category on the same cubical spaces. Its
cofibrations are monos. A weak equivalence is a map inducing a weak
homotopy equivalence on every simplicial shape. The fibrations are
exactly the injective fibrations equipped with the property of
relative simpliciality, by `Reflect.Model.internal_fib`. A map
between two such displays over a common context is a localized
equivalence just when it is an ordinary weak equivalence.

This model is right proper. Restriction and right Kan extension
give a Quillen equivalence with Reedy simplicial spaces.
[LocalizationEquivalence](TriangulatedModel/LocalizationEquivalence.lean)
checks both derived functors by the HTT criterion. Invoke
`Reflect.Model.structureOn` explicitly to change the ambient model
in a local instance. The default model remains injective.

[LocalizationInduction](TriangulatedModel/LocalizationInduction.lean)
proves dependent elimination for the relative and absolute units.
With a cofibrant unit the comparison is an injective trivial
fibration of internal homs, so it supports strict computation.
The original unit of the left exact reflector can identify points.
For this unit `Reflect.induction` supplies a section and a computation
term in the vertical identity type. It uses the same path display
as the interpretation of J.

## Simpliciality in split comprehension

[FamilySubstituted](TriangulatedModel/FamilySubstituted.lean)
identifies the points of a substituted internal product with locality
after any change of base. It also gives contractibility of the
substituted proof display when inhabited. In particular the product
can be formed once at the local universe of a named type.

[SimplicialTerms](TriangulatedModel/SimplicialTerms.lean) implements
`A.isSimp`, `A.reflection`, introduction and the unit on extended
contexts. Both type constructors preserve the bound on fiber size.
The type substitution laws hold definitionally. The unit becomes
an isomorphism on simplicial shapes.

Given a motive M over the reflected context and a term of
`M.isSimp`, [SimplicialElim](TriangulatedModel/SimplicialElim.lean)
provides `Context.Reflection.elim` and a computation term
`Context.Reflection.beta` in the ordinary split identity type.
The universal parameter remembers the motive, proof of simpliciality
and branch. Substitution preserves both choices by
[SimplicialElimStability](TriangulatedModel/SimplicialElimStability.lean).

## The dependent sum of small simplicial types

[SimplicialSum](TriangulatedModel/SimplicialSum.lean) uses the
interval predicate on the universal display. A span of trivial
fibrations compares it over U with the earlier presentation by
invertible reflection units. The sum is itself simplicial.

[SplitSimplicialUniverse](TriangulatedModel/SplitSimplicialUniverse.lean)
uses the ordinary split dependent sum on the universe and the
simpliciality predicate of its decoded variable. Its terms over Γ
are naturally in bijection with maps to the classifier.
[SplitSimplicialCodes](TriangulatedModel/SplitSimplicialCodes.lean)
identifies the classified maps with the small localized fibrations,
including the relative reflection of an arbitrary small display.
[SimplicialClosure](TriangulatedModel/SimplicialClosure.lean)
proves closure under composition, identity types and dependent
products along any injective fibration.

## Small double mapping cylinders

Given any span of three coded displays over a common base,
[SmallDoubleCylinder](TriangulatedModel/SmallDoubleCylinder.lean)
constructs a small injective replacement of the double mapping
cylinder. Its comparison remains a trivial cofibration under every
substitution. The intermediate raw cylinder need only preserve weak
equivalences of trivial cofibrations under pullback. This property,
called sharpness here, survives gluing along a mono.
[CylinderPath](TriangulatedModel/CylinderPath.lean) computes the glue
in the same vertical identity type as path induction. The two ends
are the composites with the actual injections.

## Dependent restriction on the cylinder

[DependentSections](TriangulatedModel/DependentSections.lean) uses
the adjunction for dependent products to define restriction.
[AcyclicRestriction](TriangulatedModel/AcyclicRestriction.lean)
shows that this map is a trivial fibration for a trivial
cofibration between sharp domains.
[CylinderData](TriangulatedModel/CylinderData.lean) identifies the
target after arbitrary substitution with two dependent branches
and a path over the specified glue. The three formulas compute the
actual restriction.
[CylinderRestriction](TriangulatedModel/CylinderRestriction.lean)
gives both an internal equivalence witness and an extension with
all three components prescribed. The third component here is a
geometric lift of the path.

## Equality after transport

[DependentCarry](TriangulatedModel/DependentCarry.lean) constructs
transport by extension from the reflexive case on a path with a
specified starting point.
[FreeEndpoint](TriangulatedModel/FreeEndpoint.lean) identifies the
space of lifts with a free endpoint with a vertex extension problem.
[DependentAction](TriangulatedModel/DependentAction.lean) extends
reflexivity to an action on lifts. Its map over both displayed
endpoints is a weak equivalence after every substitution.
[CarryEquality](TriangulatedModel/CarryEquality.lean) identifies
the target as the ordinary vertical identity display after transport.
[SectionAction](TriangulatedModel/SectionAction.lean) computes the
induced dependent action of a section at reflexivity.

## Internal equivalence of pushout restriction

[SpanBranches](TriangulatedModel/SpanBranches.lean) forms the two
dependent products for the branches. Above their pair, the motive
for the third component is the equality after transport along the
actual glue. The target display composes the pair with the dependent
product of these equality displays.
[BranchComparison](TriangulatedModel/BranchComparison.lean) compares
the geometric data with the same presentation using interval lifts.
[PushoutEquivalence](TriangulatedModel/PushoutEquivalence.lean)
proves internal equivalence of the composite restriction and
contractibility of its witnesses in every context.
[PushoutComponents](TriangulatedModel/PushoutComponents.lean)
computes the two restrictions, the lifted path, the action on that
path, and the identity type of the resulting equality.

## The generic pushout and all small motives

[ClassifySpans](TriangulatedModel/ClassifySpans.lean) classifies a
span by a pair of universe arrows with common source. All three
display squares are pullbacks and both arrow squares commute.
[SubstitutePushout](TriangulatedModel/SubstitutePushout.lean)
retains the chosen pushout on any change of base and computes
the action on the injections and the glue.
[PushoutMotive](TriangulatedModel/PushoutMotive.lean) represents
all small motives over the chosen pushout, including families
in arbitrary further contexts.

[PushoutPackage](TriangulatedModel/PushoutPackage.lean) supplies
one small code at the generic span, the actual gluing term and a
simultaneous section of the dependent product of internal
equivalence witnesses over all small motives. The witnesses form
a trivial fibration. This product uses the designated gluing term.
The package here records that term and its proof in Lean.

## The dependent sum over the gluing paths

[VariableCone](TriangulatedModel/VariableCone.lean) constructs the
map from the raw cylinder for every path with the two prescribed
endpoints. This makes the gluing path a genuine variable of the
motive. Its map may fail to be an equivalence. The relative
restriction theorem in
[ConditionalRestriction](TriangulatedModel/ConditionalRestriction.lean)
proves the required equivalence over the chosen path by testing
only substitutions through it.

[PushoutSum](TriangulatedModel/PushoutSum.lean) interprets the
dependent sum of the gluing term and the dependent product over
motives. It computes both components. The fiber over the chosen
gluing path is a trivial fibration.
[SplitPushout](TriangulatedModel/SplitPushout.lean) implements the
sum and product again with the model's split local universes.
Projection, application and substitution are checked with the
same operations as for ordinary split types.

[PushoutOperation](TriangulatedModel/PushoutOperation.lean) binds
the span in an arbitrary open context. The five inputs of
`TT.Induction.pushout` are grouped into the object of two arrows
with a common source. Application at a span name recovers both
components.

## The five split binders

[ArrowContext](TriangulatedModel/ArrowContext.lean) identifies the
context of a split function between two decoded types as the
pullback of the universe of arrows along the pair of codes.
The proof uses the classification bijection and naturality of
evaluation. [SpanBinders](TriangulatedModel/SpanBinders.lean) uses
this twice. The telescope of three types and two functions in a
context Γ is a product of Γ with the context of spans.

[CurriedPushout](TriangulatedModel/CurriedPushout.lean) gives a term
of the five nested split products in the order of the source
signature. The body is the split sum over paths pulled back from
the universal span. Opening the five abstractions and substituting
any span computes the same term as the grouped operation above.
The comparison commutes with changes of the substitution source.
This checks the outer binders. A full comparison to the syntax
would additionally relate all subexpressions inside the sum.

## Coded constructors and the gluing type

[PushoutConstructors](TriangulatedModel/PushoutConstructors.lean)
decodes the small pushout code. Both injections are split
functions. Applying the two injections to the span legs gives
terms in this decoded family. Their values compute to the coded
images of the geometric endpoints.

[IdentityTag](TriangulatedModel/IdentityTag.lean) proves that the
entire identity display is preserved by classifying a family.
[ProductChange](TriangulatedModel/ProductChange.lean) proves the
same assertion for arbitrary dependent products along a pair of
pullback squares. [ProductTag](TriangulatedModel/ProductTag.lean)
specializes it to the model's split function types and computes
evaluation at the newest variable.

Applying these comparisons in
[PushoutGluing](TriangulatedModel/PushoutGluing.lean) identifies
the geometric space of paths with the split product of the
identity types between the two function applications. Uncurrying
the selected proof at the generic argument recovers exactly the
original cylinder followed by its universe classification map.

## The fully bound pushout operation at one universe level

[PushoutMotiveCode](TriangulatedModel/PushoutMotiveCode.lean)
compares the space of motives to the split function family from
the decoded pushout to the universe. Evaluating the latter gives
the generic classifying map of the former.
[NamedPushoutIso](TriangulatedModel/NamedPushoutIso.lean) proves
that the context of the gluing term and the motive is isomorphic
to the earlier geometric context. This also holds over the chosen
gluing term.

[NamedPushout](TriangulatedModel/NamedPushout.lean) now uses five
split input products, a split dependent sum over the function of
equalities, and a split product over the motive function. It checks
the two components on every named span. The last family is the
internal isEquiv of the explicit restriction from the geometric
construction, pulled back by the context isomorphism. This argument
does not recursively elaborate the source expression for that
restriction.

## Pushout syntax and substitution

[RawPush](TriangulatedModel/RawPush.lean) checks all five
applications of the original de Bruijn expression at arbitrary
open arguments. The output is a dependent sum. The proof
substitutes the given terms through the binders and retains the
original source expression inside the sum.

[OpenSpan](TriangulatedModel/OpenSpan.lean) classifies the two
input functions by evaluating them at their newest variables.
Their arrow codes are natural under arbitrary changes of context.
The pushout name and both injections compute after substitution.
[OpenPushout](TriangulatedModel/OpenPushout.lean) weakens the
operation chosen over the terminal object. Its instantiation
opens the five abstractions at the classified span.

[RussellPushout](TriangulatedModel/RussellPushout.lean) checks
formation, injections, the elimination constant at level zero,
its five applications and both ordinary projection rules in
the same elaboration graph. The five applications are grouped
in one rule using the binder comparison. Forgetting the
elaboration derives them with five separate source applications.
The two projections commute with the semantic substitutions.
This covers the specified primitive and its instance within the
graph. Completeness of the graph for arbitrary source terms and
recursive elaboration of each expression inside the signature
remain separate problems.

## The flat comparison and its source computation

[FlatOut](TriangulatedModel/FlatOut.lean) extends the counit on
the image of the display across its chosen replacement. Extraction
of a flat introduction computes to the given value reindexed by
the flat-to-plain key.

[ModalMap](TriangulatedModel/ModalMap.lean) sends a split function
in a lock to a function on the boxes. The proof evaluates on the
newest variable and extends across the replacement of the input.
The extension is chosen at the universal lifting problem.
[ModalMapChange](TriangulatedModel/ModalMapChange.lean) uses this
choice to establish substitution for every mode.

[FlatPathTerm](TriangulatedModel/FlatPathTerm.lean) abstracts
the comparison of identity types into a split function. Applying
it to reflexivity gives the introduction of reflexivity. Both the
function and its internal equivalence witness commute with changes
of context. [RussellFlat](TriangulatedModel/RussellFlat.lean)
checks all three computations against the corresponding raw
conversions. For Axiom 3, the graph assigns the comparison to
the source J expression as a whole. The raw typing derivation
comes from `FlatParameters.pathMapTyped`.

## Axiom 8 with split interval powers and modal action

`Context.Presents.function` exhibits the split function type as a
slice exponential and `Presents.evaluate` checks evaluation.
`A8.realizes` computes the representing counit using the interval
power from `Crisp.axiom8_adjunction`. The code and the arrow are
chosen over a single flat name, so they remain fixed on adjoining
the second name. `A8.via_counit` checks this weakening. The
equations `repr_code_change` and `eps_change` hold for every
substitution of the ordinary context.

The general modal action of a map of displays is itself the
reindexing of a single map. To recover that map, `FiberMap.action`
uses the counit as a name under the lock. `action_beta` computes
the result on the raw image and `image_eq` proves equality at
arbitrary names. In particular `A8.after` is determined by the same
choice of extension used for the interpretation of `mapFlat`.
Its weak equivalence follows from the pointwise transpose.
`A8.induced_body` identifies its pullback with the evaluation of
the split arrow. The dependent product of contractions of its
homotopy fibers is small and `A8.contractible` proves its projection
trivial. The chosen witness and the function commute with substitution.

`A8.domainPresentation` and `A8.codomainPresentation` exhibit
the two families under the flat lock as presentations of the
corresponding split function types. The repeated lock on the
representing type cancels using rigidity of the actual locks.
`A8.split_beta` compares evaluation across these presentations.
The presentations give isomorphisms of comprehensions and do
not assert equality of all choices of local displays.

## Tiny interval syntax at level zero

`Russell.Elab` takes the two small type names in the actual flat
lock. It interprets `repr`, `eps`, the ordinary action, and the
small type of witnesses. `Elab.tinyAction` then applies the existing
`mapFlat` rule. `Elab.tinyProof` combines the elaboration of
`tiny` with the computation, equivalence, and contractibility
of its interpreted map. The ordinary action under the lock is
interpreted as a whole, using the two presentations compared by
`A8.split_beta`. A recursive elaboration of every subexpression of
that composite remains separate.

`Russell.CrispPair.result` instantiates this graph with two fresh,
independently bound small types. Reading the first name crosses
the second binder and the lock. The example works over an arbitrary
earlier frame.

## Function paths and type conversion

`Family.ap_pull` applies the substitution theorem for based
induction to the moving endpoint of an ordinary function.
`FunctionPath.change` first substitutes the split function,
then compares its action with the reindexed result.
`Russell.Elab.apRefl` elaborates the two sides of the reflexivity
computation with one semantic value.

The graph also has rules for expansion and conversion when the
new type is checked against the same semantic family. In
`Elab.expandPath`, both endpoints of an arbitrary identity type
are replaced by applications of the identity lambda. Its semantic
beta rule identifies the endpoints exactly. `Elab.convertPath`
uses the two source beta conversions in the other direction.
A general coherence theorem for independently elaborated,
convertible types would require more than this common-family rule.

## Binary coproducts

`HomotopyPushout.Binary` uses the pushout over the initial diagram
and the small replacement for sharp maps. Under every substitution
the raw pushout remains a coproduct. The replacement map remains
an acyclic cofibration. The proofs `inl_change` and `inr_change`
identify the two reindexed injections.

For an arbitrary fibrant motive the map `restriction` sends a section
to its two restrictions. It is a trivial fibration. The proof merges
the two partial sections on the raw coproduct and extends over the
replacement relative to every monomorphism.

`Binary.Rule.type` is the dependent sum of a left injection, a right
injection and a dependent product over all small motives. The
restriction in this last type uses the preceding two variables.
`stable_below` proves the necessary relative statement after
substituting the actual injections. The section `Rule.term` has
the two canonical projections and computes at every motive.
Its construction uses the split dependent sum and function rules.

## Two open summands and the level zero sum eliminator

`HomotopyPushout.Binary.Universal` starts with the generic
summands over two universe names. Its chosen sum is small.
`sumElim` abstracts the dependent pair of injections and
evidence over the two names. `apply_beta` computes its value
after arbitrary substitution, including simultaneous changes
of both summands. `proof_change` handles the final projection.

`RawSum.signature` identifies the raw coproduct signature by
computation. `Russell.Elab.openSum` elaborates the type and
both projections, and `Elab.sumEvidence` elaborates the proof
projection. `Elab.sumInputs` uses both injections at arguments
of the decoded types. The graph changes presentation for each
function before applying it. `left_eval` and `right_eval`
compare those applications with evaluation of the actual
projections, followed by the chosen universe coding map.
The graph handles the two applications of the constant as a
group and does not recursively elaborate its full signature.

## Propositional truncation

`Truncation.support` takes the image of a fibration in every
cubical and simplicial degree. The inclusion is an injective
fibration. For each horn in a row, choose one of its faces and
lift the simplex on that face along the epimorphic factor. The
original row fibration extends it across the simplex. Monicity
makes the resulting lift agree with the whole horn. It also
makes all row lifts natural in cubes.

`Truncation.mere` is the iterated product of the ordinary
identity family. For a family with such a witness, a section
after an epimorphic base change implies that the family is a
trivial fibration. The section gives a center for the contraction
over the cover. `trivial_cover` descends triviality by lifting
individual simplices of each cube to that cover.

`along_epi` proves that restricting sections along any
epimorphism between fibrations in a slice is an equivalence
for a proposition-valued motive. The precise hypothesis is
a term of the product of the `mere` displays at the indicated
parameter. To prove the weak equivalence, pull both section
spaces to a base that carries a section on the cover. Both
pullbacks become trivial fibrations. The argument applies in
particular over either section space. It does not require the
restriction itself to be a fibration.

`Truncation.Rule.term` packages the map to the support, its
proof of propositionality, and the implication for each small
dependent motive. The prerequisite and conclusion use the
variable motive, and the restriction uses the variable map.
Any candidate map is the canonical one by monicity. The map
to the support is epimorphic under every base change.

## Applying the truncation primitive

`Truncation.Universal` uses the generic small fibration to name
the support of any open universe element. The pullback of the
unit is an epimorphism and the decoded target is presented by a
monomorphism. `eval_unit` compares the value of the projected
map with application of a split function between the decoded
families. `unit_change` proves naturality of that function.

`Russell.Elab.truncApply` uses ordinary application to the open
universe name. Ordinary pair projections recover the unit,
the proof of propositionality and the dependent elimination
evidence. `Elab.truncInput` applies the unit at an argument.
`Russell.constants` covers every `TT.Basic` constructor, with
the four level-indexed elimination constants at level zero.
This gives values for constants in the elaboration graph.
The converse to `Elab.forget` for arbitrary derivations
remains open.

## Transport through a universe name

The operations `Family.quoteTerm` and `Family.unquoteTerm` use the
chosen classifying pullback. `Family.quote_square` compares the
graph of a term with that of its coded value, and
`unquoteTerm_pull` proves stability of the inverse transport.
`Russell.Elab.code_iff` and `value_iff` give the two round trips
in the graph. Both require an elaborated small presentation at
the source type. No arbitrary replacement of a type by an
isomorphic one is admitted. `Elab.intoSum` and `Elab.intoTrunc`
allow arguments with their own small presentations.
`Russell.unit_or_empty` gives a term of the truncation of the
sum of the unit and empty types.

`Truncation.detects` characterizes the existence of a section
of the internal propositionality display by invertibility up to
weak equivalence of the unit over an arbitrary parameter.
The proof display is then itself a trivial fibration over
that parameter. `Truncation.Universal.induced` is the actual
map of comprehensions induced by application of the split unit.
`idempotent` proves this map is an isomorphism at a truncated
name. It does not assert equality of the two universe names.

## Classifying flat and modal extensions

`Context.Locked.Transport.raw` is an isomorphism between
annotated contexts before and after coding a small type.
It respects projection, the new variable, formation of a graph,
and substitution for each of the four modes.

Choosing the two replacements independently gives a comparison
of boxed contexts. `box_weak` proves it a weak equivalence by
two out of three. The lift is chosen on the local display, so
`move_change` is strict. If we resolve the modal image of the
generic display once, `commonIso` compares its two pullbacks
by an isomorphism. `common_promote` and `common_intro` relate
that isomorphism to the actual introduction maps.

## Strict flat contexts

`Context.StrictFlat.World` uses the concrete cubical shape lock
and its key. A flag avoids applying the shape functor twice.
The equations `lock_twice`, `under_twice`, `under_key` and
`unit_locked` are equalities of worlds or arrows. The comparison
with the ordinary lock is an isomorphism. The same `Family`
represents types over either presentation.

`bind`, `fresh`, `lift` and `eta` give annotated comprehension.
`box_at` computes the composite of a binding with inclusion
into the resolved box. `recBox` eliminates into a family over
that box. Its computation and substitution laws hold as
equalities of sections. These operations address the
corresponding id/flat rules of [ModalSTT](../ModalSTT/).
At this stage they are semantic operations on typed inputs.

### Flat elimination in a second lock

`StrictFlat.World.name_twice` identifies transposition twice
with transposition once, using the composition isomorphism of
the two right adjoints. This gives `includeLocked` from the
annotated context into the annotation by an already boxed type.
`recLocked_beta` computes elimination on this whole context.
`product` and `abstraction` take the raw annotated variable
as their argument and obey strict substitution.

`scopeIso_include` compares this strict presentation with
universe coding. The input is classified in the strict lock
before comparison with the adjoint. The resulting isomorphisms
of raw and resolved comprehensions intertwine the ordinary
inclusion.

## Soundness for explicit substitutions

`Context.StrictFlat.World.sound` proves that every derivation
of [ModalSTT.Syntax](../ModalSTT/ModalSTT/Syntax.lean) holds
in the cubical model for every assignment satisfying the
declared assumptions. Its interpretation uses the split
`Family` operations, annotated comprehension and both flat
eliminators. The based context is the actual two-step telescope
of an endpoint and a path. Equality includes the sort of the
result, so substitution for J also compares the branch types.

As in the earlier Reedy interpretation, a single-valued graph
defines evaluation. There is a dummy output on malformed input.
The four sorted judgments exclude that output. Equality on
untyped expressions remains reflexive, as specified by the
syntax. The inductive proof is for the id/flat language. It does
not extend automatically to the larger Russell graph.

### A raw term for the counit

`eval_subst` handles simultaneous replacement of signature atoms.
`World.restrict` transports a model along a derivable assignment.
`eval_extract` evaluates the existing `ModalSTT.Raw.extract`
definition. On the original annotated context its section is
the cubical counit after the second projection.
`World.Closed.axiom5` compares the invertibility predicate for
this section with the one for the constant interval map. The
argument works for any injectively fibrant parameter.

### Comparing the two interpretations of out

`World.Bridge.live_joint` starts with an arbitrary Russell
elaboration of a term at a small flat type. The target contains
the Russell elaboration for `out`, a weak equivalence from
the small resolved context to the one used by explicit
substitutions, and a section evaluating `Raw.extract`.
Following the argument across that comparison and evaluating
the section gives the second endpoint of a path starting at
the interpretation of `out`. The path is a term of the split
identity family. Its extension restricts to reflexivity on the
common annotated input. No conversion between the two raw
languages is assumed.

## Testing the evaluated action of flat

`ModalSTT.Raw.mapBox` is a derived term. A map is supplied
in contextual form by a term over a locked type variable.
The test signature `StrictFlat.World.Closed.Given` consists
of two types and that map. Its assumptions contain no
invertibility witnesses.

* `passes5` tests the evaluated `Raw.extract` at the identity
  assignment.
* `axiom6` detects internal invertibility using the evaluated
  `mapBox` on the mapping objects out of every cube.
  `internal_iff` uses iterated interval powers.
* `axiom7` proves the same test for the unit of simplicial
  reflection on mapping objects out of each simplex.

These statements are universe polymorphic. For a split display
over a fibrant base, `Closed.extend` turns the powers tests
on the projection into a global section extending a prescribed
section over any subobject. This is a semantic inhabitant.
Returning a closed expression of `FlatParameters.Judges`
would require a further syntactic argument.

### Lifting horizontal cubes

For a display with proposition-valued fibers, one can replace
all the evaluated tests by lifts of vertices in each horizontal
cube. `Closed.raw_tests_iff` gives the equivalence.
`Closed.section_iff` obtains a global section from these
lifts. The vertical fibration condition supplies the missing
higher simplices, while the propositionality witness allows
descent.

### One large unary comparison

`Context.StrictFlat.Unary` interprets the parameter type
`(I → I) × I × Σ(D : U₀), isSimp D` and a U₀-valued law on it.
The pair of inequalities is

```
f(1) ∧ i ≤ f(i)  and  f(i) ≤ f(1).
```

The Phoa bounds and monicity of the interval identity display
make the constraint projection invertible. For any target D,
`const_iso` transposes a projection and proves that the resulting
constant-function map from D to functions out of the constraint
is an isomorphism in the slice. Its internal invertibility type
therefore has a trivial display. This argument permits the target
to vary and does not use its simpliciality evidence.

`predicate_small` bounds that display for the small target
decoded from the last input. `validFn` is the function into U₀
defined by classifying the predicate at the generic argument.
`tests` verifies every flat powers test for its decoded display.
`uniform` forms a dependent function by A6 and `relative` also
permits a prescribed partial section. This removes the detection
hypothesis for this semantic display. The independent syntactic
statement about `FlatParameters.Judges` is outside this result.

### Substitution and computation at a unary argument

`Unary.atInput` picks the section once over the terminal
context. Both the classified result and the selected value
commute with reindexing along an arbitrary map, by
`result_along` and `apply_along`. No fibrancy of the new
parameter is required. `quote_evidence` identifies the value
with the code of the reindexed witness for the original
predicate.

The pullback of the map tested by that predicate can be
computed directly. `decoded` identifies inhabitation of the
decoded predicate with weak equivalence of this pullback.
`realizes` identifies its action on any element over the new
parameter with the split lambda having constant body.
`specialize` packs a function, an interval point, and a
small simplicial target with its evidence, then computes the
result on an arbitrary target value and proof of both bounds.
It returns the target value as a strict equality.

### Fresh flat variables and ordinary coordinates

For a split display `D` over `X`, let `P n` denote n interval
powers. `World.Closed.testPoint n D` evaluates a fresh flat
variable of type `P n X` in n ordinary interval coordinates
and pulls back D along this map. The flat variable ranges over
the entire vertical simplicial set of horizontal n-cubes.
The interval coordinates are ordinary variables.

* `assembleEquiv` identifies values of the test with strict
  lifts of the flat counit along `P n D.projection`.
* `restrictLift_surjective` extends any such lift over the
  resolved box. It preserves the given lift on the raw
  variable. This uses the actual eliminator and its computation
  law, and makes no assumption about propositionality.
* For mere fibers, `coordinates_iff` and `tests_from_boxes`
  identify success in every dimension with passing the
  evaluated A6 tests.

`mere_of_equiv` proves propositionality for any display
presenting internal invertibility. Its proof uses the local
criterion that any section makes the reindexed display
trivial. It requires no prior global section.

`Unary.byDescent` applies these results to the coded
comparison. Each test is solved using the slice isomorphism
obtained from the Phoa bounds. The witnesses at individual
tests give a section through A6. This route does not require
a coherence assumption on the sections in different
dimensions, and need not return the chosen witnesses on
restriction. The calculation takes place in the model.

## Descending simplices and A7

`Context.A2.Clipped.shape_elab` interprets the raw
`FlatParameters.Probes.Clipped.shape n` in any annotated
scope. Each coordinate bounds the remaining coordinates.
The final type is the identity type of the lower endpoint
with itself. This display is terminal by the interval set
law. The family is small, stable under substitution and has a
name in the first universe.

`rank_square` identifies its comprehension with the pullback
of the standard simplex over the context. In the closed case
`decodedIso` gives the isomorphism for the decoded name.
`same_test` compares the two mapping tests for arbitrary maps.
For a resolution of a fibrant object, `joint` pairs the
Russell derivation of the raw name with the evaluated flat
test on the unit using exactly that decoded domain. This
is a semantic statement. Deriving A7 as a rule of the raw
proof calculus would require a separate argument.

## Scope

The flat image of a display is objectwise Kan as a map. The
stability theorem uses named types and does not choose compatible
factorizations for all unstructured presentations simultaneously.
Full interpretation of syntax requires further arguments.

## Verification

Use the versions in the manifest. From this directory run

```sh
lake build TriangulatedModel
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/TriangulatedModel/Examples.lean
```

See also the [pilot review](../../experiments/TriangulatedModel/).
