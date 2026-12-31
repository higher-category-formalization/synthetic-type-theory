# Open parameters, elimination and the modal axioms

This Lean 4.36.0 package depends on the two adjacent core packages
[TriangulatedSyntax](../TriangulatedSyntax/) and [LICSModes](../LICSModes/).
All new declarations live in `RSTT.FlatParameters`.

## Axiom 1

[UA](FlatParameters/UA.lean) defines the identity equivalence and
the J term. [Singleton](FlatParameters/Singleton.lean) and
[IdFiber](FlatParameters/IdFiber.lean) derive the contraction of
the identity fiber, using a dependent split on the entire pair.
[Map](FlatParameters/Map.lean) separates formation of the map and
its equivalence type from the invocation of univalence. The constructor
`Judges.ua` requires a derivation for the actual canonical map at the
specified universe. `Canonical.betaMap` reduces its first projection at
reflexivity to the identity. See the [experiment and open clients](../../experiments/IdentityEquiv/).
The univalence of this map is an object-theory axiom.

## Checking

Run the following from this directory.

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 -DElab.async=false ../../experiments/FlatParameters/Examples.lean
```

[Checks](Checks.lean) examines the Lean axioms of every declaration from
the package, freezes the constructor lists of three inductives and checks
selected proof dependencies. Traversal for the dependency checks stops at
general renaming, whose induction handles every typing rule. The
[examples](../../experiments/FlatParameters/Examples.lean) include a valid
telescope of two flat types and a flat map, rejection tests, and an open
family evaluated at a fresh ordinary point.

## Judgments and structural rules

* [Contexts](FlatParameters/Contexts.lean) retains TT types and de Bruijn
  indices. An LICS frame of the same length records access after locks.
  Its placeholder types can be changed while preserving access by
  `Env.SameUse.snoc` and `Env.SameUse.lock`. The TT telescope supplies
  the actual types.
* [Rules](FlatParameters/Rules.lean) checks the parameters of ♭,
  introduction, the lifted function, the representing type, the counit
  and the tiny witness under the flat lock. `Valid` checks the telescope
  separately. [Access](FlatParameters/Access.lean) proves that the
  admissibility of variables agrees with LICS at every index and lock
  suffix. For a fresh universe variable `newest_iff` says that the
  representing type is admitted exactly for a flat annotation.
  [Support](FlatParameters/Support.lean) excludes inaccessible free
  occurrences in each locked argument, including occurrences below binders.
* [Operations](FlatParameters/Operations.lean) and
  [Structural](FlatParameters/Structural.lean) prove simultaneous
  renaming and substitution. `SubOK` checks each component at each
  accessible suffix. In particular, `Judges.inst` substitutes into a
  μ-annotated slot given an argument typed under μ. Single substitution
  and weakening agree with the TT operations on the nose.
* [Closed](FlatParameters/Closed.lean) proves `preserve` for every
  original TT derivation. The same term has the same type in the
  ordinary annotated telescope. `closed_type` and `closed_action` check
  the two Axiom 8 formulas on the old inputs.

## Constructions

[Action](FlatParameters/Action.lean) derives the map
`♭(B → R A) → ♭(Bᴵ → A)` by lifting `g ↦ ε ∘ gᴵ`. Both A and B can use
earlier flat variables. The proof of `axiom8Typed` forms the contractible
fiber specification before invoking the tiny witness.

[Inverse](FlatParameters/Inverse.lean) projects an inverse from each
fiber center. The right path comes from the center and the left path
from projecting the contraction to the canonical point. `leftStart` and
`leftEnd` give raw TT reductions of its endpoints. `betaMate` concerns
the modal inverse applied to an introduction. `mateFlat` types the
ordinary output under the flat lock.

[Relative](FlatParameters/Relative.lean) builds the induced map on
representing types, then transposes a family P over Xᴵ. At y in X the
result is the fiber of R applied to the total projection of P over the
unit at y. `transposeTyped` allows P to use a fresh ordinary variable
of Xᴵ in the locked context and produces a family on an ordinary X.
`transpose_sub` and `transpose_inst` verify reindexing and evaluation.

The three Axiom 8 projections are object theory rules. The comparison
with LICS concerns variable access. These results leave open a full
translation between the theories, regularity, model soundness and the
section equivalence and proposition preservation in LICS Lemma 10.

## Axiom 3 and dependent elimination

[Identity](FlatParameters/Identity.lean) defines the branch substitution
for `Judges.letFlat`. The scrutinee annotation ν satisfies ν ≤ id,
so the two supported cases are id and ♭. The branch has a new ν⋆♭
variable. `letFlatIntro` types both the redex and its reduct at the same
type. [FlatPath](FlatParameters/FlatPath.lean) uses the code family
`z ↦ let ♭w ← z in ♭(x = w)` for J. This gives the map
`(♭x = ♭y) → ♭(x = y)` and its computation at reflexivity. The
equivalence witness for this particular map is `Judges.flatId`, the
flat instance of LICS Axiom 3. [Paths](FlatParameters/Paths.lean)
derives transport, reversal and concatenation from J.

## Naturality and the fiber comparison

[Rebox](FlatParameters/Rebox.lean) derives `♭(out z) = z` for z
available under flat, then the ordinary mate equation
`ε ∘ (mate f)ᴵ = f`. [Composition](FlatParameters/Composition.lean)
computes naturality in the source.
[Naturality](FlatParameters/Naturality.lean) proves the codomain
equation and the unit comparison. Write F for the forward map of
Axiom 8 and post for postcomposition. [Square](FlatParameters/Square.lean)
and [ModalNaturality](FlatParameters/ModalNaturality.lean) yield

* `Fᵣ (♭post(R f) z) = ♭post(f) (F_d z)` for any z in ♭(X → R d).
* `F (♭(η ∘ h)) = ♭(hᴵ)` for a flat map h from X to Y.

The arrows in the first formula are the actual lifted postcomposition
maps. [Stability](FlatParameters/Stability.lean) proves substitution
laws for these paths.

[FlatFiber](FlatParameters/FlatFiber.lean) derives the two maps between
`♭(fiber f y)` and `fiber (♭f) (♭y)`. The forward map eliminates a
flat pair and applies the inverse from Axiom 3 to its second component.
The reverse map eliminates the first component with a dependent motive,
applies the canonical map of Axiom 3, then lifts pairing.
[FlatFiberBeta](FlatParameters/FlatFiberBeta.lean) computes both at
introduced pairs. See [the pilot review and open examples](../../experiments/FlatElimination/).

[Repack](FlatParameters/Repack.lean) derives propositional Ση by
dependent elimination. The two [homotopies](FlatParameters/FlatFiberHomotopy.lean)
for the comparison are dependent functions. The [left path](FlatParameters/FlatFiberLeft.lean)
uses the right inverse law of Axiom 3 and the boxed path from Ση.
For the [right path](FlatParameters/FlatFiberRight.lean), the motive
depends on the first component, varying the type of the path component.
[FlatFiberPair](FlatParameters/FlatFiberPair.lean) compares pairing with
the lifted pairing operation by flat elimination and uses the left
inverse law of Axiom 3.

## From quasi-inverses to contractible fibers

[QuasiInverse](FlatParameters/QuasiInverse.lean) uses maps f and g
with two pointwise homotopies. At y it sends a path g y = x to
a point of the fiber over y. The [lift](FlatParameters/QuasiInverse/LiftPath.lean)
uses both inverse laws for paths. [Display](FlatParameters/QuasiInverse/Display.lean)
connects the image of reflexivity to each such point by J.
[Reach](FlatParameters/QuasiInverse/Reach.lean) applies J to
f x = y to reach any specified pair, with the base case supplied by
the path calculation. Finally propositional Ση handles arbitrary
elements of the fiber. This construction accepts different universe
levels on the two sides.

The proof dependency check for this derivation stops at the two
structural lemmas for renaming and substitution, each proved by
induction on all rules. It rejects any use of univalence, flat
operations or the tiny interval among the remaining dependencies.
`FlatFiber.comparisonTyped` applies the construction to the two
modal homotopies and proves contractibility of the comparison fibers.

## Dependent function extensionality

[Rules](FlatParameters/Rules.lean) includes propositional Πη for a
well-typed dependent function. Its witness has its own syntax. The
conversion relation still has no untyped η rule. The [regression](../../experiments/Eliminators/)
explains why this matters.

[Reduce](FlatParameters/Reduce.lean) attaches a conversion to each
simplification. [Sketch](FlatParameters/Sketch.lean) and
[Engine](FlatParameters/Engine.lean) check annotated terms, including
dependent splits and open locked arguments. [LevelShift](FlatParameters/LevelShift.lean)
and [Uniform](FlatParameters/Uniform.lean) prove the soundness of
level-polymorphic certificates by producing ordinary `Judges` derivations
at every offset. A `Rises` map must preserve the accessibility and
shifted type of every variable. A fixed-level basic constant cannot be
inferred by this checker. The original calculus still admits those
constants. Search failure is inconclusive.

* [Projection](FlatParameters/Projection.lean) proves that the projection
  of a pointwise contractible family is invertible.
* [EquivInd](FlatParameters/EquivInd.lean) uses J twice and the center
  supplied by Axiom 1 to reduce properties of the underlying map of an
  equivalence to the identity. [Deformation](FlatParameters/Deformation.lean)
  proves invertibility for a self-map homotopic to identity.
  [Postcompose](FlatParameters/Postcompose.lean) combines them.
* [WeakFunext](FlatParameters/WeakFunext.lean) and
  [Funext](FlatParameters/Funext.lean) derive the contraction of
  dependent products and the operation from pointwise paths to paths
  of dependent functions. Both interfaces allow arbitrary contexts
  and levels, with the domain and family in the same universe.

The dependency audit follows the component proofs and the checking
procedure. The latter contains branches for all supported rules.
Following its constants alone cannot determine which branches an
individual script executes. Inspect the script and the typed rule
interfaces for that question. See the [experiment](../../experiments/DependentSections/).

### The specified map on paths

[PointedSection](FlatParameters/PointedSection.lean),
[IdentitySystem](FlatParameters/IdentitySystem.lean) and
[Recognition](FlatParameters/Recognition.lean) prove the fundamental
theorem of identity types for a family in the universe of its domain.
An explicit section with a chosen value over the base point supplies
centers of the encoding fibers. J on the source path and J on its
specified image contract these fibers.

For a fixed dependent function f, the family at g is the type of
pointwise paths from f to g. [PairTransport](FlatParameters/PairTransport.lean)
lifts a path of first components while allowing η-expansion of the
second component. [SectionsTotal](FlatParameters/SectionsTotal.lean)
uses this lift over the first η path. [HomotopySpace](FlatParameters/HomotopySpace.lean)
deduces contractibility of the total family by weak function
extensionality. [Happly](FlatParameters/Happly.lean) applies
recognition. `Derivation.happlyEquivalence` proves that the map given
by path induction is invertible. `happlyRefl` computes its evaluation
on a reflexive path. The computation holds under every substitution.
The earlier operation `extProof` need not be identified with the
inverse selected by those contractions for this argument.

## Comparing fibers across a commuting square

The [comparison](FlatParameters/FiberComparison/SquareComparison.lean)
takes vertical equivalences v and w, horizontal maps f and h, a
pointwise path h(v x) = w(f x) and a path w y = d. It constructs
an equivalence from the fiber of f at y to the fiber of h at d
in four independent universes. [Embedding](FlatParameters/FiberComparison/Embedding.lean)
proves that applying w to paths is an equivalence. [OverPaths](FlatParameters/FiberComparison/OverPaths.lean)
combines the pointwise comparisons of the path families.
[DomainLaws](FlatParameters/FiberComparison/DomainLaws.lean)
changes the domain along v.

[Transpose](FlatParameters/FiberComparison/Transpose.lean) uses
the Axiom 8 equivalences, modal naturality and the path at the unit.
For flat maps f from D to Yᴵ and h from X to Y it compares

* ♭ of the fiber of postcomposition by R f over η ∘ h.
* ♭ of the fiber of postcomposition by f over hᴵ.

The [pilot and tests](../../experiments/FiberComparison/) give the
fully expanded types. The dependency traversal stops at renaming and
substitution when checking the two main comparisons. It excludes the
object rules for univalence and Πη in both cases, and the modal rules
in the general square.

## Lifting equivalences and sections of a projection

[FlatEquiv](FlatParameters/FlatEquiv.lean) lifts a given equivalence
under flat. It first derives both ordinary homotopies, then eliminates
the modal input. The branch uses the inverse of the canonical map of
Axiom 3. [Between](FlatParameters/FiberComparison/Between.lean)
composes the transposition equivalence with such lifted comparisons at
both ends. Its inputs specify ordinary equivalences to each of the
two postcomposition fibers in the locked context.

For a family P over A, [Display](FlatParameters/Display.lean) sends a
point of the fiber of the total projection to the transport of its
second component. Pairing over the specified point gives the inverse.
[DisplayPaths](FlatParameters/DisplayPaths.lean) derives the path in
the fiber by Σ elimination and J. [DisplaySections](FlatParameters/DisplaySections.lean)
implements the maps on dependent functions.
[DisplayEquiv](FlatParameters/DisplayEquiv.lean) takes two local
extensionality witnesses, deriving both from [ApplyExt](FlatParameters/ApplyExt.lean)
when the domain, base and family have the same universe level.
[DisplayPower](FlatParameters/DisplayPower.lean) specializes to
hᴵ and identifies the resulting family at t with P(h ∘ t).

## Propositionality of the transposed family

For a flat family P over Y, [TestSpace](FlatParameters/TestSpace.lean)
forms the triples (y, u, v) with u, v in P(y). The projection h to Y
and both sections u and v of P ∘ h live in the flat context.
[TestResult](FlatParameters/TestResult.lean) proves that a single test
suffices. If ♭ of the section type is a proposition then every P(y)
is a proposition. Evaluate the path of sections on any triple, with
ordinary y, u and v. The path is obtained by the canonical map of
Axiom 3 and extraction. Its construction needs no invertibility
witness for that map and no detection principle for cubes.

[TestClosure](FlatParameters/TestClosure.lean) transfers
propositionality through equivalences and dependent products.
[TestFlat](FlatParameters/TestFlat.lean) proves preservation under ♭
by two eliminations and Axiom 3. [TestPredicate](FlatParameters/TestPredicate.lean)
uses the interval section equivalence at the projection from triples
for the transposed family. The input is a proof of pointwise
propositionality in the locked context. The output is pointwise
propositionality of the transpose in the ordinary context at a common
universe level. [Open clients](../../experiments/PropositionTest/)
also test the projection argument at independent levels.

[TestIteration](FlatParameters/TestIteration.lean) preserves pointwise
propositionality after n transposes, including the identity for n = 0.
[TestMixed](FlatParameters/TestMixed.lean) treats a base one universe
above the input values. For n + 1 transposes the innermost uses the
mixed comparison and the remaining n use the common-level one.
In each case an open telescope holds the base, the family and its
original proof of pointwise propositionality. Instantiating it gives
proof terms `Test.uniform` and `Mixed.propTerm` that commute with
simultaneous substitution.

## Lemma 10 with HProp and a modal product

[PathContraction](FlatParameters/PathContraction.lean) implements the
definition on LICS pp. 52:5–6. Given c choosing a path between any two
points, use c(x,x)⁻¹ · c(x,y) as center of x = y. Path induction reduces
the contraction to cancellation. Conversely, first projection supplies
the path. [PropCode](FlatParameters/PropCode.lean) therefore uses the
literal HProp code Σ A : Uᵢ, Π x y : A, isContr(x = y).
[PropSections](FlatParameters/PropSections.lean) checks the conversion
from the family of witnesses to the first projection of the code at
both endpoints of the comparison.

[FlatProduct](FlatParameters/FlatProduct.lean) implements the presentation
of the product (a :♭ A) → B(a) on LICS p. 52:8. It uses Π z : ♭A with
a dependent flat elimination on z in the codomain. Typing and β are
derived. The stronger η of a primitive modal product remains outside
this encoding. [PropProduct](FlatParameters/PropProduct.lean) abstracts
the section comparison over all flat names h : X → Uᵢ in a single
object term. The output predicate does not depend on X or h.
Application to h computes to the open comparison, and substitution
acts on the input parameters in both the predicate and the comparison.

The paper assumes a universe hierarchy in §2.1 and omits the levels
on U and HProp in Lemma 10. These derivations make two choices explicit.
In both cases X : Uᵢ₊₁. The powers are curried, indexed by an external
natural number n, and the zero power here means the space of elements
corresponding to zero-dimensional cubes.

* [PropCommon](FlatParameters/PropCommon.lean) proves
  `HProp.commonLemma10` with both predicates valued in HProp(i+1).
  This keeps the codomain fixed, using [PropTranspose](FlatParameters/PropTranspose.lean)
  with Y = Uᵢ.
* [PropUniverse](FlatParameters/PropUniverse.lean) and
  `HProp.lemma10` accept an input in HProp(i). For positive dimension
  the output is in HProp(i+1). Forming the total space over the cube
  of Uᵢ and then a fiber produces this larger level. At zero dimension
  the predicate and its level are unchanged.

Neither construction uses propositional resizing or cumulativity.
The claim with both values in HProp(i) for a positive dimension and
base Uᵢ remains open here. The [clients](../../experiments/PropositionTest/)
include the explicit Σ code, both universe conventions and both
typing derivations for application at a flat name.

## Cube tests for a map

[CubeLines](FlatParameters/CubeLines.lean) defines the ordinary line
extension property. Given lifts at both endpoints of any line in B,
it asks for a lift of that line through f. For maps with propositional
fibers this requires no specified equations at the endpoints.
[CubeSlices](FlatParameters/CubeSlices.lean) uses the postcomposition
fiber comparison to translate between lifts of a line and pointwise
lifts. [CubeSquare](FlatParameters/CubeSquare.lean) extends from two
opposite edges of a square and reassembles the slices in the other
direction. This proves that the power map has the same extension property.

[CubePower](FlatParameters/CubePower.lean) adds a modal product choosing
lifts of flat points. [CubeFlat](FlatParameters/CubeFlat.lean) uses
the flat fiber comparison to prove invertibility on ♭. For types in U₀
[CubeTests](FlatParameters/CubeTests.lean) derives the entire family of
Axiom 6 tests on curried cubes, in every external dimension. The map
and all three inputs are available under a flat lock. `Detection.detect`
exhibits the remaining use of Axiom 6 as an explicit rule of a
receiving theory. There is no such primitive in `Judges`.
[The pilot](../../experiments/CubeDetection/) explains the scope of
this reduction for Lemmas 12 and 14.

## Universal covariant family

[Classification](FlatParameters/Classification.lean) gives the closed
modal product in the classification clause of LICS Definition 16.
For a base X in U₁, the family component takes values in U₀.
`Space.subtype` and `Space.decoder` use the original syntax
`TT.spaces 0` and `TT.points 0`. `Space.uniqueNameTyped` concerns the
homotopy fiber of postcomposition. `Space.universalTyped` proves
invertibility of the specified map from flat functions X → S to the
flat dependent sum of families with covariance. Its first projection
computes by `Space.assignBeta`. The [review](../../experiments/SpaceCodes/)
distinguishes this result from uniqueness of the classifying predicate
and the remaining category and directed-univalence clauses.

## A reduction for Lemma 12

[CubeFamily](FlatParameters/CubeFamily.lean) and
[CubeExtension](FlatParameters/CubeExtension.lean) apply the map criterion
to a family P over B. If P is proposition-valued, contains the flat
points and extends from both endpoints along any ordinary line, its
projection has all three properties above.
[CubeReduction](FlatParameters/CubeReduction.lean) gives both the
tests and a term deriving a section from invertibility of the
projection. [CubePullback](FlatParameters/CubePullback.lean) and
[CubeCriterion](FlatParameters/CubeCriterion.lean) apply the result
to P(c) given by the fiber of a fixed map over q(c).

[WalkingEdge](FlatParameters/WalkingEdge.lean) chooses the common edge
r : I → E of the two triangles in the walking isomorphism. For an arrow
α : I → (C → D), `Walking.total` is the fiber over α of restriction
from E → (C → D). [WalkingEvaluate](FlatParameters/WalkingEvaluate.lean)
sends this extension to extensions of the components at flat objects.
[WalkingAssemble](FlatParameters/WalkingAssemble.lean) assembles ordinary
pointwise extensions into a global one by function extensionality twice.

[WalkingReduction](FlatParameters/WalkingReduction.lean) gives the cube
tests and continuation for the reverse direction. It requires flat
witnesses of two properties of restriction from E → D to I → D.
The fibers must be propositions, and any ordinary line with lifts at
both endpoints must lift. Deriving these from the category axioms remains
open, as does the identification of extension data with the separate
inverse-triangle presentation. The transformation is specified by its
interval map with implicit endpoints. The reverse hypothesis is a
modal product of component extensions available under a flat lock.
Axiom 6 is a separate rule interface. Its use and closure under
application in a receiving theory are explicit in
`Walking.afterSeparation`. Lemma 14 still needs its own categorical
application. See the [pilots](../../experiments/CubeDetection/).

## Four conditions on the category code

[FlatCategories](FlatParameters/FlatCategories.lean) abstracts the flat
base into a closed term. For a fixed flat family, `Categories.classifyTyped`
uses the homotopy fiber of postcomposition by `TT.objects` at that very
family. For the decoder itself, `Categories.decoderSimp`,
`Categories.decoderRezk`, `Categories.decoderInner` and
`Categories.decoderCoherent` extract the four sections from the
identity name. See the [experiment](../../experiments/CatCodes/) for
the exact statements and the distinction from promotion in Theorem 26.

## All triangles

[AllTriangles](FlatParameters/AllTriangles.lean) uses the Axiom 2
retraction to replace the square test in the preceding calculation.
`Triangle.forFlatBasesTyped` is a closed term. `Triangle.universalTyped`
checks the dependent inner-horn condition on every triangle in the
base of the decoder, and `Triangle.decoder` includes all four
conditions at once. The [pilot review](../../experiments/IntervalAxioms/)
states the levels and the role of propositionality.

[Local selection](../../experiments/LocalSelection/) instantiates a
general criterion at the actual dependent boundary map. It proves
propositionality of the local test on a fixed edge and reduces
propositionality of the lift operation to comparisons in fibers of
evaluation at zero. The latter implication uses mixed-universe function
extensionality over the line space. The condition in
`LocalSelection.coherentProp` still needs a geometric proof.

[Subtype test](../../experiments/SubtypeTest/) proves an equivalence
between the flat form of Lemma 32 and a uniqueness assertion for flat
coherent lifts of **one** family. The family on pairs of labels meets
all four tests independently. The equivalence alone leaves uniqueness
open. `SubtypeTest.sufficient` connects the earlier pointed path
condition to the original subtype statement.

[Dependent pushouts](../../experiments/DependentPushout/) checks the
three induction signatures in the full open ordinary language, before
using their primitive terms. `Derivation.Push.computesTyped` uses a
path in the dependent boundary record, including the coherence over
the gluing path. These are rules at a common universe level.

[Walking isomorphism](../../experiments/WalkingIso/) uses all three
pushouts to derive a path between the images of two points of the
first triangle in a Rezk type. The hypothesis supplies the common
edge and a contraction of each long side.

[Pointed sections](../../experiments/PointedRezk/) proves locality
of homotopy fibers of evaluation on dependent products. The final
application `Pointed.diagrams` derives the two-triangle test in the
fiber at zero used by `LocalSelection`.

[Disjunction](../../experiments/Disjunction/) derives elimination
from a truncated sum of two propositions into an arbitrary type at
the same level, given agreement on their intersection. The pushout
of the projections supplies the intermediate proposition. The resulting
operation includes both computation paths at every proof of the sum.

`Horn.extendTyped` derives a triangle from two arrows and a path at their
common vertex, under the actual Segal restriction hypothesis. The witness
records both short edges pointwise and both endpoints of its diagonal.
`Horn.sub_extend` and `Horn.sub_witness` compute under substitution.
The two pointwise agreements alone do not specify a path between the
induced corner composite and the original matching path.

`Conv.apRefl` specifies the reflexivity computation for the raw path
action, as given by based induction in the cubical interpretation
(`Context.Family.ap_refl`). Conversion on a variable path stays stuck.
See `experiments/PathComputation` for replacement and reduction tests.

## Directed gluing of the total projection

[DirectedGluing](FlatParameters/DirectedGluing.lean) works over the actual
large diagram type C → Cat. The sum and projection in the gluing formula
are exactly the original programs under weakening. The distinguished
edge computes at both ends. The projections at zero and one are
equivalences by path induction and the interval axioms, using the
derived function extensionality and quasi-inverse construction.
[GluingEndpoints](FlatParameters/GluingEndpoints.lean) takes the
univalence path at one and checks its image under idtoequiv.
[TypeSlice](FlatParameters/TypeSlice.lean) constructs the resulting
slice map in the universe of small types.

For the slice of **Cat**, [CategorySlice](FlatParameters/CategorySlice.lean)
gives `Directed.fromTestsTyped` under two explicit premises at a flat
category. They are `SubtypeTest.comparison` for the specific family over
pairs and the flat four conditions on this particular gluing family over
(C → Cat) × I. The term obtains the name by the four-condition
equivalence, evaluates its comparison of families, composes with the
terminal univalence path and lifts along the subtype. The
[computation](FlatParameters/SliceComputation.lean) holds for every
diagram and every interval parameter. The hypotheses still require
proof. The construction does not use external straightening.

See [the review and examples](../../experiments/DirectedProjection/).

[VerticalEdges](../../experiments/VerticalEdges/) proves that marked
boundaries are equivalent to pairs of pointed sections. The local
predicate for a pointed section is equivalent to contractibility of
its marked triangle spaces to every other pointed section. The raw
specialization is `LocalSelection.vertTyped` with conversion
`LocalSelection.vertBeta`. This step of Lemma 31 uses neither
simpliciality nor the Segal and Rezk conditions.

[InverseDiagrams](../../experiments/InverseDiagrams/) reduces Lemmas 31
and 32 to a specific open term of `Realization.needed` in the context
of a pointwise Rezk and Segal line, with fixed starting point. The
reduction uses the marked triangle spaces and the three pushouts.
`Triangle.fiberSegal` is an unconditional extraction of the fiber
Segal test from displayed innerness. `Directed.readsDiagrams` additionally
assumes the flat tests for the particular glued family.

`Derivation.Seam.extendTyped` strengthens the Segal horn calculation.
For an input matching path p the edge comparisons α, β now satisfy
α(1) · p = ap(F(1,0,–),q) · β(0), where q compares the two order
witnesses at the corner. The proof uses the pushout comparison for
the join and a cone over the truncated disjunction. The dependent
output and its substitution law retain this extra identity.

[LocalFunctions](FlatParameters/LocalFunctions.lean) and
[LocalSums](FlatParameters/LocalSums.lean) prove that locality for an
arbitrary small test W is preserved by dependent products and sums.
This matters for the simpliciality test, where the comparability
disjunction for two interval points has no specified inhabitant.
[LocalGluing](FlatParameters/LocalGluing.lean) transports the pointwise
assumption across the equivalence with the display fiber and applies
both closure results. [LiftedSlice](FlatParameters/LiftedSlice.lean)
gives `Directed.pointSimplicial` and `Directed.pointComplete` on the
actual family over (C → Cat) × I in an unrestricted telescope. For a
flat category, `Directed.fromLiftsTyped` and `Directed.readsFromLifts`
therefore require just `SubtypeTest.comparison` and the square and
coherent line tests on that gluing. See the [review](../../experiments/DirectedProjection/Locality.md)
and [examples](../../experiments/DirectedProjection/LocalExamples.lean).

In [CutInterval](../../experiments/CutInterval/README.md),
`Realization.graphTyped` interprets a vertical edge by cutting a
triangle at j ∧ i and transporting the marking at zero. The
comparison of the two markings over the diagonal uses the action
on the path between order proofs. `Realization.onGraphTyped`
gives the implication from `returnType` to `needed` on the literal
boundary. `Realization.liftsUnique` and `Realization.codeSubtype`
still require the return triangles in the pointed section type.

[RelativeComparison](FlatParameters/RelativeComparison.lean) proves
`Derivation.Relative.solveTyped`. For triangles F,G in a small Segal
type, prescribe paths α, β on the two edges with
α(1) · ap(G(1,0,–),q) = ap(F(1,0,–),q) · β(0), where q compares
the two order proofs. The result is a path from F(u) to G(u) for each
simplex point u and two path equalities recovering the prescribed
values. [RelativePatch](FlatParameters/RelativePatch.lean) first
constructs a dependent section on the horn via the truncated
disjunction. [RelativeRestriction](FlatParameters/RelativeRestriction.lean)
then uses the contraction of a restriction fiber and the computation
of function extensionality. This gives existence with both boundary
laws. It leaves contractibility of the coherent filler type open.

[RelativePackage](FlatParameters/RelativePackage.lean) proves
`Derivation.Relative.Shift.packedResult` for a composable pair in
a small Segal type. Given i : I and x(j∨i)=x(1), y(j∨i)=y(1) for all
j, it retains the coherent Segal filler and supplies
F(diagonal j)=F(diagonal (j∧i)). [RelativeDiagonal](FlatParameters/RelativeDiagonal.lean)
first compares F(j,j) with F(1,j) when j∨i=j. The independent
[clipping rule](FlatParameters/RelativeClipping.lean) for a single
interval function applies to the resulting diagonal tail condition.
The auxiliary comparisons may normalize an endpoint path. The
outer filler retains both given arrows and their original corner
condition. See the [construction and examples](../../experiments/RelativeHorn/).

For any j : A → B, [LocalLimits](../../experiments/LocalLimits/)
derives equivalence on pointwise homotopies from equivalence on
diagrams. The total-space criterion uses equivalence on each
dependent restriction over a diagram on B. The product rule
preserves equivalence on restrictions of dependent sections over
B. All these operations are available internally, without an
external interpretation of the horn.

For a j-local T, [BasedValues](../../experiments/BasedValues/) derives
locality of Σ y:T, Π w:X, y=u(w). The actual inner horn yields
`Realization.atEveryTyped`, pointwise Segal for the values in A(i)
carrying a path to the transported starting point for every 0=i.

[GluingInnerCut](FlatParameters/GluingInnerCut.lean) derives an inner horn rule
for the conditional function type used in directed gluing. Given predicates H,Q
on T and a family W, assume Q(t) → W(t) → ((∏ s. Q(s)) ∨ H(t)). For a
pointwise W-local family D, restriction equivalence over Σ t. H(t) passes
from D to t ↦ (Q(t) → D(t)). The term glues a full extension and the face
section with their overlap path. The two inverse laws use the right leg
and normalization of the coherent cone respectively. The triangle instance
`Derivation.GluingHorn.cutSquareTyped` uses one explicit interval hypothesis
`GluingHorn.unary`, the bounds f(1) ∧ j ≤ f(j) ≤ f(1) for every f : I → I.
For k : I → I → I, apply the bounds to s ↦ k(x ∨ s, s) at y ≤ x.
Comparing k(1,1) with y suffices to cover k(x,y) = 0 by the case of a whole
zero triangle and the bottom face. Simpliciality supplies locality for the
comparison. The result uses the actual `TT.simplex`, `TT.horn` and
`Triangle.innerOn`. No duality rule or classification principle is added.
See the [review and examples](../../experiments/InnerGluing/README.md).

[CutComposition](FlatParameters/CutComposition.lean) gives
`Derivation.CutComposition.result`. For a pointwise Segal family B
and P,Q on its principal downsets, the match between P at the
diagonal and Q at zero supplies a triangle in each B(i). The two
edge equations use Pᵢ(cut(j,i)) and Qᵢ(cut(j,i)) directly. A third
projection recovers clipping of the diagonal. The [examples](../../experiments/CutComposition/)
check the statement with the existing Segment.cut and Sorting.fiber.

`Derivation.Limits.displayTotalTyped` generalizes the total-space criterion to
P : B → T → U for j : A → B and a j-local T. If restriction is an equivalence
on sections of i ↦ P(i, f(i)) for each f : B → T, then it is an equivalence
on sections of i ↦ Σ y:T. P(i,y). The ordinary locality criterion
`Limits.totalTyped` follows by taking the family constant in its first variable.

[AnchorEquivalence](FlatParameters/AnchorEquivalence.lean) proves
`Derivation.AnchoredSections.isEquiv` for the map sending a section
of `Limits.anchored` to its first components and its marking at
reflexivity. Path induction reconstructs all markings. The two
triangles use function extensionality and the pointed-section path
rule. [AnchoredSections](FlatParameters/AnchoredSections.lean) also
gives direct equality reflection through `result`. The
[examples](../../experiments/AnchoredSections/) check both conclusions
for arbitrary families in one universe.

[MarkedReading](../../experiments/MarkedReading/) compares the
marked readings of diagrams with evaluation followed by collection.
The agreement after lifting a marked diagram uses reflexivity.
For a general diagram of anchored values it uses the action of
the original family of labels on the contraction at the base.

[ReturnTriangles](../../experiments/ReturnTriangles/) assembles
the pointwise fillers in a Segal family into a triangle of
sections. The input is a path between the endpoints of the two
traces. The long edge agrees with the trace of a new diagram on
the principal segments, using the clipping equation.

[GluingInner](FlatParameters/GluingInner.lean) gives `Directed.pointInner`
for the original gluing family over (C → Cat) × I under the interval estimate
`GluingHorn.unary`. For any base section over a triangle, evaluate the
diagram component of the square at that section. The resulting family
satisfies both tests of `cutSquareTyped` by the universal decoder.
The other square component supplies the cut. Display projection comparison,
restriction along pointwise retracts, and `Limits.displayTotalTyped` then
give the result for the total gluing. `Directed.fromCoherentTyped` and
`Directed.readsFromCoherent` apply this result to the slice construction.
Their remaining inputs, besides the interval estimate, are the coherent
line test and `SubtypeTest.comparison`. See
[the derivation and its tests](../../experiments/InnerGluing/README.md).

[TraceSpecial](FlatParameters/TraceSpecial.lean) transfers composition to
the **marked** dependent triangles for a line of small types. The forward
and backward comparisons are homotopies of traces. The map collecting
sections reflects the path at the seam. See
[TraceTransport](../../experiments/TraceTransport/) for the role of Σ
elimination in the backward comparison and the exact boundary of this result.

[LocalPropositions](FlatParameters/LocalPropositions.lean) proves the
internal statements of LICS Lemmas 31 and 32. The two instances of
31 cover small and one-level-larger bases with small fibers. The latter
applies to pairs of labels to prove 32. The inverse diagrams use
pointwise Segal fillers and the Rezk test on the marked section type.
[ReturnLoops](../../experiments/ReturnLoops/) describes the construction
and the independent transitive proof audit. [SliceByLines](FlatParameters/SliceByLines.lean)
discharges the subtype comparison in the projection example.

[PromotionRows](FlatParameters/PromotionRows.lean) constructs a dependent
outer horn extension in the direction of LICS Theorem 26. For a small
square D, give coherent local lifts on each line in every horizontal
row and an endpoint computation at the constant line on its diagonal.
Use transport on the subinterval from j to i to extend the diagonal.
`Promotion.startLocalTyped` and `Promotion.boundLocalTyped` recover the
start of the normalized side and the full boundary, including its given
path at the common vertex. The normalized side uses transport along
all initial segments. The next step compares it with the chosen lift
on a row. See the
[review and examples](../../experiments/CoherentPromotion/README.md).

[GluingCoverage](../../experiments/GluingCoverage/) weakens the
interval estimate in the projection example. The new premise says
that simplicial targets are local at the two bounds. It allows an
extension argument even when the bounds are unavailable as global
terms. The client and its separate audit check independence from
the earlier unrestricted estimate.

[PromotionLocalSide](FlatParameters/PromotionLocalSide.lean) identifies
the normalized bottom side with the selected lift on the original line.
It uses innerness on the square `λ _ j. D j 0` and the pointwise
constant-line computation at the initial vertex. Two applications
of inner horn cancellation give a path of sections.
`Promotion.Corners.Trace.localSideTyped` transports `TT.localEdge`
along this path. This proves contractibility for the row family in
the triangle. The arbitrary two-variable extension from PromotionRows
still needs a proof of uniqueness.

[ConstantUnit](FlatParameters/ConstantUnit.lean) proves the constant-line
computation for a small Segal and Rezk type. `Stationary.constantTyped`
identifies any two values of a local edge. `Stationary.ruleTyped`
identifies every value of a chosen local lift with its marked source.
The [pilot and dependency test](../../experiments/ConstantTransport/)
use only one initial vertex and a pair of triangles in the original type.

[PromotionSquareTests](FlatParameters/PromotionSquareTests.lean)
discharges the constant-line computations for a family over an
arbitrary base with pointwise Rezk fibers, innerness and coherent
local lifts. Each square has a normalized bottom side with its start,
boundary computation and local-edge proof.
[PromotionUnit](../../experiments/PromotionUnit/) records the assumptions
and the audit of both uses of the constant-line calculation.

[PromotionReduction](FlatParameters/PromotionReduction.lean) proves the
outer horn contractibility target on every locally cocartesian side
conditional on one recovery equation. For each t with a locally
cocartesian side, the explicit extension of its diagonal must equal t.
The reduction uses the pointwise Segal and Rezk conditions on the bottom
row, Lemma 31 with the specified starting path, and the row assumptions
above. It passes to a restriction of the boundary map by the local-edge
predicate, proves an equivalence there and descends contractibility
to the original fibers. See the
[expanded premise](../../experiments/CoherentPromotion/ReductionExamples.lean).

[SquareInputs](../../experiments/SquareInputs/) supplies constant-line
computations off the diagonal as well. `Squares.fromRecovery` reduces
the contraction for every prescribed local side over a general family
to recovery of a locally based triangle from its diagonal.

[VertexDetection](../../experiments/VertexDetection/) proves equality
between the endpoints of a family of triangle sections that is
stationary at the three vertices. Both edge comparisons compute at
the common vertex over the path between its order witnesses.
[VertexProbes](../../experiments/VertexProbes/) supplies all five inner
tests from innerness of a family over an arbitrary base.

[PromotionStagesAt](FlatParameters/PromotionStagesAt.lean) uses the
intermediate point j ∨ (i ∧ k) to compare two triangles. Under vertex
detection, it suffices to check the off-diagonal vertex. In
[PromotionInterpolant](FlatParameters/PromotionInterpolant.lean) the
transport on any row from i to i computes to the identity given the
constant-line computation. [PromotionRowEquality](FlatParameters/PromotionRowEquality.lean)
gives a criterion for equality of two triangles on a row, using the
uniqueness of a local side with prescribed initial path, the equality
of diagonals and a contractible boundary fiber.

### Flat interval maps and descent

`Probes.Comparison.forFlatMaps` proves the unary bounds for flat
endomaps with an ordinary argument using A8 and two Δ² instances of A7
with their reflection data. This discharges the dimension-zero case
of the cube test for the locality needed by directed gluing.
`gluingFromPositive` retains the tests in positive dimensions and
the level-one separation rule. The [experiment](../../experiments/UnaryDescent/)
checks the lock obstruction and audits these dependencies separately.

For a specified base diagram, [FixedEdge](../../experiments/FixedEdge/)
compares the criterion by contractible fibers with equivalence of
the restriction map between types with a path fixing the first side.
Both directions are derived on the actual local-edge predicate.

[PromotionReconstruction](FlatParameters/PromotionReconstruction.lean)
discharges the recovery equation. For z over a square, define
R(i,j,s) by transporting z(s,j) along the row from s to i. At s = i
the constant-line rule gives z, and at s = j this is the prescribed
extension from the diagonal. On the bottom row the triangle of
transports has the same diagonal as the repeated side of z. Both
sides are local, so the row comparison gives equality. This supplies
the last vertex for interpolation. The exact assumptions, including
vertex detection and the constant-line computations, appear in the
[expanded example](../../experiments/CoherentPromotion/ReconstructionExamples.lean).

[PromotionTheorem](../../experiments/PromotionTheorem/) closes the
square argument. `Squares.fibers` and `Squares.fixedEdge` need only
pointwise Rezk, innerness on triangles, and coherent local choices.
For any X : Uₙ and A : X → U₀ the two conclusions hold on every
square in X. The latter uses the restriction map fixing the first
side by a path. The client audits transitive proof dependencies.

[GlobalChoice](../../experiments/GlobalChoice/) derives an equivalence
of the types of selections from promotion and the repeated-line
test. It keeps the identification of the first side as an arbitrary
path and allows the promotion operation to use the entire selection.

[VertexDescent](../../experiments/VertexDescent/) extends the
calculation to one ordinary coordinate by comparing the end values
of flat maps. `Probes.Threshold.gluingFromHigher` retains tests in
dimensions at least two, reflection data and level-one separation.

[TrianglePromotion](FlatParameters/TrianglePromotion.lean) proves
the fixed-side equivalence for every map from Δ² to the base in
universe n. A triangle over the base may depend on the proof of
j ≤ i. At the common vertex the two proofs 0 ≤ 0 need not be
definitionally equal. [TriangleCorner](FlatParameters/TriangleCorner.lean)
constructs transport between their fibers together with its action
on sections by path induction. The pair agrees with the identity and
ordinary path action when the proof parameter is ignored. This lets
[TriangleRestore](FlatParameters/TriangleRestore.lean) transport the
whole restriction test along the sorting retraction, preserving the
local side and its identification. See the
[expanded map](../../experiments/CoherentPromotion/TriangleExamples.lean).
This is the dependent section test over a specified base triangle.

[GlobalHorn](../../experiments/GlobalHorn/) instantiates the
selection equivalence in the raw syntax. For X : U₁, A : X → U₀
with pointwise Rezk and innerness, `DiagramTest.specialize` compares
`Categories.coherent` with `globalLifts`. The latter quantifies over
all squares and identifications of the chosen line with their bottom.

[GlobalClassifier](../../experiments/GlobalClassifier/) replaces
the coherent local selection in the four conditions by the global
square test. `Cocart.forFlatBasesTyped` derives the flat equivalence
at X : U₁ with small fibers. `Cocart.decoder` gives those conditions
on the original decoding family. See the pilot for the distinction
between this formulation of 33 and the total diagram comparison.

[ClippedSimplex](../../experiments/ClippedSimplex/) constructs a
retraction from the n-cube onto a chain of n descending coordinates.
It recovers the entire chain with all order witnesses. The terminal
contractible coordinate uses the interval identity type at zero.

[ComparisonDescent](../../experiments/ComparisonDescent/) derives the
locality tests in all dimensions by comparison covers, using A7 on
the descending simplices and the stated reflection data. The gluing
result for the total projection uses A6 at level one. Neither
unrestricted unary bounds nor a polynomial representation of every
interval endomap are among its premises.

[CocartMap](../../experiments/CocartMap/) specifies the forward
map of this equivalence. `Cocart.assignBeta` computes the triangle
with the two forgetful maps. `Cocart.canonicalTyped` proves
invertibility of ♭assign and `Cocart.allBasesTyped` abstracts the
flat base. This proof uses uniqueness of the actual labels.

[RhoRestriction](FlatParameters/RhoRestriction.lean) combines the
individual restrictions over the type of all base triangles. The
fixed arrow is an actual function I → Σ x, A x. Its identification
is retained in both the source and target of the total restriction.
The proof applies to X in U₀ or U₁ and A with small fibers.
[RhoLift](FlatParameters/RhoLift.lean) contracts a fiber of the
map of sums from the individual contraction over its target, including
the path in the base. [RhoFirstEdge](FlatParameters/RhoFirstEdge.lean)
and [RhoPointwise](FlatParameters/RhoPointwise.lean) compare the
local-edge predicate on that total arrow with the section condition.
This result uses dependent sections for the total diagrams.

[RelativeGluePaths](FlatParameters/RelativeGluePaths.lean) derives
`Derivation.RelativeGluing.pathsTyped` for varying small fibers.
If restriction of sections is an equivalence, so is restriction
of pointwise paths between two sections. The proof identifies
the boundary homotopy family by contracting its total space,
then cancels the ordinary evaluation equivalence. See the
[derivation and loop example](../../experiments/RelativePaths/).

[FactorLong](FlatParameters/FactorLong.lean) derives invertibility of the
actual diagonal map from dependent triangles marked by locality of
their first side, for A : I → U₀ pointwise Segal and Rezk with a
chosen local lift at every input. See [TransportFactor](../../experiments/TransportFactor/)
for the two restriction calculations and the remaining steps in Lemma 34.

[RhoSource](FlatParameters/RhoSource.lean) replaces the source by
the literal function space Δ² → Σ X A. The arrow remembered on its
fiber is H ∘ edge01. [RhoProjection](FlatParameters/RhoProjection.lean)
takes H to its first projection and the curried second projection.
[RhoEta](FlatParameters/RhoEta.lean) identifies the displayed
first edge with H ∘ edge01 by a path, using the Σ-eliminator
and ordinary or mixed-universe function extensionality.
[RhoInduced](FlatParameters/RhoInduced.lean) specifies precisely how
this path changes the induced map on fibers. The result still uses
the displayed boundary presentation on the target.

[RelativeGluing](../../experiments/RelativeGluing/) extends the inner
gluing proof to arbitrary maps h between two varying small families F
and G over X in U₀ or U₁ (LICS Lemma 27). In
`Derivation.RelativeGluing`, `glueTyped` forms
Σ (y : G x), ((i = 0) → Σ (z : F x), h x z = y).
`small` and `large` derive the pointwise simplicial and Rezk tests
and the relative inner horn test from those same tests on F and G,
given the comparison locality `LocalCut.localUnary`. The proof uses
innerness of F for the dependent sum in the fiber of h, innerness
of G for paths and the outer sum, and the sorted triangle retraction
for the interval coordinate. `fromTests` discharges the locality
premise using the A6, unit and A7 inputs of ComparisonDescent.
`applyTo` specializes the universal term to open families.
`squareInner` reads the result in the square presentation of
`Categories.four`. The proof uses no lift preservation by h.
Cocartesian lifts on the output are a separate problem.

`Derivation.ShortSeam.typed` and `etaTyped` construct paths and
repacking for pairs of matching sections with a specified endpoint
path. The commuting endpoint square remains an input to the first
construction.

[ShortEdges](FlatParameters/ShortEdges.lean) derives
`Derivation.ShortEdges.proofTyped` from the dependent inner test
over the first coordinate. The map takes a triangle to its
first edge, its edge in the terminal fiber and the comparison
path at their common vertex. The proof retains the square at
that vertex in both inverse laws. `firstβAt` identifies the
first projection with the first edge of `TT.toBoundary`.
See the [derivation and examples](../../experiments/ShortEdges/).

[StartResult](FlatParameters/StartResult.lean) proves the action of a
lift-preserving transformation on locally cocartesian sections
invertible from invertibility at zero. The lines have pointwise
Segal and Rezk tests and coherent local choices. [TransportStart](../../experiments/TransportStart/)
also checks that evaluation at zero commutes with this action by
conversion and identifies the inverse by pointed uniqueness.

[FixedTest](FlatParameters/FixedTest.lean) compares the actual local
test on a single section with invertibility of the marked diagonal,
in both directions. The projection keeps the path over zero, given by
reversal of the corner path followed by evaluation of the marking.
See [the experiment](../../experiments/FixedTest/) for the formula.

[GluingLifts](../../experiments/GluingLifts/) constructs candidate
edges for Lemma 28. `Derivation.GlueLift.openSelection` takes
two `Categories.four` records, preservation of coherent local
edges on every line, and the comparison locality premise. For
each line in X × I and starting value it selects a section of
the gluing with a specified start path. Its G projection is a
coherent local edge. When the interval component starts at zero,
the construction also gives a coherent local edge in F with the
actual fiber comparisons on the zero locus. The proof uses the
source-sensitive uniqueness calculation of Lemma 31.
`decoderSelection` handles the identity of the actual decoder.
Certification of the chosen edge in the glued family requires
a further marked triangle calculation.

[PairPaths](FlatParameters/PairPaths.lean) proves the path encoding
of dependent pairs invertible, keeping the small fiber over bases
in U₀ or U₁. The first component of that encoding agrees with the
action of the projection. See [PairPaths](../../experiments/PairPaths/).

[RhoArrow](FlatParameters/RhoArrow.lean) takes the target to the
pullback of the displayed horn projection along the two outgoing
faces of a triangle. A base horn consists of two edges and a
path between their sources. Over it are sections of the two edges
and an identification after transport over that path.
[RhoCorner](FlatParameters/RhoCorner.lean) identifies this transport
with the previous common-vertex comparison via path induction.
[RhoPullback](FlatParameters/RhoPullback.lean) retains the full
fiber of the projection, including the path in the base horn type.
[RhoPreserves](FlatParameters/RhoPreserves.lean) reduces the first
edge by computation, so the equivalence applies with a fixed total
arrow. Comparing this presentation with two arrows directly in
Σ X A and a path of their sources is separate.

[HornFactor](FlatParameters/HornFactor.lean) compares a dependent
edge over a line with its local first side and the matching arrow
in the final fiber. The derived equivalence includes its computation
on every triangle marked on the first side. See
[TransportHorn](../../experiments/TransportHorn/) for the hypotheses.

[Distribution of matching data](../../experiments/MarkedDistribution/README.md)
derives ΠΣ distribution, decomposes the marked dependent sum while
retaining all transport witnesses, and treats powers and homotopy
fibers. `Derivation.MarkDistribution.displayTyped` and `fiberTyped` compute the
two families of types needed for the diagonal test in Lemma 28.

[MatchingDiagonal](FlatParameters/MatchingDiagonal.lean) proves
both implications between `TT.localEdge A f` and the invertibility
of diagonal restriction for the family of pairs of a value x in
A(i) and a map from j = 0 to x = f(i). The terms
`RelativeGluing.diagonalOp` and `RelativeGluing.localOp` require
only a line of small types and a section. See the
[proof and open examples](../../experiments/MatchingDiagonal/).

[DiagonalCut](FlatParameters/DiagonalCut.lean) proves that the
dependent diagonal test is closed under cutting by k(i) = 0 for
an arbitrary interval endomorphism k, assuming the local unary
rule and simplicial fibers. The comparison with restriction to
the subobject j = i works for every small dependent family.
See the [proof and examples](../../experiments/DiagonalCut/).

[MarkedAccess](FlatParameters/MarkedAccess.lean) strengthens the
zero-locus extension by a specified retraction on constant
functions, under the local unary rule. See the
[open applications](../../experiments/MarkedAccess/).

[ArrowLines](FlatParameters/ArrowLines.lean) proves invertibility
on pairs of short edges with the endpoint path and a dependent mark
on the first edge. The hypotheses are invertibility on marked sections
and at the last point. The [experiment](../../experiments/ArrowFibers/)
specifies the transformation of all four entries.

[MarkedSimplicial](FlatParameters/MarkedSimplicial.lean) proves
locality of the marked display from locality at its two endpoint
fibers and specializes this to simpliciality for arbitrary maps
between simplicial types. See the
[applications](../../experiments/MarkedSimplicial/).

[TotalReflectionFlat](FlatParameters/TotalReflectionFlat.lean)
derives pointwise invertibility from invertibility of the actual
map of dependent sums over a fixed base. Small families may have
a base in either U₀ or U₁. Restricting to flat points leaves the
original maps on fibers unchanged. See the
[argument and applications](../../experiments/TotalReflection/).

[RhoTotalHorn](FlatParameters/RhoTotalHorn.lean) compares the two
horn presentations for every pointed small type, including the
interval. The total horn contains an arbitrary path between the
sources of its two arrows. Its image is a base horn together with
two sections and a path after transport. [RhoPairPaths](FlatParameters/RhoPairPaths.lean)
uses the code contraction for arbitrary endpoints. [RhoTwoEdges](FlatParameters/RhoTwoEdges.lean)
splits each edge and encodes their source path. [RhoRegroup](FlatParameters/RhoRegroup.lean)
proves both inverse laws for the reordering into base and displayed
data. No Segal or local cocartesian hypotheses enter this comparison.
Compatibility over the base horn is a separate calculation.

[ShortFinish](FlatParameters/ShortFinish.lean) proves invertibility of
the action on sections over one line from preservation, invertibility
at its two endpoints, and the indicated Rezk, Segal, lift and inner
hypotheses. The [calculation](../../experiments/ShortAction/) includes
the homotopy on matching paths at the corner.

- `Derivation.MarkedRows.throughGraph` combines the two marked line rules and
  unary locality with a map preserving local edges between two families
  satisfying the four tests over an open base in U₁. It derives all four tests
  on the glued family over the product with the interval and preservation
  by its first projection to the pulled-back target. `projectTyped` separately
  types that very projection. The two line rules are explicit inputs here.

[RhoOuterPullback](FlatParameters/RhoOuterPullback.lean) compares the
two homotopy pullbacks over the base horn after fixing a total arrow.
[RhoOrdinaryProjection](FlatParameters/RhoOrdinaryProjection.lean)
proves compatibility with the projection of both endpoints and the
action of the first projection on the source path. This follows by
path induction in the total type. [RhoOrdinaryHorn](FlatParameters/RhoOrdinaryHorn.lean)
uses the dependent-pair eta path pointwise to recover the original first
edge. The two pullback comparisons preserve the triangle and that
edge. Each path in either homotopy fiber is retained. These are
comparisons of the targets of restriction. Comparing the maps out of
a total triangle requires computation of the common-vertex path.

- `Derivation.MarkedRows.reindexFour` restricts all four tests along a
  map of bases, up to definitional conversion of the composite.
  `projectionMorphism` supplies both families, the typed projection
  and its preservation of local edges from the hypotheses of
  `throughGraph`.

[MarkedGluing](FlatParameters/MarkedGluing.lean) proves LICS Lemma 28
and Corollary 30 in the coherent local formulation. For X in U₁,
small families F and G satisfying `Categories.four` and a map h
preserving local edges, `Derivation.MarkedRows.classified` derives
the four tests on Gl over X × I and proves preservation by the
projection to the pullback of G. Its other premise is comparison
locality. `classifiedByDescent` uses the level-one separation rule,
reflection units and simplex checks instead. `onDecoder` applies it
to the identity of the decoding family. See the
[proof and tests](../../experiments/MarkedRows/README.md) for the
diagonal restriction calculation and the use of uniqueness.

[SectionProducts](FlatParameters/SectionProducts.lean) handles an arbitrary
dependent product of small families over I. It assembles coherent local
lifts from choices in each column and proves preservation for the induced
map under the specified source comparison. The [review](../../experiments/SectionProducts/)
describes the typed η calculation and the role of the comparison.

[RhoActualMap](FlatParameters/RhoActualMap.lean) constructs the
ordinary restriction into the homotopy pullback. The two edges
are obtained by precomposition. Their common source path is the
action of the total triangle on the identification of the two
order witnesses. [RhoActualFixed](FlatParameters/RhoActualFixed.lean)
checks preservation of the first edge by reduction.
[RhoCodeComparison](FlatParameters/RhoCodeComparison.lean) identifies
the two common-vertex codes by path induction, including the equality
required after applying an arbitrary map from the base path type.
The comparison of the entire fixed-edge maps is separate.

- `Derivation.VerticalTransport.corollary` and `atPoint` prove the
  transport calculation of Corollary 29. For each point x they give
  both the endpoint square for all initial data and an equality of maps
  from F₀(x) to F₁(x) between transport in endpoint coordinates and
  the original map α(x). They use the very lifts in the four-test
  witness from marked gluing. The two marked line rules and unary
  locality are inputs to `corollary`.

- `Derivation.VerticalTransport.action` discharges both marked line
  rules in the transport calculation. The theorem `byDescent` gives the
  full endpoint square and computes transport under the same A6, A7
  and reflection hypotheses as `MarkedRows.classifiedByDescent`.

- `Derivation.ProductLine.proofTyped` proves the section comparison
  for a product of small line families. It needs equivalences of the
  two endpoint products, together with the geometric conditions and
  preservation on each line. The Rezk, Segal, lift and repeated-target
  inner conditions of the product are derived in `passageTyped`.

- `Derivation.EdgeComposition.rightTyped` fixes a section on the bottom
  edge of any dependent inner triangle. Restriction of the marked
  sections to the right edge is an equivalence. The argument uses
  relative sums and an extension over the union of faces.
  `TT.incl` and `TT.edge12` are the actual restriction maps.

- `Derivation.TotalContraction.overPoints` proves contractibility of
  each total fiber at a flat target from invertibility at flat base
  points. `zeroTest` uses A5 at the level of the total space for the
  zero-dimensional A6 test. The witness of componentwise invertibility
  may be ordinary. `restrictPoints` returns that same flat product
  from a total equivalence with no use of A5 or categorical hypotheses.

* `EdgeComposition.frontTyped` compares the first-projection fiber of a pullback
  of two maps with possibly different domains to a fiber of the second map.
  The path component is the reversed seam followed by the image of the
  first-projection path. This is an equivalence of the actual comparison
  map in the syntax. See [EdgeFront](../../experiments/EdgeFront/README.md).

- `Derivation.PowerTransfer.allDims` transfers contraction at every
  flat cube along a square commuting by conversion with vertical
  equivalences. `criterion` uses A5 and A6 explicitly to obtain
  invertibility.

[RhoOrdinaryRestriction](FlatParameters/RhoOrdinaryRestriction.lean)
closes the restriction square for the ordinary horn.
`Derivation.Promotion.Rho.Outer.Ordinary.promote0` and `promote1` derive,
in the syntax, the equivalence on the complete fibers at any locally
cocartesian total arrow. The hypotheses on the family are pointwise
Rezk fibers, inner filling and coherent local lifts along all lines.
The base can lie in either universe, with small fibers. The ordinary
horn is the two outgoing edges with a path of their sources.
The target is the homotopy pullback over the corresponding base horn.
[RhoCodeAction](FlatParameters/RhoCodeAction.lean) maps the path of
codes into this pullback with its first arrow fixed.
[RhoSquareComparison](FlatParameters/RhoSquareComparison.lean)
computes the two ends, including both paths, to give the commuting
square. The final proof cancels the equivalence of pullbacks from
the displayed restriction theorem. The normalization routines return
proofs of `Conv`, including under binders.

- `Derivation.PowerSplit.step` changes the presentation of the
  interval power of a total map. The comparison splits a line into
  a base line and a section. Its inverse laws work with small fibers
  on either size of base. Naturality holds by conversion.

[Composition and right cancellation](../../experiments/EdgeComposition/README.md)
are internal consequences of pointwise Rezk, innerness and coherent
local lifts. For a section over a triangle with local 01 edge,
`EdgeComposition.compositionTyped0` and `compositionTyped1` give both
directions between locality on 12 and 02, for bases in U₀ and U₁.
`squaresTyped` covers sections of squares at any base level. The proof
uses Theorem 26 on the bottom edge, the inner horn on the right and
a comparison of the two restrictions at a variable height. The
[examples](../../experiments/EdgeComposition/Examples.lean) extract
the two implications separately.

[Transport35Preserves](FlatParameters/Transport35Preserves.lean)
derives the preservation statement of LICS Lemma 35 in the syntax.
For a small-valued family on `X × I`, assume pointwise Rezk fibers,
innerness and coherent local choices on all lines. The base `X`
may lie in either universe. The edge predicate is the local test
`Promotion.DiagramTest.P`. On each line of `X`, take the square
of chosen vertical lifts. Function extensionality on the specified
initial paths identifies the bottom with the input section.
Composition in the lower triangle marks the diagonal, and
right cancellation in the upper triangle marks its top.
`Derivation.Transport35.transportTyped0` and `transportTyped1`
use the choices on `j ↦ (x,j)` obtained directly from coherence.
The variants `arbitraryTyped0` and `arbitraryTyped1` allow any
assignment of vertical lifts. All four conclusions use
`GlueLift.Preserves`, the hypothesis consumed by gluing.

* [Glue36Map](FlatParameters/Glue36Map.lean) constructs the map of LICS
  Lemma 36 from actual choices on lines over `X × I`, at any base universe.
  The two endpoint corrections of `t ↦ j ∨ t` are paths in the interval.
  The comparison with the identity line identifies the transport at zero
  with [Transport35](FlatParameters/Transport35.lean).
  [Glue36Endpoints](FlatParameters/Glue36Endpoints.lean) proves invertibility
  on both endpoint fibers of the split map. Only the upper endpoint uses
  the Segal and Rezk hypotheses on that fiber, via stationarity.
  [Glue36Flat](FlatParameters/Glue36Flat.lean) assumes Axiom 4 in the form
  `isEquiv (♭(1+1)) (♭I) (mapFlat endpoints)` and converts two ordinary
  endpoint tests into `TotalContraction.pointwise` for a flat family map,
  at base levels zero and one. Preservation of local edges is separate.
  The [review](../../experiments/Glue36/README.md) records the tests.

[LineInduction.lemma34](FlatParameters/FiberDetection.lean) derives
the flat point criterion for a preserving flat map over any flat base
in U₀ or U₁ from the A5 and A6 rules. The proof factors edges and then
iterates the test for the section family over Xᴵ, obtaining all cube
dimensions. In the other direction total invertibility alone suffices.
The [audit](../../experiments/LineInduction/Examples.lean) checks both
the use of the factorization and independence from the classifier.

[Glue36Through](FlatParameters/Glue36Through.lean)
proves the factorization of direct transport through any intermediate
height. The theorem `Derivation.Glue36.Open.throughTyped` takes the
pointwise Rezk condition, innerness and preservation by the shift.
For a chosen lift on the line `s ↦ i ∧ s`, shifting yields a local
edge in the constant upper fiber. Stationarity and the two endpoint
identifications give `α(u,z) = shift(u,i,climb(u,i,z))`. This works in
every base universe with small fibers.

[FamilyEndpoints](FlatParameters/FamilyEndpoints.lean) detects total
invertibility and a path of families from the two endpoint tests for
a flat preserving map over X × I. It also compares the actual maps
to the raw Σ code in the presence of two names. The [client](../../experiments/FamilyPaths/Examples.lean)
checks that only the second step needs the code and its propositional
predicate. These results take preservation as an input.

The `Glue36Base*` modules derive the lower transport identity from
pointwise Rezk and the triangle inner test. The same stationarity
argument at the upper endpoint gives the second axis of the actual
gluing map. `Glue36.Applied.forGlue` then applies A4 to both axes over
a flat family and flat coherent local choices. It concludes pointwise
equivalence over the flat points, in the form consumed by Lemma 34.
See [the experiment](../../experiments/Glue36Base/README.md).

The modules `Glue36Pairwise*` reduce preservation for the actual gluing map to
preservation on two coordinate lines. `Glue36.Open.pairwiseTyped` works
for bases in either of the first two universes. It uses the derived mixed
function extensionality principle to transport the test along the line
reconstructed from both projections. The proof computes the split on
the pair. It does not assume strict eta for products. See
[the experiment](../../experiments/Glue36Pairwise/README.md).

`Derivation.SmallNames.classifyTyped` constructs a flat name, including
its decoding path, from the four flat tests at either base level. For
a small base the proof pulls the tests to X × (Σ Y : U₀, X = Y),
applies the large classifier and restricts the name along the
reflexivity section. Both operations take place under the flat lock.
The small-base result asserts existence of a name.

In `Glue36Classified`, the actual target of the comparison in Lemma 36
passes all four tests in the large base universe. Given the unary locality
rule and the source family tests, `Glue36.Applied.classifiedFromFour`
uses the source's own coherent lifts. The more general
`classifiedWithProjection` accepts any coherent choice and also proves
that projection to the pulled-back upper endpoint family preserves marked
edges. See [the experiment](../../experiments/Glue36Classified/README.md).

`Derivation.MarkedNames.preservesTyped` proves that preservation of
marked lines by a fixed family map is a proposition. The proof uses
extensionality over lines, sections and markings, then the fixed-edge
calculation. `uniqueTyped` combines this result with uniqueness of the
two names. Both base levels are covered, without any classification
hypotheses on the families.

`Glue36.Applied.presents` substitutes any open input into the comparison
proved over the product telescope. Its argument is the stage proof of
preservation and its outputs are the four tests for the target and
preservation for the comparison into it. See
[the experiment](../../experiments/Glue36Present/README.md).

`Glue36.Motion.replaceTyped` derives the initial-fiber replacement in
Lemma 36 at both base levels. Given a marked section along `(v,k)` and
a path `k 0 = 0`, it returns a marked section over `(v,0)` together with
an equality from its climb to the given section. Path induction produces
the initial preimage. The proof uses the chosen bottom lift, preservation
by climb and uniqueness of marked lifts with a specified source path.

[The gluing map](../../experiments/GluePreservation/README.md) preserves
local cocartesian edges by `Glue36.entireTyped0` and `entireTyped1`
(LICS Lemma 36). These terms use the four source tests and unary locality.
`Glue36.Applied.glueFromFour` gives both the four target tests and
preservation for this same map. The lower slot agrees as an element of
the entire fiber of transport, including its path. The
[examples](../../experiments/GluePreservation/Examples.lean) apply the
result to the decoder over Cat × I and display the alternative
`glueByDescent` with its explicit separation and comparison premises.

[GlueEquivalence](FlatParameters/GlueEquivalence.lean) derives the
total equivalence and family path in Corollary 37 for actual glue.
The base is flat in U₁, fibers small. A4, A5 and A6 are explicit,
together with either unary locality or the two reflection units and
their comparisons on simplices. The [audit](../../experiments/GlueEquivalence/Examples.lean)
requires the two corrected endpoints, preservation, all cube tests and
univalence. It excludes the raw Cat and external comparison.

The forward map in Corollary 38 is `Diagram38.map`. It reads a classifier
on the cylinder as the diagram of its two endpoint types and the chosen
vertical transport. The target also carries two actual classifier names
and proof of preservation. `Diagram38.forward` is its image under flat.
Both maps commute with substitution. See [the experiment](../../experiments/Diagram38/README.md).

`Diagram38.Reverse.construct` derives a gluing name for a fresh
flat argument using unary locality. `functorTyped` abstracts this
branch to define a reverse map. `evaluateAt` and `beta` give the
specialized name and code for any flat argument. `byGluing` turns
the two stated family-level computations into an internal proof of
invertibility of the flattened forward map itself.

`Diagram38.sameDecode` uses Lemma 31 on the initial family and path
induction to compare the two diagrams even when the chosen lifts differ.
`Diagram38.targetExt` lifts paths through the propositional part of the
target. `Diagram38.fromName` combines both results for any specified
name of a family on the cylinder. See
[the experiment](../../experiments/Diagram38Same/README.md).

[Reconstruction](../../experiments/GlueIndependence/README.md) from the
two endpoints and the family map computes to the original gluing family
by `Diagram38.rebuildDecode` and `restoreAction`. The internal path
`Diagram38.etaTyped` reassembles the diagram by two dependent pair
eliminations. `Glue36.Applied.sameTarget` shows independence from lift
choices along an equality of cylinder families, using the Rezk and
inner tests on the source.

`Diagram38.Reverse.leftAt` compares the decoded input to the gluing of
its actual forward record using Corollary 37. `leftInverse` gives the
left inverse homotopy for the flattened forward map under the locality,
A4, A5 and A6 inputs. `withRight` reduces invertibility to the remaining
right-hand computation, while `byDescent` uses the probe tests for
unary locality.

`Diagram38.testsOfName` recovers the four tests along the original
decoding path. In an ordinary context `Diagram38.vertical` obtains the
upper endpoint's Segal and Rezk tests, coherent choices on the gluing,
and preservation by the projection from any diagram with the unary
locality assumption. See [the experiment](../../experiments/Diagram38Vertical/README.md).

[ArrowIdentity](../../experiments/ArrowIdentity/) proves the right inverse
of the cylinder comparison by converting a square with vertical
equivalences into a path of triples. `ArrowIdentity.cylinder` proves
isEquiv of ♭ applied to the actual diagram readout under A4, A5, A6
and unary locality. `byDescent` takes the reflection inputs instead.

`Diagram38.Interval` takes X = Σ Y : U₀, I = Y with center (I, refl I).
For any large codomain, center evaluation gives the equivalence
from diagrams on X × I to interval diagrams. Pullback by the second
projection is its specified inverse. The corresponding comparison
on maps X → Y uses center evaluation and constant maps. The two
squares involving restriction to an arbitrary j : I commute by
conversion, so they cover both endpoints.

- `Diagram38Fibers` restricts an equivalence over a base along a homotopy
  of the structure maps. The three types may be in independent universes.
  Its flat form takes invertibility of the flat map, uses flat identity
  elimination on the homotopy, and crosses both actual fiber comparisons.
  On the diagram map the two endpoint names reduce to the original
  restrictions. Thus `Diagram38.Fibers.atEnds` gives an equivalence between
  the flat types of lines and named arrows over two prescribed maps to
  `Cat`, conditional on `Diagram38.Reverse.conclusion`.
  `Diagram38Post` also permits a change of the base by an equivalence with
  a path between the selected points.

[Automatic preservation](../../experiments/SingletonPreservation/README.md)
uses stationarity and target lift selection to show that ordinary family
maps preserve local edges on a base with pointwise constant lines.
`SingletonMap.named` obtains this for any two named families on the
singleton of I. `present` builds the corresponding arrow diagram in an
ordinary context, retaining its first projection by conversion.

- `Diagram38Change` transports a map between families along two endpoint
  paths in an ordinary context and gives a path between the full arrow
  records. The map and path compute at reflexivity. Both operations
  commute with substitution and respect conversion in all eight arguments.

`Diagram38.Projection.projected` gives invertibility of the flat map of
the specified composite from Cat-valued arrows, via the projection to I
and the classifier at the large contractible parameter X. Its input is
invertibility of the flat classifier at X. The pair of constant diagrams
is an equivalence on endpoint pairs, and both end names of the composite
compute by conversion. `Projection.hom` therefore identifies ♭ of the
ordinary endpoint fiber at (A, B) with ♭ of the fiber of `Fibers.q X`
at the corresponding constant diagrams. Both sides retain the endpoint
paths. The theorem assumes no locality or truncation of the fibers.

[Evaluation at the center](../../experiments/SingletonEvaluation/README.md)
gives an ordinary equivalence between family maps on the singleton of I
and functions at its center. `SingletonMap.comparisonTyped` specializes
this to the decoded constant diagrams of two categories. Its inverse
extends a function by transport along the contraction.

- `IteratedGlue` reindexes local-edge preservation along an arbitrary base
  map and composes preservation witnesses on the actual image sections.
  It constructs the twice glued family over the square and derives its
  four tests and preservation by the projection to the last family.
  The four tests persist along restriction, including restriction to the
  triangle. Identifying a given family with this gluing needs the further
  transport comparison of Lemma 39.

[NamedArrows](../../experiments/NamedArrows/) identifies the fiber
over constant category names with the function type between their
decodings. The proof constructs an equivalence over the pair of
names, moving the arrow along both identity witnesses.
`NamedArrows.byDescent` yields ♭Hom(A,B) ≃ ♭(A → B) from the
cylinder comparison with its explicit inputs. The left ♭ remains.

`HomEndpoints.comparisonTyped` changes the single joint endpoint path
into two independent paths in an arbitrary context at any universe.
The proof contracts the total space of codes by two identity inductions
and applies path recognition and totalization. It shifts the generic
proof before taking the domain I → X, which leaves I small.
`Diagram38.Projection.separateHom` specializes the comparison to Cat and
composes under ♭ with the same conditional diagram classification.

- `SquareTransport` compares the chosen transport along the diagonal of an
  arbitrary square with the composite along the bottom and right sides.
  It uses pointwise Rezk, relative innerness and the given coherent lifts.
  The proof keeps their source paths in the comparison of the two lifts.
  The square is an open parameter and no endpoint is assumed to be a
  strictly chosen lift.

[GlueSquares](../../experiments/GlueSquares/) identifies two gluings
from a commuting square whose vertical maps induce total equivalences.
The restriction theorem changes the target of the map from Lemma 36,
pulls it back along a given map and transports the source along a
specified path. Preservation and total invertibility are retained
through all three steps. This is a reduction of Lemma 39 to the
geometric square and the two endpoint comparisons.

## Hom types and directed univalence

`HomLocality.jointTyped` and `HomLocality.separateTyped` derive
interval locality of the two fixed-endpoint hom types in U₀ and U₁.
The proof extends paths on both horns of a square in a Segal type,
keeping the endpoint witnesses, and compares q(0) with q(i) along
j ↦ q(j ∧ i). In U₁, small retract presentations of path types let
the horn argument use small disjunction elimination. In U₀,
`HomLocality.jointSmall` supplies these codes by identity. The
[client](../../experiments/HomLocality/Examples.lean) checks the
joint fiber used by the diagram classification.

`HomLocality.catSmallPaths` supplies the U₀ retractions of all identity
types of `TT.cat`. The code at (x,y) is an equivalence of decoded types.
Ordinary univalence and the propositional decoder fibers give a
comparison to identity. Correct its value on the diagonal by the inverse
loop before applying path induction. This gives the required retraction
without assuming Segal locality or any resizing rule.

`Directed38.ofStable` implements A5 on this fiber. `Directed38.byDescent`
specializes it to a Segal witness for `TT.cat`, retaining the boxed
function type and the hypotheses of `NamedArrows.byDescent`. This route
is conditional on Lemma 41.

## LICS Lemma 39

[TriangleAssembly.lemma39](FlatParameters/Glue39.lean) produces the
map from a flat cocartesian family to the restriction of its iterated
gluing, the preservation proof, an invertibility witness on total
spaces and a path of families. Its hypotheses are A4, the A5 and A6
rules at level 1 and the reflection units and tests used for unary
locality. `glue₂` also accepts that locality directly. The
[client](../../experiments/TriangleAssembly/Examples.lean) spells out
the target, checks the proof dependencies and distinguishes the raw
result from `fromDiagram`, which uses the classified family on Cat.

## Direct proof of LICS Corollary 38

[Directed38.corollary38](FlatParameters/Corollary38.lean) derives
Hom(A,B) ≃ ♭(A → B) for flat names, under A4, the A5 and A6 rules at
level 1, and the reflection inputs used for unary locality.
[Edge38.embedding](FlatParameters/Edge38Mono.lean) uses the cylinder
comparison over the universal pair of lifts. It reflects equality
of the records consisting of two endpoint types and a function.
[Fiber38](../../experiments/Fiber38/) carries the embedding to the
homotopy fiber with both endpoint identifications.

`Preserved38.images` proves that the actual function images of a
line of arrows agree at the two ends. It uses the marked map on
the universal family of edges from the forward cylinder comparison.
Reindexing to the line and applying mixed homotopy induction retains
both endpoint transports in `Fiber38.imageAt`. The Segal and Rezk
tests used in this step are on decoded fibers. The
[examples](../../experiments/Preserved38/Examples.lean) also show
where the embedding of the record map is needed to reflect equality.

The [direct audit](../../experiments/Edge38/Examples.lean) excludes
the Segal route on Cat, the triangle construction and external
classification results. The earlier conditional route remains usable
for a general Segal type with small path codes.
