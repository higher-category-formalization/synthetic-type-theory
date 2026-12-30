# Triangulated model review

## Experiment

The pilot modules were checked in dependency order against
`CubicalReflection` and its pinned dependencies. A module called
`Name` under this directory's `TriangulatedModel/` can be checked from
`formalization/TriangulatedModel` with

```sh
dir=../../experiments/TriangulatedModel
lake env lean -j1 -DElab.async=false -R "$dir" \
  -o .lake/build/lib/lean/TriangulatedModel/Name.olean "$dir/TriangulatedModel/Name.lean"
```

The first group established the modal adjunctions and interval
calculus, through the dependent tiny transpose. The second checked the
constant-family equations, the induced equivalence of identity types
and relative path induction. The comparison for sharp uses adjunction
uniqueness twice. Forgetting the second endpoint of the path object
gives a pullback of a trivial fibration, ensuring that the same object
works for path induction.

## Integration

After the individual checks the sources moved into
[TriangulatedModel](../../formalization/TriangulatedModel/). The combined
build succeeded. The first combined audit over both groups checked 387
declarations against the standard three Lean axioms and verified six
proof dependency tests. The checks include the retracts used for cube
detection, the counit formula used for the dependent transpose and the
vertex-extension argument for path induction.

## Downstream use

[Examples](Examples.lean) imports only the package. It checks the path
induction rule for an arbitrary family, flat and sharp transport, cube
detection, stability on the two-simplex, and a two-interval transpose
between Kan section spaces. The checked client does not assume that
the flat functor preserves all injective fibrations.

## Small classifier and equivalence witnesses

**Experiment.** The first classifier supplied a strictly Cartesian
square for families with small slots. Restricting the codes to Kan
families yielded fibrancy in each row. The next pilot added the
splitting of injective replacement, with a universal reindexing law
and a relative extension theorem. This avoids making a globally
natural choice of lifts for arbitrary unstructured families. Separate
pilots checked small tests and raising, and the internal formulas for
contractibility and equivalence.

**Integration.** The universe audit traces recognition through the
weak equivalence after arbitrary change of base and the retraction.
The relative classification proof uses the equality of the chosen
names, the corresponding tags and gluing of retractions. Fibrancy
requires both the small lifting criterion and small extension.
The equivalence tests trace contractibility to the actual path
object and use the comparison with the mapping path factorization.

**Downstream use.** Clients classify a small injective fibration,
use fibrancy of the total space, extend a code along a small acyclic
cofibration, and check that after arbitrary reindexing of a weak
equivalence the witness display remains a trivial fibration.

## Univalence

**Experiment.** We checked the function code and the extension of a
map of classified families first. Its equivalence witness is an actual
dependent type. The path comparison is defined by lifting at the
identity of the generic family.

**Integration.** The audit traces Axiom 1 to small equivalence
extension, relative classification, lifting for arbitrary boundaries,
the internal equivalence predicate and path induction. The computation
at reflexivity is audited separately.

**Downstream use.** The examples specialize the witness to any two
codes over a common context, and check its underlying map at
reflexivity against the name of the identity.

## Cumulative universes and modal factorization

**Experiment.** The successor operation was tested by raising the
generic display and the terminal map of its base. The smallness
tests use sections over small contexts. The modal computation first
checks finite powers on vertical spaces. Replacement then uses only
objectwise Kan fibers and the injective model factorization.

**Integration.** The audit tracks promotion to classification, small
products to the section criterion, and stable path types to the
endpoint map. It checks the sharp action via finite powers and modal
substitution via Cartesian naturality and relative weak equivalences.

**Downstream use.** The clients form sums, products and identity
types with codes. They replace a named flat display and verify that
the first map is still anodyne after applying sharp and then pulling
back along an arbitrary parameter. The output display is injectively
fibrant as a map.

## Small replacement

**Experiment.** The small models over a large target were tested
first, separately from the embedding into a diagram of optional
fiber elements. The latter preserves fiber size and turns a relative
weak equivalence into a trivial cofibration by factoring it through a
small trivial fibration.

**Integration.** The audit follows small replacement through model
extension and the cofree embedding. It checks the actual code of the
replaced flat display and the sharp image of its introduction map.

**Downstream use.** The clients instantiate the new comparison over
the generic display and arbitrary changes of base. The separate
[replacement tests](ReplacementChecks.lean) also use small products,
their identity types and path induction for substituted diagonals.

## Simpliciality and the flat tests

**Experiment.** Separate pilots tested the finite chain and empty
cases, then constructed the pushout of nerves for two inequalities.
Induction on cardinality establishes detection on every finite poset.
The raw and replaced flat tests were compared by actual commuting
squares.

**Integration.** The criterion is traced to gluing, finite cuts and
the weak equivalence at each simplex. The universal property uses
the relative lifting result for embedded targets. The audit checks
that the internal versions use the equivalence predicate of the
model, including the comparison with the constant interval map.

**Downstream use.** Clients test idempotence for two independently
chosen resolutions. They use mapping out into an arbitrary simplicial
type, and obtain witnesses of the internal equivalence predicate for
the flat counit and the maps out of a 2-simplex after replacement.

## Internal simpliciality

**Experiment.** The first pilot presented the comparison predicate
over the square. The second computed the lifting problems of the
internal constant map in the slice. The two implications were tested
separately, using gluing in one direction and arbitrary vertical
parameters in the other.

**Integration.** The audit checks that both implications and the
internal equivalence detector occur in the reflection theorem. It
also checks the proof of contractibility and the small code.

**Downstream use.** The clients produce a point of the dependent
type for a reflected object and prove its witness space contractible.
They recover invertibility of the unit from such a point and classify
the simpliciality predicate for any small fibrant input.

## Small simplicial families

**Experiment.** A pilot factored each map into a chain through its
ordered image. This gave a natural extension of a Reedy matching
family on the cubical boundary. The construction was used to keep
the reflection on fibrant types and families strictly functorial.

**Integration.** The audit traces restriction to image refinement,
matching on simplices and the cubical pushout product. It traces
the simpliciality of the universe to extension of small equivalences,
restoration of the unit and preservation of prescribed witnesses.

**Downstream use.** The examples reflect a general display over its
original base, compare mapping spaces out of a 2-simplex, decode the
reflected name and check the full witness type of simpliciality for
the classifying universe. The final client checks the internal
mapping property for maps into that universe.

## Split comprehension

**Experiment.** The [local universes model](../../formalization/TriangulatedModel/Context.md)
uses the existing Foundation interface. Initial checks established
the pullback of an arbitrary telescope and the equations on pairs
and functions. For path induction, parameterizing the branch as
well as the motive allowed one fixed lifting problem to solve all
its substitutions.

**Integration.** [ContextChecks](../../formalization/TriangulatedModel/ContextChecks.lean)
audits the three standard axioms and checks 14 dependency chains.
These include the path eliminator through the acyclic mono and
its computation, and the code for dependent products through
smallness on arbitrary display parameters.

**Downstream use.** [ContextExamples](ContextExamples.lean) substitutes
into an open induction rule and computes the identity function,
duplication and reflexivity on arbitrary arguments. Further tests
construct terms by decoding the universe operations and check that
decoding a dependent product commutes with substitution.

## Modal identities and small tiny types

**Experiment.** For Axiom 3 the key step is a comparison of the
two contexts of pairs. The first change of base only assumes rowwise
fibrancy. The second uses right properness. This gives a lifting
problem over the fixed display, so neither the term nor the proof
of equivalence requires new choices on substitution. For Axiom 8
we tested smallness by mapping a small parameter into a fiber and
then transposing the resulting section.

**Integration.** The six modules from
[TinyCodes](../../formalization/TriangulatedModel/TriangulatedModel/TinyCodes.lean)
through [BoundedPaths](../../formalization/TriangulatedModel/TriangulatedModel/BoundedPaths.lean)
use the existing injective classifier, split identity types and the
actual locked boxes. Dependency checks follow the path comparison
back to reflexivity and through the internal equivalence predicate.
They also track the smallness test and the extension of the counit
comparison between the replaced mapping types.

**Downstream use.** [Examples](Examples.lean) uses the flat lock,
quotes the equivalence proof in the universe and reindexes the proof
along a substitution. It checks the effect on reflexivity and the
weak equivalence of the two comprehension spaces. Further clients
classify a tiny type and compare twice iterated interval powers on
the replaced flat mapping types.

## Axiom 8 with two flat variables

**Experiment.** The precomposition functor fixes every constant
cubical base. Its right adjoint in that slice is the original
witness pullback over the unit. We compared the two left adjoints
on arbitrary parameters, including the relative product isomorphism.
The resulting vertical isomorphism agrees with evaluation of the
actual ordinary action at the point.

**Integration.** Eight modules from
[Crisp](../../formalization/TriangulatedModel/TriangulatedModel/Crisp.lean)
to [CrispGeneric](../../formalization/TriangulatedModel/TriangulatedModel/CrispGeneric.lean)
connect this comparison to locked boxes, the small generic display
and the slice interval exponential. The audit follows the comparison
through the adjunction, its extension to the small boxes, the base
change of the counit and the proof of strict substitution.

**Downstream use.** [Examples](Examples.lean) checks the one-interval
counit and reindexes an equivalence for arbitrary replacements.
The two-variable examples use terms in a flat lock. They check
substitution into the chosen code and into the equivalence proof,
the computation of the representing display, and contractibility of
the equivalence witnesses.

## Discreteness, cube detection and simplices with flat variables

**Experiment.** We first identified relative mapping spaces out of
represented shapes in the slice. The implication at an arbitrary
ordinary substitution needs a further argument. Pullback to the
parameter of a different row still detects an equivalence, since each
shape has a vertex. This permits a single parameter to be used at all
steps of the constant-line calculation.

**Integration.** The modules from
[CrispTests](../../formalization/TriangulatedModel/TriangulatedModel/CrispTests.lean)
to [CrispTestsSmall](../../formalization/TriangulatedModel/TriangulatedModel/CrispTestsSmall.lean)
use the same internal homotopy fibers and small boxes as the Axiom 8
comparison. The audit follows the three proofs through the relative
tests, evaluation of a represented shape, the unit of reflection, and
the smallness test for the countable product.

**Downstream use.** The client instantiates all three rules with the
small classifier. It checks both directions of cube detection over an
arbitrary ordinary parameter and uses the countable product of cube
tests as one input to the morphism of proofs.

## The full dependent sum for the tiny adjunction

**Experiment.** We allowed both the representing code and the
counit to vary. Its transpose provides coordinates on the entire
space of candidates. The local Yoneda condition in
[SpecLocal](../../formalization/TriangulatedModel/TriangulatedModel/SpecLocal.lean)
is preserved by exponentials and by flat. This makes it possible to
verify the universal action after specializing to the chosen candidate.
The dependent product over the remaining flat code only requires a
rowwise fibration of arguments.

**Integration.** The sum uses the actual generic small displays and
the replaced flat function types. We checked its two candidate
projections and the acyclic introduction after base change. The
outer annotated product uses the same abstraction and application
as the split model. Dependency tests follow the closed term through
the special choice, dependent product and equivalence computation.

**Downstream use.** The one-interval client invokes the closed term,
checks the section equation for the replaced sum, applies the term
to a variable under the flat lock, and reindexes that application
along a map of arbitrary contexts.

## Simpliciality over an arbitrary base

**Experiment.** A comparison now records the map to the base on
the entire context and a value on its comparable region. A graph
factorization proves homotopy invariance for this test. In the
finite subdivision, a lift on the first piece prescribes the value
on the intersection for the second piece. The pilot then moved
the comparison into the slice and tested all vertical parameters.

**Integration.** The dependent product uses the same internal
equivalence predicate as the universe. Its points are sections over
the original base. The audit checks both the path through finite
subdivision and the path from the slice comparison to the lifting
problems. The construction preserves the universe bound.

**Downstream use.** The client tests the relative criterion, obtains
contractibility for the reflected family and for a base change of a
simplicial family, and classifies the proof type of the universal
small display.

## Localization and dependent computation

**Experiment.** For a mono inverted up to homotopy on all chains
we first solved lifting problems against a right Kan extension and
its pullback. A retract argument gave the result against every local
fibration. The mixed pushout product then proved that the internal
comparison is a trivial fibration. Factoring an arbitrary unit and
joining equal projections through the trivial fibration produced
computation for the original unit.

**Integration.** Keeping the injective cofibrations, we constructed
a second weak factorization system via relative reflection. The
class of trivial fibrations is unchanged. The resulting explicit
model is right proper and its adjunction to Reedy simplicial spaces
satisfies the Quillen equivalence criterion. The audit follows the
factorization, derived equivalence and path witnesses separately.

**Downstream use.** A dependent motive comes with a term of the
internal simpliciality predicate. The client eliminates along the
original relative unit and checks the type of its computation path.
It also tests the strict comparison for a cofibrant unit, detects
equivalences between local displays, activates the localized model
in a section and invokes both derived equivalences.

## The split simplicial eliminator

**Experiment.** We let the witness of the internal predicate vary
over any parameter. Lifting in the slice after substitution amounts
to solving the original lifting problems with the base map factored
through that parameter. The resulting criterion identifies the
substituted witness with locality of the pulled display.

**Integration.** The split type constructors use the local universe
of the original display. For elimination we named the motive and
its witness together and used a dependent product to add a branch.
The generic solution includes its path, a term of the split identity
type. Both are instantiated by the same name. The audit checks that
substitution follows from the uniqueness of this name.

**Downstream use.** The client eliminates with an arbitrary motive,
checks the exact type of its computation witness, and substitutes
both terms. It also forms a small code of the simpliciality predicate
of the reflection and tests the proof display over any base change.

## The simplicial universe as a split sum

**Experiment.** We compared the two predicates on the universal
family by retaining both witnesses. Each projection is a trivial
fibration. This transports simpliciality to the interval presentation.
The second stage used the actual split sum with a decoded variable.
Its comprehension is a pullback of the new classifier.

**Integration.** The split classifier is natural in the base.
Decoding the reflected code recovers the relative reflection square.
The audit tests the passage through the split projections, the two
trivial fibrations and the image of the universal family.

**Downstream use.** A client takes a split universe element in an
arbitrary context, changes the context and compares the decoded
family. It extracts a proof of simpliciality after reflection and
uses the classification equivalence for arbitrary displays. Additional
examples invoke identity and dependent product closure.

## The span and its gluing path

**Experiment.** The raw double mapping cylinder need not be a
fibration. We instead checked sharpness of each attachment. The
second attaching map stays mono because the unused endpoint can
be detected by a cellwise map to the optional elements of its
source. A separate proof bounds every fiber using joint surjectivity.

**Integration.** The sharp replacement lemma uses small local models
and the ambient embedding. Its comparison is stable under all base
changes by factoring the parameter map. The audit checks these inputs
and the computation of both ends of the gluing path.

**Downstream use.** A client instantiates the construction on an
arbitrary span of coded displays and obtains a classified replacement.
A second client checks that the glue is a section of the identity
display and has the actual cylinder as its uncurried value.

## Dependent restriction

**Experiment.** We used the pullback adjunction to express an
extension problem as a square on the union of a parameter boundary
and the restricted domain. The sharp replacement theorem makes both
relevant edges trivial cofibrations. This gives extension relative
to every parameter boundary.

**Integration.** The raw dependent product represents a pair of
dependent branches and an interval map lifting the actual glue.
Both directions of the identification use the two pushouts after
change of base. The audit verifies these dependencies, including
preservation of the endpoints, and the use of the internal
equivalence criterion.

**Downstream use.** An external client specifies two branches and
a geometric lift on their overlap. It recovers a section and checks
its three restrictions as equations. It also obtains the internal
equivalence witness for the map of section objects.

## From lifts to equality after transport

**Experiment.** We kept the terminal value as a variable. The
geometric lift and the path inside the target fiber then both
reduce to extension along an interval vertex. This comparison was
checked with arbitrary nonconstant base and motive.

**Integration.** The path induction extension at reflexivity gives
an actual map of fibrant displays over both endpoints. It is a weak
equivalence by cancellation against the projections with a free
endpoint. We checked the identity display over each fixed choice of
parameters and audited the two extension arguments.

**Downstream use.** A client compares the two displays after any
change of base. For an actual section the induced action computes
to the constant path at reflexivity. The client also checks
fibrancy of the equality type after transport.

## Restriction to equality after transport

**Experiment.** We first proved that dependent products preserve
trivial fibrations and then weak equivalences between fibrant
motives using a factorization of the graph. A separate calculation
presented the context of the two branch values as a parameter for
the third product. We checked the evaluation and transport formulas
after changing this parameter.

**Integration.** The two geometric presentations agree naturally
and hence represent isomorphic objects. Postcomposition along the
dependent action preserves both branches. The audit checks that the
equivalence proof uses the geometric restriction, the natural
isomorphism, and the comparison of path displays after transport.

**Downstream use.** For any span of fibrant families and any
fibrant motive the client obtains an internal equivalence and
contractibility of its witnesses after substitution. It verifies
that the joint is the chosen action applied to the section evaluated
along the original cylinder.

## A single code on the context of spans

**Experiment.** We kept one chosen replacement and compared it
with the changed double cylinder. The underlying comparison is an
isomorphism by the two universal properties of the geometric triple.
We checked its formulas on each piece. The size argument uses
the closures for sums, products, identity displays and internal
equivalence witnesses.

**Integration.** The source pullback of two arrow universes names
the span. The universal motive is indexed by the actual dependent
function space into the universe. The restriction equivalence over
this context abstracts to a simultaneous term, with a computation
formula on the generic parameter. We checked the dependency on
the calculation for the two arrow codes and the relative lifting
property at the motive parameter.

**Downstream use.** A client classifies an arbitrary small span,
pulls back the generic pushout code, and obtains its gluing term,
the term for all motives at the chosen glue and contractibility
of the witness family. It also checks classification of small
motives after arbitrary further substitution.

## Gluing as a variable and the split pushout term

**Experiment.** We generalized the data construction from an
injective replacement to any cylinder map into a fibrant display.
The changed definitions were checked through their downstream
consumers. For any gluing path, both injections are the original
ones and the interval map recovers the variable path. The comparison
becomes acyclic after substitutions through the selected path.

**Integration.** The internal equivalence witness is required only
over the selected gluing parameter. We proved it by relative lifting
and then formed the dependent sum over all paths. A separate check
shows that the witness fiber at the distinguished parameter is
contractible. The split implementation uses the existing pair,
function and application operations.

**Downstream use.** Clients form the whole dependent sum, pull back
the product to the chosen path, apply the split operation to a
span in an arbitrary context and specialize both components.
The substitution check for the operation uses the model's lambda
substitution theorem. The five inputs are packaged as a span.

## Five split products for the pushout signature

**Experiment.** The encoding of a split function uses the body
at the newest variable. Its typed inverse evaluates an arrow code
and abstracts the result. The two composites are identities, and
pulling back the function before encoding agrees with pulling back
its code.

**Integration.** The function comparison is cartesian. Applied
twice, it gives an inverse to the map from the five-variable
telescope to the grouped span context together with the original
context. This validates the five actual split abstractions.

**Downstream use.** The independent examples recover the result on
an arbitrary span and compare it with the grouped implementation.
One test applies a further substitution to the evaluated term.
The calculations use the same generic package throughout.

## Coded injections and the full gluing comparison

**Experiment.** Two independent tests used actual cubical
diagrams. First, a path in the classified family with fixed base
lifts uniquely to the presented family. Second, a pair of
cartesian display maps induces a cartesian map of products.
The proofs calculate on cylinders and on dependent evaluation.

**Integration.** The application equations for the split left
and right functions identify the endpoints. The two comparison
theorems then give the pullback square for the entire gluing
display, including arbitrary parameters.

**Downstream use.** A client type-checks the code, both injections
and the split function of equalities. It computes the cylinder
of that function on the common domain and compares it with the
chosen universal pushout.

## Gluing and motive variables as named split functions

**Experiment.** The generic motive space maps to a split function
display over the classified pushout. The comparison is cartesian
and the evaluation square computes the universe code.

**Integration.** Replacing both variables gives an isomorphism
of contexts, also over the chosen path. The previous internal
proof of invertibility pulls back along this isomorphism. The
resulting operation takes five arguments in the source order.

**Downstream use.** Clients check both isomorphisms and the
witness for the particular restriction and motive. The two
component tests substitute an arbitrary span and an independent
ambient context map.

## Open syntax for the pushout primitive

**Experiment.** The actual body of the source type was retained.
An independent type derivation under arbitrary open arguments
tested the five de Bruijn substitutions. The interpretation
classified both input functions from their terms and computed
how their names change under a cubical context map.

**Integration.** The extended Russell graph gained constructors
for formation, injections, the constant and application. During
the combined build the two injection names shadowed interval
coordinates. Renaming the rules to `pushLeft` and `pushRight`
keeps the previous interval proof unchanged.

**Downstream use.** The ordinary projections produce elaborated
terms of the original source types. The client also checks a raw
typing judgment by forgetting the elaboration. Other examples
verify the weakened primitive and the proof component under an
arbitrary further substitution.

## Extraction, modal action and Axiom 3

**Experiment.** Extraction uses the actual counit on the raw
image. The action on functions uses the lifting construction for
marked contexts. Both computations are exact at introduced terms.
The test for the path comparison checks the split lambda at
reflexivity and proves its substitution equation.

**Integration.** The graph uses the flat-to-plain key for variables
read after leaving the lock. Both sides of the three raw conversions
receive identical semantic values. The flat identity witness uses
the same function as the proof comparing the two path displays.

**Downstream use.** The examples recover a source judgment together
with contractibility of the witnesses, test extraction, and compute
the action of a small boxed function. The function representing the
path comparison is tested against a further context substitution.

## Axiom 8 and the choice of modal lift

**Experiment.** A map selected by the modal rule can depend on
the chosen replacement. Recovering its value at the counit and
reindexing it gave equality with the original split function at
any name. This permits the geometric argument to apply to the
choice made by `mapFlat` itself.

**Integration.** The comparison uses the two universal flat names.
The representing display descends from the first name by itself.
The proofs of the lock cancellation and the weakened counit are
separate from the weak equivalence argument. The latter passes
through the actual pointwise transpose.

**Downstream use.** Tests compare the two open function spaces
by isomorphisms of comprehensions, reindex the counit and the
flat action, and check weak equivalence and contractibility for
the same instantiated action.

## Two type variables and the tiny axiom

**Experiment.** The ordinary arrow elaborates in the locked
frame using the two displayed function spaces. Applying the
ordinary rule for `mapFlat` to it gave the correct comparison
on the chosen small boxes.

**Integration.** The Russell graph adds the names of the
representative and the counit, the ordinary composite under the
lock, the type of equivalence witnesses and its proof. Forgetting
the graph uses the source derivations of `ordinaryAction` and
`axiom8Typed`.

**Downstream use.** The client introduces two independent
flat type variables above an arbitrary frame, verifies the older
variable's counit, and recovers the typing of `tiny` together
with contractibility in this open context.

## Action on paths and beta expansion

**Experiment.** A calculation with the two endpoint projections
was compared with the existing based induction term. The latter
already computes at reflexivity, so the new theorem proves the
missing substitution property for its moving endpoint.

**Integration.** The computation for `ap` uses that same based
induction term. The graph can also reuse a term after checking
the new type against its current family. The beta expansion
case proves that check using application to the identity lambda.

**Downstream use.** A client changes base in the path action of
an arbitrary function. It also obtains both a conversion and
the corresponding raw judgment at reflexivity, and changes
a path type by expanding its endpoints and converting back.

## Dependent binary coproducts

**Experiment.** The two summands meet over the initial diagram.
The tests first merged variable partial sections over this pushout
and extended them relatively across a small replacement. The
test with arbitrary candidate injections required an extension
result at a specified parameter.

**Integration.** The theorem for this parameter uses both
injection variables. Substitution of the chosen pair produces a
stable acyclic comparison and yields the internal equivalence
witness. The dependent pair of constructors and its proof over
all small motives use the original split operations.

**Downstream use.** The client checks the relative result for an
arbitrary large motive, the two projection equations, a base change
of the first injection and the application of the packaged proof
to an arbitrary small motive.

## Binary sum syntax

**Experiment.** The probes abstracted over two universe names,
opened both binders, and projected the two injections and
the proof. Separate comparison lemmas checked evaluation at
an argument when passing from the projected slice maps to
split functions between decoded universe names.

**Integration.** The Russell graph uses the level zero source
signature. It derives both injection projections by ordinary
pair elimination. After the change of function presentation
the existing application rule handles their inputs. Both
evaluation diagrams commute with the output coding map.

**Downstream use.** The clients obtain both injection judgments
for arbitrary elaborated arguments, read out the final projection
with both substitutions in its source type, and reindex its value
along an arbitrary map.

## Propositional truncation

**Experiment.** The trial first identified why a pointwise image
works. Its rowwise Kan lifting uses the image of one face of
each horn. Monicity makes row lifts compatible. A second test
descended triviality of an injective fibration from a cover by
lifting each representable simplex separately.

**Integration.** The dependent mere proposition condition uses
the model's identity objects and dependent products. For an
arbitrary epimorphism, a section on its domain gives local
centers. The lemma on covers turns both appropriate section
projections into trivial fibrations and proves that restriction
is a weak equivalence. The implication and the two dependent
pairs were checked under open parameters.

**Downstream use.** Clients inspect the image factorization
and the equivalence under a supplied hypothesis on a motive.
They also project and evaluate the implication from the split
package at an arbitrary proof of that hypothesis.

## Truncation syntax and level zero constants

**Experiment.** The generic support was classified, then pulled
back to an open name. Tests compared applying its coded unit
with evaluating the projection on the specific element of
the input. Both computations followed the actual coding map.

**Integration.** The raw signature reduces to the domain and
dependent pairs used by ordinary application and projection.
The three projections are elaborated. The same graph now has
an explicit case analysis giving a value at every level zero
basic constant, including all three dependent pairs.

**Downstream use.** The clients read the source judgments for
a named element of a truncation and for both laws, reindex the
evidence at substitution, and use the constant theorem without
choosing a constructor.

## Transport of terms and the iterated truncation

**Experiment.** The two transports have inverse laws and the
inverse commutes with substitution. A separate probe related
local propositionality to invertibility of the unit, using the
actual path and contractibility displays.

**Integration.** Both graph rules require an elaborated small
family at the same source expression as the term. Applying
an introduction after transport now works for ordinary open
terms. Evaluation of the decoded truncation unit agrees with
the image map followed by the presentation isomorphism.

**Downstream use.** The client uses inverse transport in both
directions of a typing equivalence. It combines the point of
the unit type, a sum injection, and truncation in an arbitrary
frame, then checks idempotence on the decoded comprehension
and contractibility of the proof display.

## Resolving modal images of classified types

**Experiment.** The pullback defining a universe name survives
each right adjoint. Its transpose compares annotated contexts
and identifies their newest variables. The argument never
requires a flat image to be injectively fibrant.

**Integration.** For unrelated choices of resolutions we lift
the coding square before substitution. The resulting comparison
commutes with introduction, and hence is a weak equivalence.
The bounded factorization reuses a single resolution on the
universe. This yields an isomorphism by pasting pullbacks.

**Downstream use.** The flat case compares substitution on raw
extensions. The other clients trace a section introduced into a
resolved box across both comparisons to the section of the
decoded boxed family.

## Flat idempotence and annotated variables

**Experiment.** The colimit key is epic. Each shape maps to
every other by a constant monotone map. Combining this with
uniqueness of transformations compares the strict lock with
the left adjoint, even in a previously locked world.

**Integration.** Introduction and binding use the ordinary
transpose after changing the domain by the comparison. The
new variable satisfies both projection equations. The same
extension on a local display interprets ordinary elimination
of a flat type at every substitution.

**Downstream use.** Clients check a double lock on a
substitution, extraction after binding, and computation of the
substituted eliminator with its original chosen branch.

## Nested flat elimination

**Experiment.** The key on the locked context is the identity.
Its naturality compares the consecutive transposes of a name.
The two presentations of the source of the locked branch
are then isomorphic.

**Integration.** A single choice of extension for the local
display yields the locked eliminator. A separate check of the
transpose gives strict reindexing for functions and lambda terms
on flat variables.

**Downstream use.** One client compares the two computations
on a branch obtained as a function body and by restricting the
locked eliminator. Another transports the inclusion of a raw
annotation across both universe comparisons.

## The id/flat syntax on cubical families

**Experiment.** The total evaluator computes the unique result
of a graph on well-sorted operations. The source is the same
`ModalSTT.Syntax` used for the Reedy interpretation. The
cubical model requires explicit proofs of category unit and
associativity laws inside dependent substitutions.

**Integration.** Each constructor of `Derives` is checked
against the same graph. The induction theorem takes a model of
the declared atomic facts and no further semantic hypotheses.
Both flat eliminators, both abstractions, and based J compute
using the existing dependent operations.

**Downstream use.** A client specializes the general soundness
theorem to a composite raw substitution and compares evaluation
with the graph of a boxed term. The declaration audit traces
this result through binding, elimination, and the ordinary and
annotated function laws.

## Evaluating the derived counit

**Experiment.** When the input is an annotated variable, the
newest-variable calculation and the transpose at the key give
the concrete counit. The name of the motive agrees by
naturality of the key.

**Integration.** Evaluate the derived raw expression and
compare the ordinary empty-context comprehension with the
flat model. The comparison uses an actual isomorphism before
the chosen injective replacement and the introduction after it.

**Downstream use.** The clients transport a derivation through
a signature substitution and recover the internal interval
test directly for the section evaluating the raw counit.

## Comparing two evaluations of flat elimination

**Experiment.** Dependent elimination from the small box gives
a comparison to the unrestricted resolution on the whole
context. Both inclusions use the same annotated input, so the
comparison is a weak equivalence.

**Integration.** Restrict the two counits to this input. The
classifier counit and the derived explicit term both compute
there. Extend reflexivity using the same dependent recursor.
The resulting path can be evaluated at a small boxed section.

**Downstream use.** Starting from a Russell elaboration, the
client obtains the ordinary source judgment for `out`, the
other evaluation on the resolved context and a path in the
dependent identity display joining the two outputs.

## The flat test on an open arrow

**Experiment.** The branch applies the input term to the
fresh flat variable by an ordinary pairing substitution.
Elimination yields a derived term and a source computation
rule without adding a new primitive.

**Integration.** Assign two arbitrary fibrant diagrams and a
map to the three atoms. Evaluation commutes with the two
introduction maps. The internal isEquiv display on the
evaluated arrow therefore detects a weak equivalence of the
point simplicial sets. The same assignment supports the
discreteness test.

**Downstream use.** Check soundness of the concrete assignment,
detection by iterated powers, preservation of the simplex
tests by the unit, and extension on a split display at the
next universe. The result concerns semantic sections, with
no assumed return map to closed syntax.

## From vertex lifts to a section

**Experiment.** A Kan fibration surjective on vertices is
surjective on higher simplices by lifting against simplex faces.
A retract argument supplies the remaining horizontal shapes.

**Integration.** For a proposition-valued display, the cover
now makes the projection a trivial fibration. This gives all
the actual evaluated tests. The converse follows by applying a
section to any cube vertex.

**Downstream use.** A client extends prescribed values over
a subobject using only the independent cube lifts and the
internal propositionality witness.

## Stage 50. A uniform witness for the unary comparison

**Experiment.** In the slice over an arbitrary parameter,
transpose projection to the constant-function map. Show that
it is an isomorphism when the source of the functions is
contractible by a strict inverse. Apply this to the pair of
Phoa bounds using its section and the monic identity display.

**Integration.** `UnarySite` uses the actual sum of names of
small types with simpliciality evidence. `UnaryWitness` applies
the evaluated powers tests to the decoded predicate over the
whole site. The resulting dependent term can also extend a
fixed partial section. This is a cubical comparison with the
unary construction, with no reflection of semantic truth to
syntactic derivability.

**Downstream use.** The independent client computes the
application of the code-valued lambda, checks the type of the
uniform witness, and prescribes arbitrary boundary values
over a monomorphism. Dependency checks follow the construction
to the Phoa bounds, the slice exponential, classification,
evaluated modal tests and extension.

## Stage 51. The universal unary argument and two applications

**Experiment.** Work at the terminal context and classify
the predicate once. Project all three coordinates after a
change of parameters. Pull back the selected A6 section and
check that quotation gives the same value after substitution.

**Integration.** Compare the split function type with the
slice exponential. The comparison of evaluation maps
transports the adjunction counit equation to the split
lambda. Repeating the calculation at an arbitrary new
parameter allows values that do not descend to the original
site. The map whose action is computed is the very map
whose weak equivalence the decoded witness detects.

**Downstream use.** Apply the theorem to a packed input and
the canonical Phoa bounds over an arbitrary context. Check
strict naturality of the selected section as well as the
result of both applications. No hypothesis of syntactic
completeness enters this calculation.

## Stage 52. The point of the fresh flat cube

**Experiment.** Use the adjunction for iterated cylinders
to identify a test in ordinary coordinates with a strict
lifting problem for the annotated variable. Test the
surjectivity of restriction from the resolved box for each
fixed lift, using the fibration of the interval power.

**Integration.** Derive internal propositionality of
invertibility evidence from its local contraction property.
The generic comparison display satisfies this criterion.
Give the test point a value by applying the Phoa comparison
after evaluation, and form a dependent term by descent.
Propositionality is needed for passing from lifts to
detection. Extending a chosen lift over the resolution uses
the weaker fibration condition alone.

**Downstream use.** The client prescribes a raw lift,
extends a partial section under the point tests and forms
both the test witness and the descended term for the unary
comparison. Checks follow the proof through actual modal
evaluation, the cylinder adjunction and the calculation of
propositionality. This remains a semantic verification of
the flat-variable calculation.

## Stage 53. The descending simplex tests the unit

**Experiment.** Split a rank in the finite chain into its
first bit and remaining rank. Prove the inverse and order
laws and keep a varying upper bound in the induction.
This allows the recursive tail to depend on the first
coordinate.

**Integration.** Interpret the actual expression used for
clipping. Prove existence and uniqueness of a section for a
given bounded rank over an arbitrary parameter map. The
resulting pullback square identifies the domain of the
mapping test. Compare again after classifying the family and
decoding its name.

**Downstream use.** The client checks the joint theorem
on all dimensions using the closed name. Dependency checks
trace the argument through finite ranks, the pullback,
universe decoding and the evaluation of the flat box.
These comparisons establish the semantic test without any
assumption that model terms can be quoted into raw syntax.
