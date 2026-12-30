# Typed modal experiments

The libraries tested here are maintained in [ModalSTT](../../formalization/ModalSTT).
The pilot used a persistent Lean elaborator with the repository's CoreComparison
and Multimodal imports. The production files have independent Lake builds.

## 1. Lock, key, and variables

The old semantic derivation type allowed an arbitrary section as a parameter.
It could not distinguish a legal declaration from an illegal occurrence. The
new test starts with raw trees, including all arities and explicit substitutions,
and a presentation by judgments. Substituting for a declaration acts on the
entire tree. It leaves the projections that implement the two sorts of bound
variables intact. The test of this choice is the uniform instantiation theorem
for *every* derivation, including the dependent equality rules.

The quotient Q realizes a lock on an ordinary context. A second quotient
would be isomorphic to the first without being definitionally identical.
We keep a flag in the semantic context and compare the two choices by
join and the key. This makes repeated locks strictly idempotent. The
variable in an annotated extension lives only after locking. Its section
is obtained by descent. The two inverse operations give beta and eta
for substitution even though arbitrary variables cannot cross the lock.

The domain in a modal dependent product is an unresolved flat display.
We generalized Frobenius to a degreewise fibration on this side, keeping
the full Reedy condition on the codomain. In particular we can form the
product without adding a false Reedy fibrancy hypothesis on this domain.
We kept explicit substitutions for the next stage so the difference
between an annotation and the resolved type remains visible.

## 2. Derivations and the counit

The semantics of a context extension must retain its presentation. The
unresolved annotated domain gives the correct variable. A chosen relative
fibrant replacement gives the modal type. We used the introducer at both
outer annotations, with elimination in a contextual motive. This gives
judgmental beta on the entire branch. The rule `boxAt` checks introduction
on actual arguments. Path induction uses the existing split choice at
the display, with a based-path context and arbitrary instantiation by an
endpoint and a path. Its equation under substitution is a rule checked
against that same choice of filler.

The counterexample to a tempting shortcut is the variable used by
`Derives.extract`. Pulling the fresh variable along the key gives a family
whose name involves a locked projection. The desired type uses the
unlocked projection followed by the key. They agree by key naturality.
This is an actual type conversion in the derivation. The resulting
semantic comparison first computes restriction to the whole annotated
context and only then specializes the parameter to an arbitrary Reedy
fibrant object. Thus the core comparison applies to the evaluated term,
without selecting an unrelated filler.

The ordinary operations agree with the split families, section operations
and based J of ReedyModel. No translation of every Foundation rule into
this fragment is claimed. The next step keeps code types in a separate
signature so ordinary and space codes can have different closure properties.

## 3. Universes and directed parametricity

The experiments use a Tarski presentation with raw U, S, their display
families and the inclusion. Both universes live in the ambient level u+1.
A type classified at u comes with a small presentation, even if its total
space lies in u+1. This permits classification over a large context and
does not put U or S inside itself. The two decoding presentations of a
space are compared on sections and substitution. Their display data
need not coincide by judgmental equality.

**A change after the first test.** A direct comparison at the level of
slots for the raw universe did not yet give the comparison for the
split display of El. We passed through the two classification squares
and their equivalences on relative extension problems. Now a decoded
ordinary name factors uniquely through S exactly when its projection is
left. The tests of [varying witnesses](../SpaceFamilies/) preserve
prescribed proof data on simplicial boundaries. A unique refinement of
a fixed name and a contractible collection of witnesses are different
results.

**Directed univalence.** The endpoint-indexed equivalence predicate
uses the identity displays selected for based J. Applying the fiber
criterion to the actual arrow-to-function term identifies this
predicate with a weak equivalence of total spaces. The existing
two-sided inverse for directed transport discharges that condition.
This argument does not use arbitrary dependent product closure for S.

**Parametricity.** A naturality square for a varying endomorphism k
is a visible signature extension in the syntax. Its realization is
proved for arbitrary k by lifting the line classifying k and comparing
its two outputs. This uses just the realization and uniqueness of
lifts part of the geometry. The derived program applies the square to
the constant endomorphism at the first point. The original pointwise
test did not give equality in the function type yet. A comparison of
path presentations in both directions and two applications of
abstraction to vertical homotopies close that gap. The last two steps
are in the split semantics. The syntax has no primitive directed
univalence or function extensionality rule.

**Discreteness.** For the actual counit of a fibrant parameter over
the locked terminal context the interval test and RS discreteness
follow from [FlatCriterion](../../formalization/FlatCriterion/).
The first test covered the absolute instance. The relative argument
below removes that restriction on the interpretation of Axiom 6.

## Second review of the binders and parameters

The [two-binder pilot](../BasedContext/) verifies the comparison of
contextual J with a motive over a telescope. Reindexing the motive along
the inverse uses explicit new premises. All models extend, even when the
image of the section and the name of the given display agree only by an
equation. This distinguishes an interpretation theorem from a syntactic
conservativity theorem.

We also found two quantifier issues in the first universe test.

1. The map k was a parameter of the square. The final signature includes
   its actual typing declaration, and specializing to a constant gives a
   typed interpretation of signatures. This tests the side conditions
   even for k depending on the code and first point.
2. A proof at each global section f need not define an internal function
   of f. The line and lift arguments now work with a parameter P, keeping
   P fixed along each chosen line. At the generic element of the type of
   operations, abstraction gives an internal contraction to the identity
   in the split semantics. No choice of paths indexed just by global
   sections is used.

## Third review. From individual points to a dependent family

A family T over a locked context is read through the key. At a point
we can pull back the original replacement of the generic display.
This suffices to compare the actual counit with the RS discreteness
predicate. It does not by itself turn local comparisons into a map of
internal types.

The next test used the full, arbitrary context G. In each horizontal
degree n the annotated domain is the pullback of the initial vertex
of the total family along Gₙ → G₀. This identifies the comparison
before replacement with a section of the test for a left fibration.
Two-out-of-three applies because the whole composite is invertible.
The [relative calculation](../../formalization/ModalUniverses/ModalUniverses/Relative.lean)
uses the actual HCFP weighted limits in this comparison.

The remaining issue was the quantifier over base arrows. The exponent
in Axiom 6 runs over constant base lines. In the left fibration test
the line in G is arbitrary. Its image under the key is constant. We
changed the base of a partial lift in (A.29), keeping the coordinate in
the generic display fixed, then restored its original base. This gives
the equivalence of the two lifting tests.

Finally we tested substitution **on both predicates**. The display of
lines is built at the generic display of T. Its pullback to the current
name is isomorphic to the object of vertical lines constructed after
reindexing. The isomorphism carries the constant section to the constant
section. Both implications can now be constructed internally in the
split semantics, using the generic witness of the premise. There is
no assumption that G is Reedy fibrant or has enough global points.

Two further tests strengthened the result. First, we asked whether the
functions just constructed preserve the spaces of proofs. Local
propositionality makes a predicate contractible where it has a witness.
Pull each predicate back to the other one's generic witness. This makes
both product projections trivial fibrations and proves internal isEquiv
for the two maps, even when neither predicate has a global section.

Second, we tested where a refined space code lives. The left fibration
criterion gives a refinement over the context that read the code. Every
element in the lock has a representative in the original context in the
same bidegree, by degeneracy of a vertex. The inclusion of space codes
is monic, so using any such representative gives the same refined name
and respects restrictions. The result also works after a substitution,
with the refined name living over the substituted lock.

## Reproduce

The final sources are in [ModalSTT](../../formalization/ModalSTT/) and
[ModalUniverses](../../formalization/ModalUniverses/). From the latter
directory run `lake build`, `lake env lean Checks.lean`, and
`lake env lean ../../experiments/ModalSTT/Examples.lean`. The examples use
the public imports. They exercise the raw counit under signature
instantiation, the interval test, equality of polymorphic operations,
the unique refinement of a fixed ordinary name, the equivalence of
predicates at a dependent family and directed univalence after refinement.

## Directed extension, review 1. What counts as a line?

A point of S in Γ can be presented by a substitution Γ → (·, S).
Using this presentation also admits the generic projection directly.
For a map A → B, reindex its body along a graph and derive the type
conversion by the substitution laws. The first comparison exposed
two total objects, one for the ordinary name after inclusion and one
for the split family of points. `Reading.output` proves agreement
on application, including for unequal endpoints.

The interval occupies slots 8–10 in the extended signature. We tested
both faces on the same cylinder, including the size lift into the
ambient level. A line may bind an interval variable or classify a map.
`Reading.boundary` checks both constructions. The relative theorem for
the predicate rules realizes directed univalence and both directions
of Axiom 6 by sections. It takes an interpretation of the signature
and the fixed code and interval data. The inverse used by `glue` is
the chosen geometric construction. No strict equation about its
behavior on changing the parameter is imposed.

## Directed extension, review 2. Which proof needs naturality?

The two endpoints of the first lift are t_A(x) and t_B(k x).
The second lift starts at t_A(x) and ends at k(t_A(x)).
Their comparison gives an ordinary path. The proof works with any
term in the context of the generic pointed space, including bodies
of polymorphic functions. The test with two successive applications
below checks that pointwise mapping of a lift can be iterated.

We separated the formation judgment on raw expressions from
`Proves`, a judgment of inhabitation. This avoids treating equality
of endpoints as definitional equality. It also leaves ordinary
abstraction, conversion and pullback available on a proof. We
added the ordinary interval introduction case when reviewing the
rules, so lift comparison is independent of the origin of the line.
`Reading.transfer` interprets every rule, including abstraction of
paths, in the same path display as based induction. It produces
existence of a section. The extension does not implement proof
normalization or an evaluator for new raw proof constructors.

## Directed extension, review 3. Removing the square slot

Both endomorphisms in the constant-map argument compute to the
first point when applied to a suitable input. In particular the
second is applied to the specialization of the operation at the
generic point. The general constant computation applies there
without a new hypothesis. Function extensionality followed by the
two ordinary η equations proves equality in the polymorphic type.
The model of this signature sends slots 6 and 7 to the invalid
value. The dependency audit also rules out the old parametricity
theorems on this proof path.

Testing only the constant case could mask an accidental identification
of the source and target. A second interpretation therefore assigns
a context, two independent names, a point and a map to a generic
test signature. Evaluating its square yields both a split path and
a vertical deformation over the target name. The client inputs are
ordinary sections of the model. The old semantic result with a
parameter varying over all operations is a separate quantifier test.

## Checking the transport used by the comparison

The interpretive check has three parts. First, both faces place the
line in the fiber of the arrow display over the requested pair.
Then `Reading.function_eq` and `function_at` evaluate the actual term
of directed univalence on the classified argument. Its chosen section
is stable by substitution. Finally compare the chosen section with
the lift supplied for a map. The computation for an arbitrary argument
is a path in the target. It does not require the two lifts to coincide
strictly. The [structured tests](Structured.md) use the same application
comparison for points without raw names.

## Diagrams over a varying base

At the first review a global point of the source family proved too strong
for a transport square. The new variable belongs only to the initial
fiber over a generic edge. The DiagramLift and DiagramSound pilots passed
both for raw map labels and for arbitrary semantic dependent functions.

At the second review, comparing sets of terms lost the two homotopies.
DiagramSections and DiagramHom instead construct a levelwise equivalence
on representing objects. DiagramPower tests the exponential order against
actual lines in the exponential. DiagramTransfer rederives the equivalence
by interpreting both DU path constructors and checks application of the
resulting map against the universal lift. These six pilots were run with
`lean -j1` against ModalUniverses before migration. The examples below
use only the resulting public interface.

## Review of based transport and Yoneda

The initial candidate for the counit used a strict computation rule for
transport along the constant line. The lift supplied by the classifier
has a specified initial point but no such rule. BasedArrows constructs
the prefix operation by minimum on the actual horizontal interval.
DiagramYoneda compares the chosen lift with the constant one for beta,
and with the full section along the prefix for eta. Both comparisons
use the relative uniqueness lemma from the diagram experiment.

YonedaComparison changes the endpoints and the display explicitly before
transferring the result to HCFP. YonedaReading independently checks the
change of representation against the old RSTT evaluation. The square
commutes for every probe and remains so under restriction. All four
pilots passed before integration.

## Category codes in the Reedy interpretation

The CatModel pilot realizes the coherent nerve of the HCFP small
category universe as a closed type. Global sections give exactly small
quasicategories. CatMapping compares the actual flat counit for the
coherent nerve of the ordinary functor category with the core, the
enriched Hom and the right mapping space. This uses a change of size.
The test is still missing the comparison of the actual exponential
with this ordinary functor category. CatExponent therefore first proves
closure of the two finite Rezk tests under any exponential, by exchanging
its parameter with each test. All three pilots passed before migration.
The subsequent [category universe experiments](../CategoryUniverse/README.md)
test the actual exponential, the transposed witness display and the
internal classification of ordinary families.
