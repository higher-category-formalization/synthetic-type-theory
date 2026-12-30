# Modal universes and proof transfer

Import `ModalUniverses` for the combined results. Run `lake build`
and `lake env lean Checks.lean` in this directory. The latter inspects
both syntactic and semantic namespaces including private declarations.
It also traces proof dependencies for the raw program, the uniform
contraction, directed univalence, the two equivalences of witnesses
and the recovery of a space name after substitution.

## Deriving naturality

Use `RSTT.ModalSTT.Directed` for the syntax and
`RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel`
for the interpretation. For example, the following results take no
naturality argument.

| Input | Internal derivation | Result for ordinary Lean clients |
| --- | --- | --- |
| Two space codes, a map k and a point x | `Directed.naturality` | `Internal.square` in the split identity family and `Internal.natural` as a vertical deformation |
| Polymorphic endomorphism f | `Directed.pointwise` and `Directed.equality` | `Internal.pointwise f` and `Internal.equality f` |
| An indexed family of distinguished points | Preservation paths in `Directed.Proves` | `Structured.application` for a semantic operation on such families |

The [directed signature](ModalUniverses/Directed.lean) adds an interval
in slot 8 with endpoints in slots 9 and 10. A code in Γ is a substitution
into the context of a generic space. The fiber of a map's codomain is
weakened over its domain. Application uses a graph and the proof of
the resulting type conversion. [Principles](ModalUniverses/Principles.lean)
provides a predicate judgment with implications, directed univalence
at any pair of codes and the two directions of Axiom 6 for a locked type.
`Reading.principles` interprets proofs by sections in the Reedy model.

An interval binder with both face equations or a map k can supply a
line. [TransportLaw](ModalUniverses/TransportLaw.lean) compares the
actual arrow-to-function term on that line with the universal chosen
lift. `Reading.carry_pull` gives strict substitution for its action.
`Reading.beta` computes the action of the line classifying k up to
a path, even at a point with no syntactic name.

[LiftSyntax](ModalUniverses/LiftSyntax.lean) derives a path between
t(B,k x) and k(t(A,x)). Apply t throughout the lift of x, then
compare with the lift of t(A,x). The line and initial point agree.
`Proves` records inhabitation of an ordinary raw type. The rules
support reindexing, conversion, abstraction and function extensionality.
[Transfer](ModalUniverses/Transfer.lean) interprets every proof in
any environment satisfying the specified signature and realizing the
fixed universes and interval. The proof rules produce existence of
sections and give no normalization algorithm for new raw terms.

[InternalIdentity](ModalUniverses/InternalIdentity.lean) applies this
derivation to the constant map at the first point. Two applications
of function extensionality and η yield the identity of operations.
Slots 6 and 7 evaluate to the invalid value. The audit checks that
the old square assumption and semantic parametricity theorems are
absent from this proof. [ExternalSquare](ModalUniverses/ExternalSquare.lean)
uses a separate open signature for the heterogeneous case.

Run `lake env lean -j1 ../../experiments/ModalSTT/Examples.lean` and
`lake env lean -j1 ../../experiments/ModalSTT/Structures.lean` for
the [downstream examples](../../experiments/ModalSTT/). The
[structured application](../../experiments/ModalSTT/Structured.md)
covers constants preserved up to paths. Multiplication with equations
and coherence of its preservation require further work.

## Families of diagrams and Yoneda

For an arbitrary shape C and space diagrams F and G, work in
`World.CodesModel.Diagrams`. [DiagramLift](ModalUniverses/DiagramLift.lean)
uses a source element over a generic edge. Applying the given field to
the whole lift gives a second lift in G. The raw derivation
`RSTT.ModalSTT.Directed.Diagram.natural` compares these two lifts.
[DiagramSound](ModalUniverses/DiagramSound.lean) interprets it with both
semantic fields and open typed labels. All parameters restrict by the
same chosen action.

* [DiagramPower](ModalUniverses/DiagramPower.lean) identifies arrows
  in the exponential with sections satisfying both endpoint equations.
  [DiagramHom](ModalUniverses/DiagramHom.lean) identifies the target
  with dependent functions on W × C for every W. A family of external
  maps indexed only by vertices does not supply such a term.
* [DiagramTransfer](ModalUniverses/DiagramTransfer.lean) proves
  `Internal.transfer` by interpreting the two path proofs under the
  binder. `Internal.compute_transport` identifies evaluation with the
  chosen transport. The two vertical homotopies also appear explicitly
  in `left` and `right`.
* [DiagramYoneda](ModalUniverses/DiagramYoneda.lean) uses a moving
  prefix of a based arrow for η and a stationary lift for β.
  [YonedaReading](ModalUniverses/YonedaReading.lean) compares the map
  with the raw RSTT evaluation. For a complete Segal base,
  [YonedaComparison](ModalUniverses/YonedaComparison.lean) proves
  `Yoneda.native` for HCFP's `covariantYonedaEvaluation` at any vertex.

## The category universe

[CatModel](ModalUniverses/CatModel.lean) constructs the closed Rezk
type of small categories. [CatMapping](ModalUniverses/CatMapping.lean)
computes its mapping spaces and [CatExponent](ModalUniverses/CatExponent.lean)
proves closure under powers. The [CategoryUniverse](../CategoryUniverse/)
package assembles the displayed family, the directed univalence
equivalence in the model, small ordinary codes and the comparison with
marked unstraightening. It compiles these sources against its own pins.

## Judgments and computation

- [Tarski](ModalUniverses/Tarski.lean) adds an explicit signature to
  [ModalSTT](../ModalSTT/). Slots 0 to 4 give U, S, ordinary decoding,
  pointed spaces and the inclusion. The code variable is an ordinary
  variable. `Derives.decode_pull` proves substitution for decoding.
- [Naturality](ModalUniverses/Naturality.lean) takes an operation in
  slot 5. Slot 6 witnesses its naturality square for a map k that can
  depend on the code and first point. `Universe.lemma72` specializes
  the square to a constant and constructs the pointwise term.
  [WellFormed](ModalUniverses/WellFormed.lean) checks the presuppositions
  of the square, including the dependent substitutions in its endpoints.

## Concrete Reedy interpretation

Open `RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World.CodesModel`.
The following are ordinary Lean theorems. The level u of presentations is
separate from the level u+1 at which the two code types live.

| Result | What is checked |
| --- | --- |
| `models`, `every` | Every derivation using the universe declarations has a Reedy interpretation. |
| `classifiesU`, `classifiesS` | Classification of displays with small presentations by Reedy fibrations and left fibrations respectively. |
| `atU`, `atS`, `atInclusion` | Evaluation of actual raw applications, including in environments extended by further declarations. |
| `factor`, `decodeTerm_pull` | A fixed ordinary code has a unique space refinement exactly for a left display. The two presentations agree on sections naturally. |
| `directed_iff`, `directed_univalence`, `directed_at` | A witness to isEquiv of the endpoint-indexed transport map, using the same choice of paths as the modal calculus. |
| `natural`, `generic_square`, `specialized` | Realization of the naturality premise, first for arbitrary endomorphisms and then for the constant used by the proof. |
| `lemma72`, `equality` | Evaluation of the raw program gives a pointwise section. Two uses of `path_lam` yield equality in the identity type of operations. |

The [parametricity comparison](ModalUniverses/Parametricity.lean) uses
the generic pointed family. [Program](ModalUniverses/Program.lean)
proves equality for **every semantic section** of the polymorphic type.
No assumption that all such sections are denoted by closed syntax is
needed. This is the constant-endomorphism version of
[Gratzer, Weinberger and Buchholtz, Lemma 7.2](https://arxiv.org/pdf/2407.09146v2#page=32).

[Absolute](ModalUniverses/Absolute.lean) applies the criterion of
[FlatCriterion](../FlatCriterion/) to the interpretation of the raw
counit. `World.absolute` tests interval nullity,
`World.groupoid` tests the groupoidal complete Segal space condition
and `World.transfer_discrete` compares internal predicates. These
statements concern the absolute case of
[Axiom 6](https://arxiv.org/pdf/2407.09146v2#page=13).

See the [three experiment reviews](../../experiments/ModalSTT/README.md)
for scope, choices and remaining comparisons.

## Uniformity in the polymorphic operation

[Generic](ModalUniverses/Generic.lean) declares k in slot 7. The
signature is regular and admits substitution of the constant map for
k (`specializeTheory`). The Reedy interpretation satisfies the whole
signature for every dependent k (`typed_square`), including slot 6.

[Uniform](ModalUniverses/Uniform.lean) allows the operation to vary
over P. The lifted line keeps this parameter fixed. Taking P to be the
total object of operations and taking its generic element yields

- `Varying.lemma72`, a section of Π (f : Π (A : S), A → A), Id(f, id).
- `Varying.contractible`, a section of isContr (Π (A : S), A → A),
  with the polymorphic identity as center.

These are semantic sections in the split Reedy model. This argument
binds the operation itself. The directed derivation above treats f as
an arbitrary declaration and derives equality in the function type.
The earlier `Universe.lemma72` remains available as a separate test of
the explicit naturality premise.

## Interval detection in a dependent context

In `RSTT.Simplicial.DirectedUniverse.Modal.Resolved.World`, let
`G : World` and `T : Fam G.lock`. Write A for the family read at the
key, `T.pull G.unit`. The following predicates are split types over G.

- `AtPoint.criterion T` is isEquiv of the counit computed by
  `World.eval_extract`.
- `Detection.iNull A` is isEquiv of the constant line into the vertical
  lines of A. The interval runs in the fiber, keeping the base fixed.

`Detection.forward` and `Detection.backward` inhabit the two internal
implications of [Axiom 6](https://arxiv.org/pdf/2407.09146v2#page=13).
`Detection.detects` compares the predicates after **any** substitution.
The directed extension uses these two sections to interpret
`Shows.detect` and `Shows.recover` over the raw calculus.

1. [AtPoint](ModalUniverses/AtPoint.lean) reindexes the predicate and
   uses the actual counit restricted to a point. Its weak equivalence
   is equivalent to RS discreteness of that fiber. Over an arbitrary
   context, precomposition with introduction reduces the comparison to
   the map from the annotated extension, independently of a replacement.
2. [Relative](ModalUniverses/Relative.lean) identifies this map in
   horizontal degree n with a section of the relative initial vertex
   comparison, up to the isomorphisms for the two presentations.
   `Relative.left` identifies the criterion with the Reedy left fibration
   condition on A. This uses the locked name of T.
3. [Vertical](ModalUniverses/Vertical.lean) starts with the pullback of
   (A.29) to constant base arrows. Since the lock sends any base arrow to
   a constant line, each partial lift can be given a constant base,
   extended, and put back over its original base. This proves the
   converse at arbitrary lifting problems, including given boundary data.
4. [Detection](ModalUniverses/Detection.lean) compares the vertical
   lines of a pulled back family with the pullback of the vertical lines
   of the display. The isomorphism preserves the constant line. Apply
   the comparison at the generic element of each predicate and abstract
   to get the two functions. No uniform choice from pointwise witnesses
   is required.
5. [Witnesses](ModalUniverses/Witnesses.lean) upgrades these maps to
   internal equivalences. For two locally propositional families with
   maps in both directions, each projection from their product in the
   slice is a trivial fibration. The graph of either map is a section
   of one projection, and composing with the other gives the map back.
   `Detection.toLines_equiv` and `Detection.fromLines_equiv` apply this
   argument to the very fields abstracted in the two implications.

## Recovering a locked space code

Suppose T is decoded from an ordinary name a over the lock of G.
[Refinement](ModalUniverses/Refinement.lean) identifies two tests for
the existence of a unique space code refining a.

- `CodesModel.extract_iff_space` tests whether the counit is an equivalence.
- `CodesModel.null_iff_space` tests vertical lines after any substitution
  q from D to G. The resulting space code refines a along `freeze q`
  over **the lock of D**.

The key is surjective in each bidegree (`World.unit_surjective`).
The embedding of space codes is injective there, so a refinement
after reading the name descends and its restriction recovers the
given refinement exactly. Uniqueness holds with the ordinary name
fixed. The [examples](../../experiments/ModalSTT/Examples.lean) use
the recovered code as an endpoint for directed univalence.

## Space-valued diagrams

Within `World.CodesModel.Diagrams`, take F and G to be maps from an
arbitrary bisimplicial set C to the classifier of spaces.

* `naturality` takes an edge with parameters, a dependent map and an
  argument over the source. `internal` reads typed labels in a given
  model. Both interpret `RSTT.ModalSTT.Directed.Diagram.natural`.
* `Presentation.endpoints` identifies probes of `arrows F G` with
  fixed-endpoint lines of the exponential. `Presentation.dependent`
  identifies probes of `transformations F G` with terms over the
  extended context. Both comparisons commute with reindexing.
* `Internal.transfer` interprets the two DU path constructors to
  prove that `components F G` is a levelwise weak equivalence.
  `compute_transport` checks the resulting function on an arbitrary
  generalized argument against the lift in the universal family.

## Covariant elimination

For a space-valued diagram F over C and a point x, the object
`Diagrams.Yoneda.maps x F` represents sections over arrows out of x.
The inverse to evaluation transports the given value along the
universal arrow. `recover` uses the moving prefix of that arrow and
`restore` compares with the constant lift. These proofs use no Segal
hypothesis. `equivalence` gives the levelwise comparison.

`Diagrams.Yoneda.Reading.change` identifies the probes of the interpreted
RSTT product with the ones in this proof over a Reedy fibrant base.
`changes` and `agrees` verify reindexing and evaluation. For a complete
Segal space, `Diagrams.Yoneda.native` proves the weak equivalence of the
HCFP evaluation on the actual decoded family at any vertex.

## Small categories in the Reedy model

`World.Categories.category` interprets a closed type one universe above
the values of `El`. The comparison `named` identifies its global
sections with HCFP's small quasicategories. The predicates in `rezk`
and `rezk_decode` use the RSTT formation proof with the Reedy model.

`directed_weak` compares the actual flat modality applied to the nerve
of the ordinary functor quasicategory with the right mapping space.
`inclusion` records which functors it selects after the universe lift.
`Exponent.complete` proves that exponentiation by any simplicial space
preserves the complete Segal condition, via the two finite lifting tests.
The [category universe](../CategoryUniverse/README.md) compares the
flat of the actual exponential and classifies varying families. It
also supplies interpreted equivalence witnesses for the component
map and covariant Yoneda in [SpaceTransfer](../CategoryUniverse/CategoryUniverse/SpaceTransfer.lean).
