# A fibrant univalent classifier of small Reedy fibrations

The experiment constructs a semantic univalence witness in the split
Reedy model at every Lean universe level. The final value is
`RSTT.Simplicial.UniverseExtension.Maps.univalent.{u}` in
[Canonical.lean](../../formalization/SpaceClassifier/UniverseExtension/Canonical.lean). Its `ua` field is
a section of the internal equivalence predicate for the map from paths
of codes to equivalences of decoded families.

The proof discharges the geometric obligation in
[InternalUniverse](../InternalUniverse/README.md) using the bisimplicial
model and horn tests of [Reedy](../../formalization/SpaceClassifier/Classifier.lean). The new
modules use [the split interpretation of equivalences](../../formalization/ReedyModel/ReedyModel/Equivalence.lean).
No syntax is added to RSTT.

## Result at each Lean level

* `small_horn` extends a Reedy fibration with a level-`u` presentation over
  a generating horn to the whole rectangle. The original total object
  may live at any level. The new total object fits in `u`.
* `extensions` proves `Tests.ExtendsAll` in the format of
  [the original reduction](../../formalization/SpaceClassifier/InternalUniverse/Fibrancy.lean).
  `code_lifts` gives strict extension of the specified classifying map.
* `fibrant_codes` proves that `obj (Tests.codes.{u} horns)` is Reedy
  fibrant. The associated generic map was already known to be a small
  Reedy fibration by `genericReedy` and `Tests.smallFamily`.
* `codes_as_type` classifies the object of codes as a type at
  `u + 1`. The proof supplies a pullback comparison, including inverses
  on fibers, with the generic display of the next level.

The result uses ordinary Lean universe levels. A small presentation
specifies representatives of fibers, with inverses, at the indicated
level. No inaccessible cardinal internal to one Lean level is chosen.

## Geometry

[Shulman, Lemma 6.3](https://arxiv.org/pdf/1307.6248#page=21) extends
small Reedy fibrations along acyclic cofibrations by induction on degree.
Here the smallness convention permits a direct argument in a smaller
model category. The needed generic categorical result is `extend` in
[Theorem.lean](../../formalization/SpaceClassifier/UniverseExtension/Theorem.lean).

Suppose cofibrations are the monomorphisms in a right proper adhesive
model category and base change along monomorphisms has a right adjoint.
Let `p : P → A` be a fibration and `i : A ↪ B` an acyclic cofibration.

1. Factor the composite as an acyclic cofibration `P ↪ R` followed by
   a fibration `R → B`. Put `E = R ×_B A`. Right properness makes
   `E ↪ R` acyclic. Hence `j : P ↪ E` is acyclic by two out of three.
2. Form the largest subobject `Q ↪ R` intersecting `E` in `P`.
   [Largest.lean](../../formalization/SpaceClassifier/UniverseExtension/Largest.lean) constructs it as the
   dependent product of `j` along `E ↪ R` and proves its factorization
   property for all generalized elements.
3. Lift against `p` to retract `E` to `P` over `A`. Glue this map
   with the identity of `Q`, viewing both maps in `R`. Adhesivity makes
   the union `E ∪ Q → R` mono, and the inclusion `Q → E ∪ Q` is acyclic
   by pushout of `j`.
4. [Extend.lean](../../formalization/SpaceClassifier/UniverseExtension/Extend.lean) uses a relative path
   object of `R → B`. Lift the constant homotopy on `Q` to a homotopy on
   the union from its inclusion to the glued map. The first endpoint is
   a trivial fibration, so this homotopy extends over `R` with initial
   map the identity. Its other endpoint sends `E` into `P`, hence
   factors through `Q` by maximality. It fixes `Q`, so `Q → B` is a
   retract of `R → B`. This fibration restricts to `p`.

## Changing size

[Reedy.lean](../../formalization/SpaceClassifier/UniverseExtension/Reedy.lean) uses
`Transfer.Reedy.compatible` and the slice right adjoint in
`ReedyModel.Slice`. The horn tests identify the raised generator as a
trivial cofibration by lifting against arbitrary Reedy fibrations.
Evaluation in both simplicial directions turns the categorical pullback
square into an explicit `Classification`.

[Small.lean](../../formalization/SpaceClassifier/UniverseExtension/Small.lean) moves the generator to level
`u` and transports the total object into that level via the composite of
its small presentation with a presentation of its base. Each restriction
map decodes, restricts and encodes again. Functoriality follows from the
inverse laws. The proof uses no naturality assumption on the choice of
representatives. The two changes of size preserve horn lifting. After
extension in the small category, the pullback descends along these
isomorphisms. The resulting map has an immediate small presentation.
`lift_codes` invokes realignment
to recover the prescribed code on the horn exactly.

## Equivalence extension and prescribed codes

[Shulman’s condition (4′)](https://arxiv.org/pdf/1307.6248#page=5)
asks to extend a weak equivalence of fibrations, with its source,
along a mono. Its target is the restriction of an existing fibration
over the larger base. Two refinements of the retract proof give
`equivalence_extension` in
[Equivalence.lean](../../formalization/SpaceClassifier/UniverseExtension/Equivalence.lean).

* The other endpoint of the homotopy is a weak equivalence because
  both endpoint projections are weak equivalences. The inclusion
  `Q → R` is a retract of that endpoint. Thus `replace_restriction`
  preserves weak equivalence to the original display.
* Write `V → B` for the target display, `E = V ×_B A`, and
  `P → E` for the given weak equivalence. Factor `P → V` as a
  cofibration followed by a trivial fibration `R → V`. Then
  `R ×_B A → E` is a trivial fibration, so `P → R ×_B A` is an
  acyclic cofibration. Replace the restriction as before. The resulting
  composite `Q → R → V` extends the weak equivalence. This variant
  needs no right properness.

[ReedyEquivalence.lean](../../formalization/SpaceClassifier/UniverseExtension/ReedyEquivalence.lean)
specializes the result to levelwise Kan–Quillen weak equivalences.
[Decode.lean](../../formalization/SpaceClassifier/UniverseExtension/Decode.lean) decodes codes at level
`u + 1` over diagrams at level `u` into displays at level `u` and proves
that realignment fixes both the given classifying map and the map of
decoded families. Consequently `Decode.extend_coded` in
[CodedEquivalence.lean](../../formalization/SpaceClassifier/UniverseExtension/CodedEquivalence.lean)
extends the specified code and map along a mono equipped with membership
and inversion on its image. The equality of the maps after restriction
is an equality of natural transformations. `Decode.extend_boundary`
supplies the image data for every generating boundary.

A special case extends a trivial fibration across every mono.
[Trivial.lean](../../formalization/SpaceClassifier/UniverseExtension/Trivial.lean) applies this to
boundaries and proves `trivial_codes`. The classifier of small trivial
Reedy fibrations has a trivial Reedy fibration to the terminal object.

## Internal equivalence witnesses

[Maps.lean](../../formalization/SpaceClassifier/UniverseExtension/Maps.lean) builds a classifier of maps
between two decoded families by a dependent product over the pair of
codes. It represents maps over probes at any Lean level. The two laws
`read_pack` and `pack_read` relate actual maps of pullbacks to maps into
the classifier.

The size change is essential. A generating boundary in level `u` probes
codes in `u + 1`. Its decoded spaces in
[Probe.lean](../../formalization/SpaceClassifier/UniverseExtension/Probe.lean) have level `u`, while its
pullbacks of the generic display still have level `u + 1`.
[SizeWeak.lean](../../formalization/SpaceClassifier/UniverseExtension/SizeWeak.lean) uses the HTT theorem
`simplicialGeometricWeakEquivalences_ulift_iff` at each horizontal
degree. The theorem `weak_size` preserves and reflects the weak
equivalence condition across these levels.
[Morphisms.lean](../../formalization/SpaceClassifier/UniverseExtension/Morphisms.lean) applies the coded
extension result to the actual classifying map of functions.

[Witness.lean](../../formalization/SpaceClassifier/UniverseExtension/Witness.lean) isolates two requirements
on a display over the map classifier. A section gives a levelwise weak
equivalence, and a levelwise weak equivalence gives a trivial fibration
of witnesses. [Internal.lean](../../formalization/SpaceClassifier/UniverseExtension/Internal.lean) proves
both using `ReedyModel.Equivalence` for the internal type
`Π y, isContr (fiber f y)`. The lemma `predicate_pull` proves that
the chosen name of this type commutes with substitution. In particular,
`extend_witness` extends any given witness along a mono, as required in
[Shulman’s Lemma 2.1](https://arxiv.org/pdf/1307.6248#page=6).
For the generating boundaries the proof passes back to the small levels
and combines the extension of classifying maps with extension of the
witness. The result `second_trivial` says that the second projection
from this object of equivalences is a trivial Reedy fibration.

## From paths to equivalences

[Univalence.lean](../../formalization/SpaceClassifier/UniverseExtension/Univalence.lean) starts with a
witness of the identity equivalence at the generic code. It uses the
based eliminator `Paths.eliminate` with motive given by the object of
equivalences over the pair of endpoints. The resulting `idToEquiv`
has the prescribed endpoints and satisfies `idToEquiv_beta` at
reflexivity. The second projection of the object of equivalences and
the second path endpoint are weak equivalences. Their commutative
triangle therefore proves `idToEquiv_weak`.

For the internal statement, `term` views this map as a term over the
context containing two codes and a path between them. `termSquare`
compares its total map with the preceding geometric map, retaining
the specified pullback presentations. Applying `Fibers.equiv_iff`
gives `univalence`, and `Fibers.witnesses` gives
`univalence_witnesses`. The latter says that the display of proofs
of univalence for this map is itself a trivial fibration.

These results hold for any valid path displays needed in the proof,
any solution of based J at the given motive display, and any selected
identity witness. `Maps.univalent` supplies all of them using the
same `paths` and `basedJ` operations as the split semantics and a
choice of the identity witness.

## Scope and checks

The decoded families are the pullbacks of the particular small generic
Reedy display. The universe, the object of functions, the object of
equivalences with witnesses and the path comparison all live at the
ambient level `u + 1`. The arbitrary ambient path factorization carries no smallness guarantee.
The next experiment chooses a specific path display and uses it for
both identity formation and univalence.

### A small identity display

[Weights.lean](../../formalization/SpaceClassifier/UniverseExtension/Weights.lean) compares Leibniz powers
by arbitrary level-zero bisimplicial weights with the HCFP internal hom.
The comparison raises the weight to the ambient level only on the HCFP
side. This preserves the slot calculation for extension types.

[Vertical.lean](../../formalization/SpaceClassifier/UniverseExtension/Vertical.lean) uses the vertical
simplicial interval, constant in the categorical direction. Its initial
vertex inclusion agrees with the generating Reedy map at degrees
`(0,1)` for the zero horn. The two-vertex inclusion is mono. Hence
the corresponding Leibniz powers against any Reedy fibration are a
trivial fibration and a fibration, respectively.

[SmallPath.lean](../../formalization/SpaceClassifier/UniverseExtension/SmallPath.lean) forms the slice
cotensor of `p : E → B` by this interval, as in
[Shulman, §4](https://arxiv.org/pdf/1307.6248#page=13). Its elements over
a parameter b are paths whose image in B is constant at b. The maps to
the source endpoint and to the pair of endpoints are pullbacks of the
two Leibniz powers. Both squares are explicit classifications, with
specified solutions of the fiber equations. Thus `Vertical.valid` gives
the two Reedy lifting properties required by split based J, while
`Vertical.small` gives a level-v presentation for the endpoint pair
map whenever p has one. The base and its fibers need not have the same
size. This interval is independent of the horizontal directed interval
used for synthetic arrows.

### Small type formers and strict substitution

[SmallPi.lean](../../formalization/SpaceClassifier/UniverseExtension/SmallPi.lean) presents the actual split
dependent product using a table indexed by rectangle arrows and domain
slots. Each cell is a codomain slot, with naturality imposed as a
proposition. Domain level v and codomain level w give level max(v,w)
even over an arbitrarily large base. Pullback and composition give
the presentations of split Π and Σ over local-universe parameters.

[Codes.lean](../../formalization/SpaceClassifier/UniverseExtension/Codes.lean) uses these constructions at
the generic Reedy display. For unit, Π, Σ, vertical identity and
extension it classifies the entire display once, then forms each code
by composing the classifying map with the parameters. This works with
any Foundation shape inclusion. Reindexing these codes commutes with
the corresponding operation by Lean equality. Decoding a code uses
the fixed generic display, and commutes with base change by reflexivity.
Terms are transported by the classification with inverse laws. This
gives β and η for functions, pairs and extensions.
[Substitution.lean](../../formalization/SpaceClassifier/UniverseExtension/Substitution.lean) checks that
application and projections commute with substitution after reindexing
the input over the proved code equality.

### Based elimination in the coded telescope

[CodedJ.lean](../../formalization/SpaceClassifier/UniverseExtension/CodedJ.lean) changes the second binder
of a based path telescope by a classification square. The comparison
maps between extended contexts commute with substitution and are
mutually inverse. Pull the entire coded motive back along one map,
apply the chosen ambient J once, and pull the answer back along the
other map. `Codes.beta` and `Codes.eliminate_pull` handle computation
at the origin and substitution under both binders. The curried
version uses the classified Π twice. Its substitution law is equality
of the underlying maps because the codomain names are propositionally
equal. `Codes.basedJ` specializes these operations to the vertical
identity display of the generic small family. The motive ranges over
codes in the same small universe.

### Univalence with the small identity display

[VerticalUnivalence.lean](../../formalization/SpaceClassifier/UniverseExtension/VerticalUnivalence.lean)
uses the vertical path construction at all five path displays in
`Maps.Univalent`. The map classifying functions between small fibers
has small fibers by dependent product. Its witness predicate is small
by the same argument, using small paths in a decoded type and in the
homotopy fiber. Thus `VerticalUA.smallEquiv` presents the entire
object of equivalences with witnesses over a pair of codes, and
`equivClass` classifies it in the original universe.

The identity type of codes themselves is formed in the ambient level
`u + 1`. The equivalence map comes from the ambient J followed by
classification of its codomain. The comparison with this coded map is
an actual isomorphism of arrows on total spaces. Weak equivalence
therefore transfers to the coded map, and the internal equivalence
criterion gives a section with contractible space of witnesses.

[CodedUnivalence.lean](../../formalization/SpaceClassifier/UniverseExtension/CodedUnivalence.lean)
also runs based J directly with the coded equivalence motive. This can
select a different lift. The two maps need not be compared. Both the
path and equivalence objects project by weak equivalences to the second
code, so every comparison preserving the endpoints is a weak
equivalence. The proof passes through the two pullback presentations
and the classification of equivalences. In particular
`CodedUA.ua` supplies an internal witness for this second choice of J.

### Scope

A split family remembers both the display and its name. The ambient
`TypeOver.pi` and the decode of `Codes.pi` generally use different
displays. Their relationship here is an explicit pullback comparison.
For a strict interpretation, small operations use the coded presentation
consistently. Using the existing ambient operations indiscriminately
would still require a separate coherence argument. Strict cumulative
inclusions, syntax with decoding rules, their full interpretation and
a directed classifier of categories remain open.

Run `lake build` and `lake env lean Checks.lean` here.
The second command prints dependencies of the main results and checks
all declarations under `RSTT.Simplicial.UniverseExtension`, including
private ones, against the standard axiom list.

The canonical Lean sources for UniverseExtension now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
