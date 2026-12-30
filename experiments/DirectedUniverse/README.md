# A left-fibration classifier and the arrow-to-function map

This Lean experiment works in the split bisimplicial Reedy model. It
constructs a fibrant classifier of small left fibrations, proves ordinary
univalence of its codes, and constructs the horizontal arrow-to-function
map. The levelwise weak equivalence identified here is proved in
[DirectedInverse](../DirectedInverse/). [DirectedTriangle](../DirectedTriangle/)
handles composable pairs, and [SpaceCompleteness](../SpaceCompleteness/)
proves completeness of the resulting Segal space.

The project reuses [UniverseExtension](../UniverseExtension/README.md),
[InternalUniverse](../InternalUniverse/README.md), and the HCFP notion
of Reedy left fibration used by the [split covariance
comparison](../../formalization/ReedyModel/ReedyModel/Parameter/Covariance.lean).
It adds no primitive rule to RSTT. The namespaces below are relative to
`RSTT.Simplicial.DirectedUniverse`.

## Displays, size and the classifier

Fix a Lean level `u`. A small presentation of a map is a choice of fiber
representatives in `Type u` in every bidegree, with inverse laws. The
ambient space of codes and its universal family have level `u + 1`.
Only the slots have to be small. A classification includes a particular
name and a pullback square with specified inverses on fibers.

* [Left](../../formalization/SpaceClassifier/DirectedUniverse/Left.lean) adds the initial-vertex tests to
  the ordinary Reedy horn tests. In bidegree `(m,n)` the new domain
  inside the rectangle is the union of the initial horizontal vertex
  times the vertical simplex and the horizontal simplex times the
  vertical boundary. `test_iff` identifies the combined tests with
  HCFP left fibrations using the external pushout-product adjunction.
  `classified` characterizes exactly which displays are pullbacks of
  `pointed : Spaces• → Spaces` by small presentation and this condition.
  The name `Spaces•` here denotes the total object of `pointed`.
* [Vertical](../../formalization/SpaceClassifier/DirectedUniverse/Vertical.lean) proves `V.slide`. For a
  Reedy fibration, extendibility of a section on a fixed small mono
  persists under vertical homotopy of the parameter. First lift the
  partial section along the path. After solving at the other endpoint,
  lift back relative to the chosen path on the subobject.
* [Fibrant](../../formalization/SpaceClassifier/DirectedUniverse/Fibrant.lean) contracts each vertical horn
  rectangle into its wall along the vertical direction.
  `V.reflects_left` recovers the left tests on **any Reedy extension**
  across this deformation. Applying ordinary small extension and
  realignment proves `fibrant` for `Spaces`. The theorem `internal`
  codes this object in the next ordinary universe. These proofs do not
  require that the base be Segal or complete.
* [Inclusion](../../formalization/SpaceClassifier/DirectedUniverse/Inclusion.lean) proves that the forgetful
  map `embed : Spaces → Codes.U` is a mono and a Reedy fibration. Its
  strict fiber over a name records a property. The same deformation
  recovers the specified underlying name across each generating horn.
* [Converse](../../formalization/SpaceClassifier/DirectedUniverse/Converse.lean) proves `classified_name` for
  an existing ordinary code in any parameter diagram. It factors
  uniquely through `embed` iff its decoding passes the left tests.
  On a fibrant base in the ambient level, `covariance_name` gives the
  criterion using an inhabitant of the split §8 covariance predicate.
  `generic_covariant` supplies such a witness for `pointed` itself.

The role is comparable to the left classifier and its embedding in
[Cavallo, Riehl and Sattler, §5.1](https://arxiv.org/pdf/2607.02420v1#page=47).
The size convention here is explicit Lean presentations in one concrete
model. An identification with relative κ-smallness in an arbitrary
∞-topos, strict cumulative inclusions, resizing, and closure of a chosen
single cardinal level have not been established.

## External parameters and internal codes

[Parameters](../../formalization/SpaceClassifier/DirectedUniverse/Parameters.lean) works with two dependent
external declarations. Write `p : E → B` for the first display,
`a : X → B` for its arguments and `b : X.A → D` for the arguments of
a second display `q : C → D`. In particular the second family may be
defined directly over the first extended context. More generally the
argument map may already include a substitution. A classification
`F` of `p` into the ordinary universe yields the name `F.name ∘ a`.
For `G` classifying `q`, the next name is
`G.name ∘ b ∘ unpack(F,a)`. The last map transfers the decoded context
back to the original external context.

The following distinctions matter for the planned signature extension.

* An externally assigned display can have any suitable fiber size.
  Internal coding at `u` needs an actual small presentation.
  A parameter declared over an arity is interpreted at that entire
  arity once. Substitution precomposes its name. No fresh choice of a
  classifier is made at each occurrence.
* `second_pull`, `pi_pull` and `sigma_pull` verify reindexing of these
  codes. `from_to`, `to_from` and `lam_pull` compare actual ambient Π
  terms and coded Π terms via inverse functions and a substitution
  equation. Their local universe presentations can differ. This is
  a semantic test of a dependent step, without a translation of every
  syntactic signature or all the judgmental conversion rules.
* `Parameters.forget_name` preserves the underlying code exactly if
  the same slots are used to classify a left display. Ordinary
  formation rules alone do not supply the left property. In particular
  a freely chosen category parameter may have noninvertible arrows.
  Restricting all such parameters to the space classifier would lose
  the intended generality. For a covariant family on a category it is
  the family over its base that should be classified by `Spaces`.

## Sums and products of covariant families

[Sums](../../formalization/SpaceClassifier/DirectedUniverse/Sums.lean) proves closure under the ambient
dependent sum. Composition and pullback preserve the left lifting tests.
The universal sum of two pointed families has a small presentation, so
the code can be chosen once. `sigma_pull` and `tuple_pull` check the
resulting reindexing laws.

[Variance](../../formalization/SpaceClassifier/DirectedUniverse/Variance.lean) examines the corresponding
claim for arbitrary dependent products. Let `A(t)` be supported at the
final vertex of the horizontal interval and let `B` be the empty family.
Both are left fibrations. Use the actual split ambient function display
to form `A(t) → B`. Its value at the initial vertex has a section
because the domain is empty there. Any extension to the whole interval
would give a term of the empty family over the final vertex by function
application. `Variance.not_closed` proves that this product is still a
Reedy fibration and fails the left condition. The domain varies
covariantly while the function operation uses it contravariantly.
Consequently an unrestricted Π operation on space codes cannot agree
with ambient Π over general varying contexts. This test says nothing
against products of individual spaces in a fixed context.

## Vertical paths and horizontal arrows

[Restriction](../../formalization/SpaceClassifier/DirectedUniverse/Restriction.lean) starts with the
equivalences between **ordinary** decoded families whose target is a
space code. Projection to the target is a trivial fibration by pullback
from the preceding univalence experiment. Its section of identity
equivalences is an acyclic cofibration. Lift the source through
`embed` along that section. Monicity identifies the result uniquely.
Consequently the projection of equivalences between two space codes is
also a trivial fibration (`Ordinary.second_triv`).

[Ordinary](../../formalization/SpaceClassifier/DirectedUniverse/Ordinary.lean) uses based J on the vertical
path display of `Spaces` to map a path to an equivalence between decoded
families. `Ordinary.ua_beta` computes at reflexivity. Comparing the two
projections to the target proves the map is a levelwise weak equivalence.
`Ordinary.univalence` and `Ordinary.witnesses` give the internal
equivalence witness and triviality of its witness display.

[Action](../../formalization/SpaceClassifier/DirectedUniverse/Action.lean) uses the **horizontal** interval
instead. RS (A.29) for `pointed` is a trivial fibration. Its contraction
supplies a choice of lifted arrow natural in all probes and a vertical
homotopy over the input relating it to every other lift.
`Action.starts` and `Action.over` verify the initial value and base
arrow. Evaluation at the other endpoint, transported across the
classification of `pointed`, gives a function on decoded terms.
`Action.apply_at` and `Action.evaluate` check the resulting action in
the representing object of functions.

[Criterion](../../formalization/SpaceClassifier/DirectedUniverse/Criterion.lean) proves that the horizontal
arrow display over pairs of space codes is a Reedy fibration using the
Leibniz exponential for the horizontal boundary. The target is the
display of **all functions** between the decoded types. In this setting
`Action.criterion` identifies two statements.

1. The internal `isEquiv` predicate of the arrow-to-function term has
   a section in the context of an arbitrary pair of space codes.
2. `Action.comparison` from the total object of horizontal arrows to the
   total object of functions over the same pairs is a levelwise weak
   equivalence.

Neither statement is assumed or proved unconditionally. The ordinary
proof by projection gives no analogous contraction for arbitrary
functions. A route to (2) is to construct the inverse on families of
maps over arbitrary probes and prove both composites homotopic to the
identity. This would have to agree with the action just defined.
The degree-two comparison and its middle face are further obligations
for composition. See [Cavallo, Riehl and Sattler, Constructions 6.2.1
and 6.2.3 and Theorem 6.2.5](https://arxiv.org/pdf/2607.02420v1#page=55)
and [§6.3](https://arxiv.org/pdf/2607.02420v1#page=58). No Segal or
Rezk completeness result for `Spaces` is inferred here.

## Why the parameter restrictions matter

[Obstruction](../../formalization/SpaceClassifier/DirectedUniverse/Obstruction.lean) tests the family
`t ↦ (t = 0)` over the horizontal interval from
[Gratzer, Weinberger and Buchholtz, Example 5.1](https://arxiv.org/pdf/2407.09146v2#page=22).
Both endpoints are individually space codes. The ordinary universe
contains the entire family, including its horizontal direction, but
the name cannot factor through `Spaces`. Transport of the initial
element to the final empty fiber would be impossible.
`Obstruction.separates` exhibits ordinary univalence of the ambient
universe together with failure of its generic display to be left.
In [Converse](../../formalization/SpaceClassifier/DirectedUniverse/Converse.lean), `Obstruction.fixed`
proves strict unique extension in every probe when the parameter is held
constant. Testing in that direction misses this failure.

These are external Reedy results. In the [modal simplicial theory,
Proposition 2.49](https://arxiv.org/pdf/2501.13229v4#page=16), the
converse involves flat parameters. Its interpretation would require
the flat context operations and their coherences. In [triangulated
type theory](https://arxiv.org/pdf/2407.09146v2) the internal construction
uses modal and interval structure including tininess and simplicial
locality. The external classifier here is built directly with
bisimplicial lifting tests. It neither interprets that extra structure
nor proves that the two chosen classifiers agree under a change of
model.

## Reproduction

Run from this directory with the pinned Lean toolchain.

```sh
lake build
lake env lean Checks.lean
```

The checks print dependencies of the key results and audit all
declarations in the experiment's namespace against `propext`,
`Quot.sound`, and `Classical.choice`.

The canonical Lean sources for DirectedUniverse now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
