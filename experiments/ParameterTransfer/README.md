# Open parameters, Segal classifiers and covariance

[Research goals](../../research-goals.md) · [Open syntax](../OpenModels/README.md)

The pilot first separates three results. The comparison of the two Foundation
arrow types in RS 5.5 is derived from local operation equations. The same
calculation works with an explicit external type symbol in the experimental
syntax. The geometric covariance test for an actual Reedy family over a
fibrant base agrees with HCFP's left fibration predicate.

All declarations are under `RSTT.Simplicial.Split.Parameter`. The level
`u` of the bisimplicial sets is arbitrary. No internal universe, resizing
or inhabitant of the external type is required.

## From a reader of Foundation to 5.5

In the current Foundation, `D.Equations` gives soundness relative to
coordinates. For example, the congruence law for Π says that related
inputs give the same output. It does not prescribe which geometric
operation computes that output. A comparison with a particular
presentation of a function space needs this further information.

1. `Core.Constructors` asks for five equations at the original context
   of each constructor. They describe Π, Σ, identity, empty-boundary
   shape products and abstracting an open generic section on a smaller
   shape. The last operation is currying after precomposing the open
   section with the inclusion. It works for every shape inclusion.
2. `Core.Canonical.cartesian` identifies the generic pairing pulled back
   to any stage by uniqueness in the comprehension square.
   `Core.Constructors.stable` propagates all five equations to any
   generalized input. `Stage.newest`, `weaken` and `older` use
   `D.Basic` alone. The comparison keeps track of the full split
   display, its name and the variable extension.
3. `Core.laws` reduces application of the restriction lambda to the
   open body by judgmental β. The geometric curry and uncurry cancel.
   `Profile.Laws.criterion` assembles the contraction of each homotopy
   fiber using Π, Σ and identity. The two different ways of presenting
   the reindexed diagram names are compared in `atNames`. Once written
   in these coordinates, `test_eq` holds by reflexivity.
4. `Core.classifiers` proves both `Geometry.Matches` for
   `Segal.theorem55`. The input predicate is the pullback of the
   interpreted `Segal.segalForm`. No independent choice of a candidate
   predicate is needed. `Core.open55` then gives the triviality test at
   arbitrary stages. `Core.segal55` specializes to the external
   `IsSegalSpace` predicate.

For the last theorem the caller supplies `L : D.Equations`, the formation
derivation and stage, the operation equations (`Core.Constructors.stable L.toBasic H`
for `H : Core.Constructors Γ.base L.toBasic`), Reedy fibrancy, and the identification of the input
type there with the chosen external object. Constructing these coordinates
and validating their equations for all typing trees remains a separate
soundness obligation.

## External symbols

`Assignment` consists of a split family X over W and a second family Y
over W.X. The equations for composition of pullback, substitution into
a dependent symbol, the generic variable, congruence and Π are proved.
Given a Reedy fibration p from E to X over a fibrant X,
`Assignment.external` interprets both parameters. For every generalized
element x of X, `Assignment.at_input` computes the dependent type as
the display p named by x.

`Open.lean`, `Formula.lean` and `Read55.lean` use the copied syntax
with `domain` and `depSym`
from OpenModels. `Open.Reader` describes the part of a sound interpreter
visible at a chosen stage. It must give sections for arbitrary typing
trees there, agree with a functional type interpretation, and obey the
local profile equations. `Open.Reader.pair` applies the reader to the
two actual open proofs in `OpenSegal.theorem55`. `Open.Instance.segal55`
works at an arbitrary Reedy fibrant object. `Open.Instance.product`
also handles the syntax for a product of the external family.
The existence of the reader for this enlarged calculus is open.
A Lean parameter ranging over Foundation's raw types alone would not
provide these instantiations.

## Covariance at a Reedy fibration

`Covariance.left` needs just Reedy fibrancy of X and the fibration
hypothesis on p. It states

```lean
Nonempty (Covariance.predicate h hp).Value ↔ IsReedyLeftFibration (map p)
```

The predicate uses the split operations for the formula
`Π z : Σ (f : line → X), Y(f(0)), isContr(liftFamily z)`.

* `Telescope.associated` compares the split Σ comprehension with
  successive context extensions. `Lower.lowFace` identifies the syntax
  using equality to zero with the simplex face used by the existing
  geometric A.27 test. The two shape presentations have different
  predicates.
* `Covariance.parameter` identifies the total object of the initial
  data with the parameter object of the extension display. Its two
  components are checked by `Covariance.first` and `Covariance.second`.
  They give the open line and the weakened prescribed source.
* `Lift.recovers` computes the classifier name of the reconstructed
  extension. `Lift.generic` applies the internal contraction criterion,
  transports triviality through the parameter isomorphism and invokes
  A.27. Transposition over the split Σ context gives the result.

This compares a concrete geometric interpretation of the defining
formula. A transfer of the source derivations of §8 still needs
the interpretation of dependent symbols under point binders and of
the corresponding terms, including transport and composition.

## Geometric evaluation of the left side of 5.5

`Pasting.segalSpace` starts from just
`h : IsReedyFibrant (obj E)` and proves the following ordinary Lean
statement.

```lean
Nonempty (Pasting.isSegal h).Value ↔ IsSegalSpace (obj E)
```

The predicate uses the five split Π binders for x, y, z, f and g, in
that order. The two edge types are extensions along the two endpoints.
The contractibility formula expands to Σ, Π and identity. Its input
is a dependent pair of a third edge from x to z and an extension from
the prescribed rim of the triangle.

1. `Pasting.Cover` checks joint coverage and injectivity on the three
   actual shape decompositions from Foundation. Agreement on overlaps
   gives a natural pasted map over every parameter object. The double
   intersection for the elbow is the middle vertex. For the outer edge,
   the two overlaps are the first and last vertices.
2. `Pasting.HornData.asHorn` identifies the five-step context with the
   power of E by the actual inner horn. Restricting a horn determines
   both edges and all three vertex variables. Conversely the composable
   pair determines its paste. Both identities hold with a varying base.
3. `Pasting.TriangleData.asTriangle` recovers the remaining edge by
   restricting the triangle to its diagonal. The extension boundary
   amounts to this edge and the specified horn. `Pasting.compare` gives
   an isomorphism of the entire projection from the context extended by
   the type of composites to the restriction arrow `rs55 E`. This step
   uses the split Σ comparison and keeps track of the map.
4. Transposing five sections and applying the internal contraction
   criterion gives triviality of this projection. Transport through
   the comparison and the existing A.21 theorem gives the HCFP result.
   `Pasting.criterion` compares inhabitance of the two explicit split
   predicates of 5.5.

The comparison also holds over arbitrary generalized stages W without
assuming that W has a point or is fibrant. `Pasting.leftAt` and
`Pasting.rightAt` compare the pulled-back predicates to triviality of
the product of W with the restriction arrow. The left calculation uses
stability of the test under Π, and the right calculation checks the names
and maps of both reindexed diagrams. `Pasting.criterionAt` follows.
Applying this result at the generic element of each predicate and
transposing a chosen witness gives `Pasting.toRestriction` and
`Pasting.fromRestriction`, sections of the actual split function types.
No inverse equations or equality with the readings of the two source
terms are asserted.

These results use a geometric computation of the defining formula of
`Segal.isSegal`. No interpretation of a typing tree occurs in this
argument.

## Reading the two open derivations at the geometric types

`Open.Formula.read` computes the left type from a profile for the
OpenCopy syntax. It takes the profile laws, the interpretation of the
input as `constant h` at the terminal stage and two further local laws
in `Open.Formula.Boundaries`.

* `line` computes a single `OpenSegal.hom` as the split extension
  prescribed at the two observed vertices.
* `triangle` computes `OpenSegal.hom₂` for a composable pair and
  an edge with the correct outer endpoints. Its boundary is the frame
  obtained by pasting the pair with the third edge. Both rules hold
  as hypotheses at all stages and ordinary context lengths.

The edge observation retains the split display and reads the map
of a section by uncurrying. Its name can be the reindexed name
from an earlier binder. This suffices to prove the variable and
weakening steps with `edge_new` and `edge_old`. The calculation then
applies the local laws under all five Π binders and under the binder
for the third edge. The profile computes Σ and contractibility.

`Open.AtObject` combines a reader, the interpretation of the free
symbol `X` (the syntax `domain 0`) and these two laws. Its
`predicate_eq` and `restriction_eq` identify the two computed types.
The agreement of both function types follows in `forward_code` and
`backward_code`. In particular, for `R : Open.AtObject h` the results
are sections of the following types.

```lean
R.toRestriction   : (arrow (Pasting.isSegal h) (Pasting.restrictionTest h)).Value
R.fromRestriction : (arrow (Pasting.restrictionTest h) (Pasting.isSegal h)).Value
```

The equations `toRestriction_reads` and `fromRestriction_reads` identify
these sections with the readings of the two actual witnesses of
`OpenSegal.theorem55 Open.parameter` transported along the computed
type equalities. `R.forward` and `R.backward` evaluate those sections.
`R.viaSource` uses both evaluations and the geometric test for the
right side to recover the HCFP equivalence. This route still requires
the reader and the local laws. The geometric `Pasting.segalSpace` above
only requires Reedy fibrancy.

## Comparing the two pairs of witnesses

The models have enough structure for a stronger comparison than
agreement on which types have sections. A family has `LocalProp` if
at every base change a section implies that the projection is a
trivial fibration. This holds for the contraction family and passes
through dependent products, including both outer implications of 5.5.
For any two sections, the endpoint map of the changed path object is
trivial. A section over the given endpoints gives an internal path.

Thus `Pasting.toPath` and `Pasting.fromPath` compare the geometric
functions to **any** other witnesses with the same classifiers for
arbitrary Reedy fibrant E. They need no reader. In
[Compat](ParameterTransfer/Compat.lean), `AtObject.forwardPath`
and `AtObject.backwardPath` specialize this result to the two
readings above. The witness is a path in the function type. The
argument does not identify the maps strictly. A primitive-rule interpretation of
the open proof terms still requires a reader.


## Review of transfer at derived rules

The unit-generated model cannot supply a free X by presenting an
existing type and changing the base. There is a second route for a
*specified pair of proofs*. It reads their use of derived rules and
checks that expansion recovers the original terms with their typing
trees. This interpretation is much narrower than a reader of arbitrary
OpenCopy derivations.

The intermediate judgment in `Passage` is availability of a contraction
of strict fillers for a variable horn. The source version works at any
ordinary substitution and any horn. The target uses a dependent product
over the diagram type of horns, with the contraction family of the
extension with prescribed boundary as its codomain.

| Rule | Expansion in the source | Geometric operation |
| --- | --- | --- |
| `spine` | Read the two edges, specialize, use the retract of the composite and convert the boundary | Transfer the contraction across the isomorphism of the diagram of composites with the diagram of strict fillers |
| `compose` | Use the canonical horn and the inverse comparison, then introduce all five variables | Use the same isomorphism in reverse |
| `projection` | Apply the projection criterion to the contraction at the generic horn | Identify the strict projection with restriction and use the internal equivalence test |
| `strict` | Apply the restriction equivalence to an arbitrary horn via the strict fiber comparison | Use the equivalence test to recover triviality and contract the strict fillers |

The proofs of the individual operations use no direct implication
between the outer predicates. `Strict.comparison` works over arbitrary
contexts and families. Its inverse sets the boundary to the restriction
of the given large diagram. Reassembly uses the actual comparisons
of the two intervals with the horn and the three edges with the rim.

A section interpreting each derived rule is chosen at its generic
input. Evaluation elsewhere is by reindexing, never by making a fresh
choice. `Interpretation.natural`, `seq_eval` and `beta` check the
action on substitutions, composition and application. This gives
ordinary Lean equalities. The choices of witnesses for contraction are
unique **up to an internal path** at these function types.

* [Expand](ParameterTransfer/Expand.lean) gives `Passage.expansion` for
  OpenCopy. The two composites expand by reflexivity to the actual
  `OpenSegal.theorem55` pair. The equality includes the typing trees.
  [OpenProof](ParameterTransfer/OpenProof.lean) applies the certificate to
  the free parameter `domain 0`. `Open.transfer55` uses the two sections
  at an arbitrary Reedy fibrant E. It needs no `AtObject` or `Matches`
  hypothesis. `agreesForward` and `agreesBackward` show path agreement
  with an independent reader if supplied.
* The library checks the same expansion against the Foundation
  derivations at every type. `Passage.Source.theorem55` certifies one
  pair of derived proofs uniformly. `Passage.Source.transfer55` reads
  this scheme at E. The E in this statement is the parameter of the
  scheme. It is not the denotation of an arbitrary fixed closed type.
* The two routes for the existing source and the parameter should
  remain distinct. `Geometry.Core.matchBoth` compares classifiers of
  a primitive-rule reader on the unit-generated source.
  `Passage` supplies its own three interpretations and checks the
  expansion of exactly the fragment used here. No result identifies
  the intermediate Reedy sections with the primitive-rule evaluation
  of every expanded subterm in the extended syntax.

### Consequences for §8

`Covariance.atStage` tests the split family of lifts after pulling
back along any W → 1. It is equivalent to triviality of the product
of W with the extension display for the lower vertex. `pathAt`
compares any two witnesses. Thus the same treatment of proof choices
works for the covariance *predicate*. It does not identify the point
obtained by covariant transport. A transfer of that operation should
retain the chosen lift, evaluate at its terminal vertex and prove
naturality and agreement with transport in the external family.

## Reproduction

Use the pinned toolchain and dependencies. On a fresh checkout,
run `python prepare.py` in `../OpenModels` first to generate the ignored
syntax tree from the versions recorded there. From this folder run

```sh
lake build
lake env lean Checks.lean
```

The audit traverses every declaration in the experiment namespace,
including private declarations. It allows `propext`, `Quot.sound` and
`Classical.choice`.
