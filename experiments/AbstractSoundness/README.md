# Reading system C derivations through classified displays

The classifying core now lives in [Foundation.Semantics.Classifying](../../formalization/Foundation/Foundation/Semantics/Classifying/).
This package re-exports it and keeps the set probes and application tests.

[Research goals](../../research-goals.md) · [Structural semantics](../Semantics/Semantics/Abstract.lean) · [Foundation judgments](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derivation.lean)

Import `AbstractSoundness` and open `RSTT.Classifying`. This experiment
connects every ordinary typing derivation in Foundation to the abstract
category with families (CwF) interface. It separates three tasks.

1. Form a source category where mixed substitutions act on all judgments.
2. Given a realization of this category, read a term in a chosen target
   family and control how the result changes under substitution.
3. Construct the realization for the intended geometry and identify its
   families with the desired semantic operations.

The first two are formalized. Generalized elements give a working test
instance with exact detection of judgmental term equations. Constructing
a Reedy realization remains open.

## Source category

[Points](AbstractSoundness/Points.lean) generates a congruence of base
maps by equivalence, composition, the displayed (2.2) and the additional
`pointOn` of system C. Both branches of `PointComparison` retain the
ambient faces. `BaseEq.action` proves that this congruence acts by
conversion on arbitrary dependent telescopes, types and terms. There
is no claim that it coincides with componentwise tope entailment into
every constrained base.

[Arrows](AbstractSoundness/Arrows.lean) combines this relation with
judgmental equality of ordinary components in the left fibers.
`Arrow.Agree.related` moves the right tuple to the left telescope.
`Arrow.Agree.comp` proves compatibility with simultaneous point and
ordinary substitution. The total context category has well-formed
contexts as objects and classes of such substitutions as arrows.

[Presheaves](AbstractSoundness/Presheaves.lean) constructs type and
typed-term presheaves and the natural map between them. A term carries
its type. This prevents unintended identifications between distinct
typings of the same raw lambda. Syntactic types are quotiented by
judgmental type equality. Here a code is an external representative
of such a type, independent of any internal universe.

[Comprehension](AbstractSoundness/Comprehension.lean) proves existence
and uniqueness of the representing substitution using any representative
of the type class. It then selects a context extension for each class.
The resulting `model` is a split CwF for the structural part of C.
Its objects still remember the raw telescope. Context conversion
provides maps, and no equality of raw telescopes is required.

## Interpretation and coherence

[Realization](AbstractSoundness/Realization.lean) works for any pair of
split CwFs. A `Realization N M` is a functor between the context
categories preserving the chosen display pullback squares. For a single
source type A, a classifier supplies a family in M and a universal
variable over the realized display. Given these data, interpretation of
a term a reads this variable along the image of the section of a.

* `Classifier.pull` constructs a classifier after a substitution f.
  Its type is the literal reindexing of the original target family.
  `pull_id` and `pull_comp` prove the identity and composition laws
  including the generic variable.
* `interpret_pull` proves that the target term commutes with substitution.
  `interpret_eq_iff` reduces equality of interpreted terms to equality of
  images of the two sections.
* [Comparison](AbstractSoundness/Comparison.lean) treats independent
  classifiers of the same display. At any target stage, changing
  coordinates gives a unique element of the second family. The graph of
  this bijection is symmetric, transitive and stable under reindexing.
  `interpret_change` identifies the two readings of the same source term.
  This supplies a canonical comparison when independently selected
  classifiers have different codes. Strict global coherence of a universe
  of such choices needs further work.

[Soundness](AbstractSoundness/Soundness.lean) specializes these results
to the classifying CwF. `term` accepts an arbitrary typing tree for the
selected type. `sound` and `independent` prove equality of the readings
of judgmentally equal terms and independence of typing evidence.
`natural` and `substitution_congr` handle mixed substitutions. Conversion,
(*) and J in the supplied derivation need no support restriction.

**Scope of the hypothesis.** A functor defined on the quotient already
respects equalities of substitutions, including equalities of term
graphs. A proof of descent to that quotient is substantial. The theorem
does not deduce soundness of primitive operations from the CwF laws
alone. In particular, specifying a Reedy category or supplying its
model structure does not produce a `Realization`.

## Tests and operations

[Probes](AbstractSoundness/Probes.lean) constructs a realization in
Lean sets at any context W. It sends X to maps W → X. At a generalized
element f of X, the fiber of A consists of terms of A[f] over W.
`probe.interpret` computes the resulting value as ordinary reindexing.
`probe_iff` proves that the probe at the original context detects
precisely the derivable term equations at the given type, using the
identity substitution. These are syntax-based sets. In particular
this is no completeness claim for geometric models. The earlier
[graph interpretation](../Semantics/graph.md) provides a different,
independent interpretation in discrete models.

[Shapes](AbstractSoundness/Shapes.lean) proves that adding a fresh shape
defines a functor on the quotient category. Exchanging the comparison
point and shape binder is needed to respect the base congruence.
Shape restriction is natural. [Extension](AbstractSoundness/Extension.lean)
identifies the term fiber of an extension with sections whose actual
restriction in the presheaf of typed terms agrees with the boundary.
`evaluate` and `abstract_section` give unique outputs in both directions,
and `natural` proves stability of the graph under mixed substitution.

[Applications](AbstractSoundness/Applications.lean) interprets the
judgmental computation of based J with both motive binders, after a
mixed substitution and an arbitrary further target map. `Point.cancel`
compares the realized maps of entire dependent contexts and
`Point.compare` the reindexed term values.

A geometric interpretation still needs to construct a functor on
contexts and show that it descends, including equality of points on
restricted shapes and coherence of dependent reindexing. It must show
that the realization preserves the required display squares, compare
the extension correspondence with the chosen geometric Leibniz
cotensor and its boundary pullback, and supply a stable interpretation
of identity types and J with the prescribed computation. Axiom 4.6,
internal universe closure, univalence and geometric comparisons for
Proof Transfer require additional arguments.

## Verification

Run in this directory on Lean 4.36.0.

```sh
lake build
lake env lean Checks.lean
```

[Checks](Checks.lean) scans the classifying namespace, including private
declarations, allowing `propext`, `Quot.sound` and `Classical.choice`.
The source representability proofs use at most the first two. Selecting
representatives and pairings for the split structure uses choice.
The probe functor also chooses pointwise pullback witnesses. The generic
classifier substitution and composition theorems use only `propext`.
Neither Foundation nor the earlier semantics package imports this pilot.
