# Closed constructions in triangulated type theory

This package uses only Lean core. The namespace is `RSTT.TT`.
See [pilot review](../../experiments/TriangulatedSyntax/) for proof status
against [GWB, LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.52).

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/TriangulatedSyntax/Examples.lean
```

## Judgments and assumptions

[Raw](TriangulatedSyntax/Raw.lean) contains finite de Bruijn trees.
`Form` abbreviates a builder using levels. The conclusions refer to
actual trees. [Judgment](TriangulatedSyntax/Judgment.lean) defines
the derivability predicate `Has Γ t a`. A closed conclusion starts
at the empty context. The rules for extending a context check the
new type. The inputs of open lemmas are explicit. A total
proof-producing [inference procedure](TriangulatedSyntax/Check.lean)
can fail and has no completeness claim. All positive outputs carry
proofs in the judgment, checked by the Lean kernel.

The fragment uses Russell universes, dependent sums and products,
identity formation, reflexivity, application of a function to a path,
and a restricted conversion expanding both endpoints by β. It includes
unit, the empty type, sums, truncation, pushout formation and injections.
Axiom 2 supplies a set with distinct bounds and lattice operations.
The declared laws use commutativity, associativity, absorption and
meet distributing over join. The inequalities at the bounds and
reflexivity use the meet presentation of the order. The original
order-proof uniqueness entry duplicates the corresponding instance
of interval setness. No linearity principle is included. The empty
type has a dependent eliminator at every level. See the [formation
tests](../../experiments/IntervalAxioms/Axioms.lean). Elimination for
the other inductive and higher inductive types remains to be supplied.
`Red` is the indicated directed reduction relation on raw terms.
`Compute` requires both terms to have the stated type.

The modal fragment restricts inputs under a flat lock to closed
expressions. It includes flattening, introduction, extraction and the
action on functions. `repr`, `eps` and `tiny` give the projections
of Axiom 8. The last has the type asserting contractibility of the
fibers of the actual map induced by the counit. There is no separate
choice of inverse. [Closed](TriangulatedSyntax/Closed.lean) proves
scope and rules out forming the representing type at an ordinary
variable. The more general context division and modal elimination
calculus in [LICSModes](../LICSModes/) is separate. Connecting the
two requires handling flat assumptions in open contexts.

## Results

* [Mate](TriangulatedSyntax/Mate.lean) extracts a transpose and its
  equation at any closed map. [Triangles](TriangulatedSyntax/Triangles.lean)
  checks paths for both round trips on modal function types. The
  left path computes on its two endpoints by `startLeft` and `endLeft`.
* [Witness](TriangulatedSyntax/Witness.lean) uses the homotopy fiber
  of R(Σ f : Xᴵ, P f) → R(Xᴵ) over the unit at x. The type of the
  result is U(max i j) for X in Uᵢ and P valued in Uⱼ. In particular
  transposing a small test on U₀ gives a U₁-valued test. There is
  no resizing step. Witnesses survive this operation.
* [Transpose](TriangulatedSyntax/Transpose.lean) types the candidate
  S and its underlying family. [Shapes](TriangulatedSyntax/Shapes.lean)
  constructs a two-triangle walking isomorphism by three pushouts and
  checks the locality, Segal and Rezk tests.
  [Local](TriangulatedSyntax/Local.lean) uses the full boundary path
  and checks the relative horn restriction.
  [Classifier](TriangulatedSyntax/Classifier.lean) forms the Σ with
  fields simplicial, Rezk, twice-transposed inner test and transposed
  coherent local lifts. The final two fields occur at indices two and
  three under the preceding fields. `objects_typed` derives its family.
* [Gluing](TriangulatedSyntax/Gluing.lean) checks directed gluing,
  the distinguished edge and the computation of its endpoint values
  for a varying family of maps. [Applications](TriangulatedSyntax/Applications.lean)
  types both total spaces and both projections for diagrams over a
  variable base, using [Total](TriangulatedSyntax/Total.lean).

## Remaining comparisons

These are derivations of formation, terms and the indicated paths.
The code for Cat still needs propositional fibers, universal
cocartesianness, directed univalence and the category laws. S needs
the analogous covariance and classification proofs. In particular
the dependent equivalence of Lemma 10, the horn comparisons,
Theorem 26 and Lemmas 31–32 cannot be inferred from type formation.
The internal total-space map still needs to land in the slice with
its endpoint identification. The comparison with external straightening
also requires identification of its action on diagrams and edges.

`Checks.lean` audits the axioms of all local declarations and freezes
the lists of judgment rules, basic symbols and expression constructors.
There are no imports of HCFP, external classifiers, straightening,
or a signature declaring S or Cat. A separate cubical soundness
argument is needed for these derivations.

## Induction beyond the formation fragment

[Primitives](TriangulatedSyntax/Primitives.lean) specifies dependent
elimination for the actual pushout, binary sum and propositional
truncation. The pushout path is shared across all motives in the
chosen universe. Its action on a dependent section uses J twice,
first for transport and then for action over a path. The canonical
restriction map includes this action. Its fibers specify propositional
computation on the entire boundary.

`Basic.early` keeps these three packages out of `Has`, which lacks J.
[FlatParameters](../FlatParameters/) checks their signatures at every
common level and uses them as object-theory primitives in `Judges`.
The [experiment](../../experiments/DependentPushout/) distinguishes
these declarations from a construction of their interpretations.
