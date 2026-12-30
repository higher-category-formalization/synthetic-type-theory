# Interpreting the Rezk predicate at concrete parameters

Run `lake build` and `lake env lean Checks.lean` here. The namespace is
`RSTT.Simplicial.Split.RezkExamples`. The direct dependencies are
[RezkGeometry](../RezkGeometry), [SpaceClassifier](../SpaceClassifier)
and [FamilyTransfer](../FamilyTransfer).

The declarations used by the examples live in the same package.
The [ModalFin](../../experiments/ModalFin/) pilot still builds the
finite diagram calculations against Lean and Std alone. [FinTransfer](../../experiments/FinTransfer/)
compares those computations with ordinary transport. [ClassifyingDiagram](../../experiments/ClassifyingDiagram/)
realizes a small category by the coherent nerve of its nerve, retaining
isomorphisms in the vertical direction. [FiniteApplications](../../experiments/FiniteApplications/)
computes the source and edge tests on that presentation.

## The open declaration

[Core](RezkExamples/Core.lean) assigns a Reedy fibrant object to the
single free type of the §10 development. `RealizesRezk h` asks for a
value of the actual split family obtained by interpreting the formation
derivation of the internal Rezk predicate. For an HCFP simplicial space
Y the comparison is

    RealizesRezk (reedy h) ↔ IsCompleteSegalSpaceSpec Y

where h is a proof of Reedy fibrancy. `comparison` applies
`Classified.rezk_iff` and the proved equality
`External.Native.presented Y : obj (dataOf Y) = Y`. A closed value can
be pulled to any parameter object by `atParameter`. This is semantic
inhabitance for the given assignment. It does not provide a derivation
that every free type is Rezk.

The object `DirectedUniverse.Spaces.{u}` classifies small left fibrations.
Its ambient level is u + 1. The proof `spaces` uses the classifier's
own completeness theorem in split coordinates. The classifying diagram
of any small category is another instance by `ordinary`. The applications
`skeleton` and `allPointed` test finite pointed sets at levels zero and
one, respectively.

## Discreteness and inverses

Use `theorem1010` directly on an HCFP simplicial space. This interface
applies the two transferred implications at the split presentation and
rewrites the result back to the original object.

```lean
import RezkExamples.Ordinary
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open RSTT.RezkComparison RSTT.Simplicial.Split

example {Y : BisimplicialSet} (h : IsReedyFibrant Y) :
    Groupoidal.DiscreteTest Y ↔
      IsCompleteSegalSpaceSpec Y ∧ IsGroupoid (rowZero.obj Y).HomotopyCategory :=
  RezkExamples.theorem1010 h
```

[Ordinary](RezkExamples/Ordinary.lean) compares three internal predicates
on the classifying diagram of a small category C with `IsGroupoid C`.

| Interpreted predicate | Comparison |
| --- | --- |
| Discreteness | `discrete` |
| Rezk and every arrow invertible | `group` |
| Inverse data for every arrow | `allArrows` |

The latter comparisons use both transferred implications of RS 10.10.
The ordinary criterion in `FiniteApplications` also uses the independent
geometric proof. The audit excluding dependence on the geometric proof
applies to [the transfer theorem](../RezkGeometry/Checks.lean) itself.
`groupoid` supplies positive examples with possible nonidentity loops.
The finite pointed examples satisfy the Rezk predicate and fail the
other two tests of discreteness and universal invertibility. The
obstruction is already visible in the binary fold.

## A directed edge in the classifier

[RezkExamples](RezkExamples.lean) constructs an edge in the classifier
for every universe level u. The family supported at the final vertex
of the horizontal interval has empty source and singleton target. The
Reedy horn lifts come from the endpoint inclusion. For the left-fibration
test, a monotone map to the interval starting at the final vertex must be
constant there. `Witness.final_pass` proves these conditions and
`Witness.arrow` classifies this family after lifting its small presentation.

A reverse edge would transport the section at the final vertex to a
section at the initial vertex by `DirectedUniverse.Action.value`. Pulling
back through the classification would give a point of the empty fiber.
`Witness.reverse` extracts exactly such a reverse edge from any section
of the finite bi-inverse evaluation, using the 12-side of its left triangle.
Thus `spacesDistinction` combines the interpreted Rezk witness with proofs
that neither the interpreted discreteness predicate nor the predicate of
universal invertibility has a value at this parameter. The edge
restriction fails the trivial fibration test by
`Witness.noLifts`, and `Witness.notKan` shows that the zero row is not Kan.
The classifier of spaces as a whole carries directed maps even though
its codes classify space-valued families.

All five module trees are checked for axiom dependencies beyond `propext`,
`Classical.choice` and `Quot.sound`. The checks also trace the applications
through the interpretation, the geometric comparisons, and the concrete
counterexamples.
