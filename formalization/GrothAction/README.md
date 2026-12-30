# Interpreting RS §8 on a space of transformations

Given any simplicial set B at level `u+1` and any two diagrams F and G
from B to `HigherToposTheory.spaces.{u}`, the comparison below is a
geometric weak equivalence.

```lean
import GrothAction
open CategoryTheory LeanFormalizations.Quasicategories HigherToposTheory
universe u

example {B : SSet.{u+1}} (F G : B ⟶ spaces.{u}) :
    simplicialGeometricWeakEquivalences
      (diagramRightMappingToSections pointedSpacesProjection F G
        leftFibrations_pointedSpacesProjection) :=
  RSTT.Simplicial.GrothAction.diagram_weak F G
```

The source is the right mapping space of the two diagrams. The target
is the space of sections of the family for G pulled back to the total
space of the family for F. The proof has no quasicategory assumption
on B and no representability assumption on F or G.

## The intermediate map

The argument compares both HCFP's map and the geometric map of
[DiagramTransport](../../formalization/DiagramTransport/) with the
interpretation of the **same** RSTT term. Write a and b for bisimplicial
code diagrams lifting the encodings of F and G. They exist for every
F and G. The Lean namespace is `RSTT.Simplicial.GrothAction`.

[Value](GrothAction/Value.lean) accepts a map s from an arbitrary
simplicial parameter K to the space of arrows with fixed diagrams a
and b. The parameter for the open derivation is the entire row of the
family for a times K. Its generic point supplies the input to transport.

1. `legal` verifies the environment in the open Reedy model of
   [GrothSyntax](../../formalization/GrothSyntax/). The covariance variable
   is supplied by the left fibration property of the generic family.
2. `finish` and `targetName` read the target code and its fiber from the
   input line. `denotes` interprets the ordinary derivation of
   `Groth.out`, the term of `Covariant.act`. It supplies a semantic
   section `result a b s` of that fiber.
3. `existsReading` uses `Groth.transport` to interpret the chosen lift
   on the horizontal interval. `Reading.reads` uses uniqueness of
   evaluation to identify its endpoint with the denotation in step 2.
   Thus the endpoint is independent of which *realization of the term*
   supplies the lift.
4. The row of this result defines the entire section map `value a b s`.
   `motion` gives a simplicial homotopy from it to the geometric action.
   The two lifts have the same projection and initial point.

[GrothAction](GrothAction.lean) takes K to be the full right mapping
space of F and G. The map s is `Real.base`, obtained by encoding diagrams
and passing to the cylinder presentation. Two comparisons now apply.

* `value_weak` uses `motion` and the geometric weak equivalences
  `Real.base_weak` and `Real.motion_weak`. The latter uses the directed
  univalence theorem with fixed endpoints.
* `comparison` compares HCFP's chosen prism directly to the lift of
  the RSTT term. The resulting homotopy is in the space of sections.
  The two choices of lift may differ.

The isomorphism `Real.out` changes presentations of the source family
and the coefficient space. `interpreted` returns the RSTT action in
HCFP's original target. `interpreted_run` recovers its literal evaluation
on the whole parameter. `original` gives a homotopy from the actual HCFP
map to `interpreted`. The weak equivalence `diagram_weak` follows from
this homotopy and `interpreted_weak`.

## Scope and audit

This comparison uses two open type symbols and a semantic value of the
covariance hypothesis. It requires neither a closed universe term nor
a new rule in RSTT. Homotopies are constructed for whole simplicial
parameters. A choice of prism fillers strictly preserving composition
as the diagrams vary would require additional data.

Run `lake build` and `lake env lean -j1 Checks.lean` in this directory.
[Checks](Checks.lean) audits all declarations of the package. It traces
the proof of `diagram_weak` through the §8 action, open soundness,
both comparisons, directed univalence and the geometric action. It
excludes the earlier `DiagramTransport.diagram_weak` and
`DiagramTransport.Real.comparison`, the comparison through
`Groth.Bridge.comparison`, `SpaceBridge.inducedEvaluation` and the
listed external Yoneda full faithfulness and evaluation theorems.
The dependency traversal includes opaque proofs and private declarations.
