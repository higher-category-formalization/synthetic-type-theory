# Families and Proof Transfer on ordinary nerves

This package compares two operations on covariant families, transport
and evaluation at the identity. The concrete family of finite pointed
sets exercises both comparisons. The only dependencies are
[Foundation](../Foundation) and
[Diagrams](../Diagrams).

Run `lake build` and `lake env lean Checks.lean`. The latter scans declarations
by defining module and follows the proof dependencies of the main results.
The expected axiom set is contained in `propext` and `Quot.sound`.

## Public imports

| Import | Main interface |
| --- | --- |
| `FamilyTransfer.Covariant` | Dependent arrows and lifts of the initial face, §8 transport and the based arrow display |
| `FamilyTransfer.Nerves` | Discrete opfibrations, elements of set-valued functors and natural transformations |
| `FamilyTransfer.Yoneda` | Evaluation, its inverse and the two interpretations of the §9 proof scripts |
| `FamilyTransfer.FinStar.Core` | Finite pointed sets, with only `Simplicial.Nerve` as a dependency |
| `FamilyTransfer.FinStar` | Transport and Yoneda for the underlying functor on the skeleton |
| `FamilyTransfer` | All of the above |

```lean
import FamilyTransfer.Yoneda

open RSTT.Simplicial.Transfer YonedaComparison
open Geometric NerveYoneda NerveYoneda.Family

example {C : Cat} {i : C.Obj} (F : Family C) (a : F.obj i) :
    ∃ g : NatMap (represent i) F, g.app i (Between.id i) = a :=
  let ⟨g, e, _⟩ := OnNerves.exists_unique (F := F) a
  ⟨g, e⟩
```

Ordinary category objects, arrows and family values can live in different
Lean universes. `NerveYoneda.Between` wraps a morphism of `Transfer.Cat`
with its source and target equations. `Families.Covariant` provides the
strict display API and `Families.LiftComparison` identifies its operations
on ordinary nerves.

## How the comparisons work

1. [Geometry](FamilyTransfer/Geometry/Recognize.lean) recovers an
   ordinary functor from a nerve map by reading vertices and edges.
   The long edge of a single triangle proves preservation of composition.
   The [vertical composition](FamilyTransfer/Geometry/Vertical.lean)
   proof uses a chosen inverse to the strict Segal restriction and a
   two-triangle cover of a square. These arguments require only the
   indicated low-dimensional shapes.
2. [Lifts](FamilyTransfer/Lifts/Lifting.lean) compares the start map of
   Appendix A.29 with the extension display over the initial endpoint.
   An inverse gives unique lifts over arbitrary bisimplicial parameters.
   [Nerves](FamilyTransfer/LiftsComparison/Nerves.lean) characterizes
   this condition for maps of ordinary nerves by discrete opfibration
   data. [Elements](FamilyTransfer/LiftsComparison/Elements.lean)
   computes transport for the display of a set-valued family at the
   first vertex of each parameter simplex.
3. [Yoneda programs](FamilyTransfer/YonedaComparison/Programs.lean)
   are indexed by the actual Foundation expressions. The two
   [scripts](FamilyTransfer/YonedaComparison/Script.lean) are interpreted
   internally as paths and externally as equalities of operations on
   sections. Internally, recovery uses weak function extensionality.
   In the strict interpretation, equality at the universal arrow
   determines a section. [OnNerves](FamilyTransfer/YonedaComparison/Ordinary.lean)
   compares both operations before transferring the inverse laws.
   The checks reject any dependency of these results on the older
   assembled Yoneda inverse laws.

## Finite pointed sets

`FinStar.C` is the ordinary skeleton with objects n and all pointed
functions on `Fin (n+1)`, with basepoint zero. The equality
`FinStar.representable` and its converse identify the underlying family U
with Hom(⟨1⟩, –). Every element x, including zero, is named by the map
sending 1 to x.

- [Transport](FamilyTransfer/FinStar/Transport.lean) computes lifted
  simplices and their endpoints, along with identity, composition,
  parameter reindexing and base change. `evaluated_endpoint` runs the
  closed endpoint term on a lift over f starting at x and obtains the
  constant section at f(x).
- [Yoneda](FamilyTransfer/FinStar/Yoneda.lean) identifies the evaluation
  program with evaluation at the non-basepoint 1 of ⟨1⟩. The resulting
  bijection sends a natural transformation U → F to an element of F(⟨1⟩).
  `lift_is_yoneda` compares §8 transport from x with the §9 inverse
  applied to the composite of the name of x and f.
- [Examples](FamilyTransfer/FinStar/Examples.lean) computes transport on
  the transposition, two projections and fold. Precomposing by the
  transposition exchanges the projections and fixes the fold. The
  transferred recovery law implies that identity and the constant
  basepoint map exhaust the natural endomorphisms of U.

## Assessment and limits

The [original experiment](../../experiments/FinTransfer) tested these
calculations before the signature migration. The first build of this
package against Foundation `5162c1b` checked 1,810 declarations, the
independence of both Yoneda proofs from the assembled inverse laws, and
six dependencies in the Fin_* examples. This extraction keeps the
mathematical declaration names and gives the modules a single root.
The checked internal Yoneda proof accepts arbitrary lists of signature
arities. The independent [typed diagram evaluator](FamilyTransfer/Typed/Syntax.lean)
uses the bare simplicial language and an arbitrary external atom with
explicit term certificates. The comparison verifies two programs and
their designated proof steps. General relative soundness and independence
of arbitrary derivations require separate arguments.

The ordinary nerve is vertically constant. The
[comparison with the classifying diagram](../RezkExamples/FinTransfer/Bridge.lean)
proves that a vertical loop given by the transposition lies outside its
image, even though the comparison of ordinary categories is fully faithful
and essentially surjective. No Reedy fibrancy, completeness, or comparison
after completion is inferred here. The classifying diagram stays outside
this package, as do internal directed univalence and any chosen model of
the universe of spaces.
