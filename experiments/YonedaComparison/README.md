# RS 9.1 through a checked fragment

For an ordinary category `C`, object `i` and covariant set-valued functor
`F`, the value at the identity determines a unique transformation
`C(i,–) ⟶ F`. The two inverse laws used in this application come from two
short proof scripts. Each script gives both an internal RSTT path and a
strict equality of operations on sections. Identifying the operations on
ordinary nerves then gives the ordinary theorem.

## Use from Lean

```lean
import YonedaComparison

open RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.YonedaComparison
open Geometric NerveYoneda NerveYoneda.Family

example {C : Cat} {i : C.Obj} (F : Family C) (a : F.obj i) :
    ∃ g : NatMap (represent i) F, g.app i (Between.id i) = a :=
  let ⟨g, e, _⟩ := OnNerves.exists_unique (F := F) a
  ⟨g, e⟩
```

`OnNerves.ext` compares two transformations by evaluating them on this one
arrow. `OnNerves.evaluation_inverse` and `OnNerves.inverse_evaluation` use
the concrete functions from `NerveYoneda.Yoneda`. These statements have
no remaining RSTT or display hypotheses. They use the local ordinary
category library, with separate universes for objects, morphisms and
values. An adapter to mathlib remains future work.

## What the scripts certify

* [Action](YonedaComparison/Action.lean) follows the raw expression
  `Segal.action c f u`. Its three leaves are covariance evidence, a
  fixed-boundary arrow and an element at its source. The spine opens the
  arrow, pairs the line with the element, applies covariance, selects the
  center and takes its endpoint. A strictly unique lift supplies the
  center as an actual extension term. `Local.natural` checks reindexing
  in the parameter object. `Local.endpointTerm` in
  [Laws](YonedaComparison/Laws.lean) also compares this calculation
  with the endpoint evaluator from SimplicialModels.
* [Code](YonedaComparison/Code.lean) and
  [Meaning](YonedaComparison/Meaning.lean) give a typed fragment indexed
  by Foundation terms. `Code.typed` builds a derivation after any typed
  ordinary instantiation of the slots. Ordinary abstraction and
  application act on global values. The dependent pair of binders for
  an object and a based arrow uses the universal arrow. A family map is
  a section over the whole based arrow object. `Code.send_at` computes
  the open body after restriction along any generalized arrow, including
  nonconstant parameters.
* [Programs](YonedaComparison/Programs.lean) uses the actual raw
  `Segal.Yoneda.evid`, `send` and `yon` as indices. Their interpretations
  are obtained by evaluating their syntax. For the two composites the
  formal slots hold a point, covariance evidence and one input.
  `Program.params` instantiates these in syntax. The geometric
  assignment `Program.args` uses a point of a bisimplicial set, a strict
  display over it and a value or a section.
* [Script](YonedaComparison/Script.lean) shares `computeProof` and
  `recoverProof` between `Script.internal` and `Script.strict`. Both
  interpreters verify β for the two abstractions, application of a
  function to a path, transitivity and two derived steps. The identity
  step uses endpoint computation and transport of an identity. The
  recovery step packages component comparison and extensionality.
  Internally `computePath` uses covariance alone and `recoverPath`
  uses covariance and weak function extensionality. The
  [direct proof](../../formalization/Foundation/Foundation/RSTT/Simplicial/Yoneda/DirectYoneda.lean)
  applies a family map to the rows of the connection. Geometrically,
  restricting the contraction of the based arrow object produces the same
  type of lift. `Program.internalInverse` assembles the internal paths into
  inverse maps. `Program.internalEquiv` derives contractibility of the
  fibers of evaluation. In the strict interpretation, uniqueness of a
  lift determines its endpoint. Equality at the generic arrow
  gives equality of sections. Strict recovery works over any base
  admitting the stated display data.
* [Comparison](YonedaComparison/Comparison.lean) reuses the comparison
  maps of LiftsComparison and proves their needed equations separately.
  Pullback at the identity gives the distinguished point. Naturality of
  transport and shortening the universal arrow give the round trip on
  the based arrow object. Restriction to the ordinary cone and
  `id ≫ f = f` give the round trip on the category of elements.
  [Ordinary](YonedaComparison/Ordinary.lean) compares both operations
  before applying the strict interpretation of the scripts. The
  encoding of transformations and the point comparison reflect equality.

## Assessment and limits

The shared scripts check which programs and proof steps produce the
ordinary equations. The two derived steps are separately justified
macros. Both proofs of the component comparison shorten a based arrow
using the connection. Neither assumes the base is Segal. The package
does not interpret the raw proof term of `theorem91` or arbitrary
Foundation derivation trees.

The base type, dependent family and external evidence receive specified
assignments. There is no construction of a model of every ambient context
or proof of independence of arbitrary typing derivations. Strict covariance
gives unique lifts as equalities of sections. General contractibility,
unrestricted dependent products, path induction, universes and relative
function extensionality still need their own semantic treatment. This
result supports transfer for the displayed program and proof fragment.
General relative soundness and comparison in a Reedy model remain open.

## Checks

Run `lake build` and `lake env lean Checks.lean` here. The checks include
the application above, a namespace-wide axiom audit allowing only
`propext` and `Quot.sound`, and a transitive dependency check starting
separately at `Program.internalEquiv` and `OnNerves.exists_unique`.
This follows definition and proof bodies and requires both scripts in
each result. It checks the connection argument on the internal side
and the endpoint computation on the ordinary side. It rejects dependencies
on the listed earlier internal, geometric and ordinary inverse laws. The separate
comparison is important because earlier proofs of the representable
comparison themselves used geometric Yoneda laws.
