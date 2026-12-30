# Open type parameters and relative soundness

> **Historical experiment.** The generator uses earlier Git trees that are absent from this snapshot. The regeneration instructions and results below document the original run.

[RS v5, 5.5–5.6](https://arxiv.org/pdf/1705.07442v5#page=25) · [Structural experiments](../Parameters/README.md) · [Graph semantics](../Semantics/graph.md) · [Research goals](../../research-goals.md)

An ordinary Lean family `Y : X → Type w` can be supplied to the same
open derivation at any `X : Type v`. Either the base or a fiber can
be empty. One result is the following Lean application, checked in
[Checks.lean](Checks.lean).

```lean
import OpenModels

open RSTT RSTT.Simplicial RSTT.OpenSemantics.Graph
universe u v w

noncomputable example {M : Interpretation.{u} sig} (ok : M.Models theory)
    {X : Type v} {Y : X → Type w}
    (h : ∀ x, Inverse (Transfer.hornRestriction ok (Y x))) :
    Inverse (Transfer.hornRestriction ok ((x : X) → Y x)) :=
  Instance.restrictionProduct ok X Y h
```

For each `x`, the hypothesis gives a two-sided inverse to restriction
of functions from the points of Δ² to those of Λ²₁. The result gives a
two-sided inverse for functions with values in the dependent product.
The construction interprets the internal proofs of 5.5 and 5.6.
`Instance.restrictionProduct_at` proves that this particular inverse
computes pointwise. `ShapeDisplay.product` and `ShapeDisplay.product_at`
give the shape-indexed version.

## Build and provenance

From this folder, in a checkout containing the two commits below, run
with Git, Python 3.10 or later and the pinned Lean 4.36.0 toolchain.

```sh
python prepare.py
lake build
lake env lean Checks.lean
```

[prepare.py](prepare.py) regenerates the ignored `generated/OpenCopy/`
from Git. The C syntax, structural proofs, Segal results through 5.5
and 5.8, and graph interpretation come from `8ccb3ed`. From
`012a1ca` the script adds only the four files for 5.6
(`ShapeExchange`, `Products`, `ShapeProducts`, `Explicit`). The generated modules
share Foundation's cube, tope and shape imports. The ordinary syntax
and the interpretation have separate namespaces.

- [Syntax.patch](Syntax.patch) adapts the external symbols of the
  Parameters pilot to system C. It retains `pointOn`, (*) and J.
- [Graph.patch](Graph.patch) extends the graph interpretation with parameters and supplies the cases of the soundness and
  size arguments. The only material retained from `Semantics.Relative`
  is its ground set and generic environment operations.
- [Checks.lean](Checks.lean) checks the selected system and traverses the
  axiom dependencies of declarations under the copied namespaces. The
  syntactic audit allows `propext` and `Quot.sound`. The semantics audit
  additionally allows `Classical.choice`.

## Parameters and substitution

Each index `i : Nat` names a type `Xᵢ` and a unary family `Yᵢ`.
`domainF` forms `Xᵢ` in a well-formed context. `fiberF` forms
`Yᵢ(a)` from `a : Xᵢ`. `displayEq` acts on judgmental term equality.
These rules introduce no closed inhabitants and no internal codes.
[Atoms](OpenModels/Atoms.lean) assigns disjoint observation tokens
to input elements and to fiber elements tagged by their input. Unit has
its own pointed carrier. The convenience assignment `assignLift` uses
`ULift` at the maximum of the two parameter levels. Each chosen
interpretation of the interval has its own level `u`.

`Graph.sound` proves validity for all derivations of the extended C.
The new conversion case uses literal equality of input observations
at a related pair of stores. In particular the output relation for
`Yᵢ(a)` depends on the input and respects the store relation.
The previous size cover and small-demand fullness proofs replay for
the new grammar. [Reindex](OpenModels/Reindex.lean) handles a typed
point substitution together with a simultaneous ordinary substitution.
`valid_pull` preserves related stores, including the dependent suffix.
`State.pull_id` and `State.pull_comp` give the laws on assignments.
`rel_pull` and `term_pull` give equalities of relations and raw
observations. `fiber_pull` gives equality of quotient types, and
`interpret_pull` gives heterogeneous equality of the typed terms.

[Comparison](OpenModels/Comparison.lean) relates an external set to
the quotient of a partial equivalence relation (PER). The realization
function is total, faithful up to the PER, and covers each valid
representative. `Display.product` compares the actual ordinary
function space over the open family with the internal Π. Each graph
entry tests just the token naming its input. `Display.read_at` checks
the application operation on any representative selected from a class.
These facts work even for finite demands. Fullness at arbitrary higher
ordinary types still needs a separate argument.

## Transferring the two results

1. [Transfer](OpenModels/Transfer.lean) proves `commutes` for the
   actual restriction map. `toNative` applies the interpreted forward
   implication of 5.5 and transports both inverse equations. A semantic
   element of the interpreted Segal predicate suffices as input.
2. For the reverse implication, [Demands](OpenModels/Demands.lean)
   improves the earlier graph result. A horn has a vertex, obtained
   from the typed point (0,0). Outside the horn, an extension can copy
   the value at that vertex. This is a total operation on all functions
   on points. Its graph observes one token at a time. If restriction is
   injective, every extension is equal to this one. `Segal.fromInjective`
   uses these facts to realize `isEquiv`, then applies the internal
   converse of 5.5. `Segal.allDemands` and `Transfer.criterion` therefore
   cover both finite and arbitrary small demands. No fullness assumption
   for maps between large diagram spaces is needed for this result.
3. [Instantiation](OpenModels/Instantiation.lean) specializes this
   equivalence of inhabitance to `X`, `Y x` and `(x : X) → Y x`.
   The external theorem returns to the original Lean universes.
4. [Explicit](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Explicit.lean)
   abstracts over the local extensionality hypotheses of 5.6 under the
   generic horn. Both proofs originated in this experiment. The generated
   copy now reuses the same proof bodies as Foundation.
   [WeakFunext](OpenModels/WeakFunext.lean) realizes ordinary weak funext
   with a single graph extracting each contraction center. Shape products
   instead use the graph for 4.6 at the empty boundary.
5. [Products](OpenModels/Products.lean) and
   [ShapeProducts](OpenModels/ShapeProducts.lean) interpret the two
   derivations on semantic arguments. For an ordinary product, turning
   independent semantic witnesses into a section uses isolation of the
   domain. Tagged parameter inputs have that property for both kinds of
   demand. For an arbitrary formed domain `Products.all` uses small
   demands. For shape products one observation per point suffices.
   [ShapeDisplay](OpenModels/ShapeDisplay.lean) lets a variable diagram
   `b : K → X` vary the parameter as `Y(b(t))`. Taking `X` to be the
   semantic points of K and `b` the identity realizes every external
   point-indexed family, including on an empty shape.

[Examples](OpenModels/Examples.lean) uses the three-element interval.
The middle diagonal point lies outside the horn, so the transferred
Segal predicate is inhabited exactly for subsingletons. An empty base
passes the test. For the family over Bool with fibers Empty and Bool,
only the first fiber passes, yet the empty section type also passes.
The example distinguishes sufficiency in 5.6 from a converse. The same
models rule out generic closed inhabitants of the parameter, its section
type and its Segal predicate in this syntax.

## Data needed from a further model

A reusable interface should track the following separately.

- A point and face interpretation, shape restrictions, dependent
  contexts, and reindexing with identity, composition and substitution
  equations. The graph case interprets equal points on a face by
  equality after restriction.
- Parameter assignments stable under those restrictions, interpretation
  of derivations independent of proof trees, and the actual assumptions
  realizing each extensionality instance.
- Comparisons for the chosen mathematical objects, diagrams, evaluation
  and restriction. A map comparison and transport of its inverse laws
  are needed in addition to identifying the carriers.

The graph interpretation uses discrete sets with proof-irrelevant
paths. In particular the construction outside the horn has no automatic
naturality in a simplicial stage. A simplicial or Reedy interpretation
needs its own coherent diagrams and equivalence comparison. The present
proof supplies no such comparison with complete Segal spaces, internal
universe, resizing, univalence, or guarantee about Rzk elaboration.
