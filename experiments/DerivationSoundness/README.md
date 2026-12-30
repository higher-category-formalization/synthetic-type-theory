# Derivation soundness by coordinates

Stable modules now re-export [Foundation.Semantics.Descent](../../formalization/Foundation/Foundation/Semantics/Descent/).
The concrete examples, reduction and tracking remain here. The
[geometric pilot](../GeometricDescent/README.md) uses these results.

This experiment factors a relative soundness proof for the entire
ordinary calculus in Foundation (system C). It uses the actual syntax
and the classifying category of `../AbstractSoundness`. The target
is an arbitrary CwF. The [concrete Reedy instance](../../formalization/ReedyModel/ReedyModel/Evaluation/Current.lean)
uses the same equations with paths preserving monic displays.

## Input and output

Start with `Coordinates T M`. It assigns objects to raw contexts, including
their well-formedness trees. It gives a map to the base, a projection for
each declaration, a type for each formation tree and a typed term for
each typing tree. An unannotated expression has no standalone denotation.
A base action respects the two point comparisons of C.

Given the equations below, `Coordinates.Equations.laws` proves that all
type and term coordinates respect the judgmental equalities of C.
`L.laws.functor` acts on the quotient of all mixed substitutions and
preserves comprehension up to the representing property.
`DisplayFunctor.cartesian` derives preservation of display pullback
squares. A `Realization` and classifiers for every type follow.
`Coordinates.Equations.realization` checks that interpreting any derivation
through the resulting classifier recovers its original term coordinate.

There is no assumption of a functor on mixed substitutions, a comparison
of chosen context extensions, or a realization of the quotient. The
target must still supply the following substantial input.

- `Basic` represents the empty ordinary context over the base and each
  one-step extension at arbitrary external test objects. It gives typing,
  agreement for different trees of the same literal type or typing
  judgment, and conditional reindexing. The latter says that if a map
  acts correctly on the base and the variables then it acts correctly
  on each type and typed term. Existence of such maps is proved.
- `Coherent.convert` compares occurrences of the same expression at
  convertible types when their interpreted types are already equal.
- `Covers` requires uniqueness of sections over an empty base, separation
  on a cover within one fiber, and computation upon restriction to
  each of the two faces of a compatible amalgamation.
- `Equations` gives local congruence for type formation, abstractions and
  based J, and the computation, boundary and uniqueness equations for
  the corresponding operations. These conditions concern coordinates
  of actual syntax trees. Constructing those coordinates from geometric
  operations and verifying reindexing are separate obligations.

## Derived steps

| Module | Result |
| --- | --- |
| `Coordinates` | Recursion over a dependent telescope constructs the unique map realizing a mixed substitution. Units, composition and projections follow from its action on coordinates. |
| `Structural` | The maps agree when the base agrees and term coordinates agree in each left fiber. The induction on prefixes supplies semantic equality of the two types needed for conversion. This proves (2.2), pointOn with the full dependent telescope, and substitution for equality including (*) below a suffix. |
| `Cut`, `Congruence` | Semantic cut into arbitrary types and terms yields congruence for reflexivity, application, pairing, projections and shape evaluation. Pairing uses a two-variable dependent telescope. |
| `Covers` | Reindexing discharges a branch assumption already entailed in the ambient base. Separation proves the Figure 3 uniqueness and congruence rules from the two local computations. |
| `Inversion`, `Motive` | Syntactic inversion through transitivity and symmetry recovers both open codomains. A strengthened semantic induction remembers codomain equalities over the left declaration. Thus J compares motives under both binders without an injectivity hypothesis on semantic dependent products. |
| `Equations`, `Soundness` | One induction over the full five-judgment family proves descent for all equality trees. The other three cases already carry their target coordinates as input. |
| `Functor` | Quotient action, classifier, display pullback preservation and recovery of the term coordinate. |

The theorem permits all well-formed open contexts. It does not add
internal universes or type variables to the current syntax. The external
operation assigning a geometric family to an extra free type parameter
would require a corresponding extension of the coordinates.

## What independence of typing trees requires

`Coordinates.criterion` in `Descent/Criterion.lean` factors exactly the
two tree-independence requirements of `Basic`. The following equivalence
holds even before any assumption on the target's reindexing equations.

```text
TreeIndependent D ↔ Heads D ∧ Ambiguity D ∧ Formations D
```

- `Aligned` compares two typed observations after arbitrary conversions
  to a common literal target. `Casts` requires identity and composition of
  these conversions. `Heads` includes these laws and compares corresponding
  head constructors given aligned immediate term inputs. `Formations`
  makes the analogous requirement on formation trees.
- `Heads.compare` in `Descent/Independence.lean` strips conversions by
  induction on the sizes of both trees. Comparison of lambda bodies
  can increase the size of the right tree through context conversion,
  while decreasing the size of the left tree. The annotation of J
  fixes even its basepoint because weakening is injective.
- For application, either projection and shape evaluation, compare the
  hidden types first. If they are judgmentally equal, use induction. The
  residual obligation `Ambiguity` concerns only the case with a proof of
  their nonconvertibility. The case split is classical. It does not yield
  a conversion algorithm.
- Conversely every one of these requirements follows from independence at
  literal typings. Thus the criterion separates the hard local cases without
  assuming a principal type property.

`Descent/Examples.lean` realizes all four exceptional cases over every
well-formed context. Put `i = λx.x` and `u = unit`. The terms
`(λ_.u) i`, `fst (u, i)` and `snd (i, u)` admit the two hidden
assignments to `i` at types `1 → 1` and `(1 → 1) → (1 → 1)`.
Evaluating the constant unit section over the full unit cube can hide
an empty or a full boundary. Inversion rules out equality of the
intermediate types in each example. Both derivations reduce to unit.
These examples establish ambiguity of the hidden syntax. They give
no counterexample to coherence of a particular semantic model.

## Locating the remaining ambiguity

`Rigid.unique` proves uniqueness up to judgmental equality for variables,
unit, annotated J, and any sequence of eliminations starting from such
a head. No uniqueness assumption is needed on the arguments of an
application. The proof recovers the result type of each elimination
beneath arbitrary conversions. For example the second projection uses
the recovered codomain equality at the same first projection.

`Frontier` and `Spines` give a second criterion. Follow the subject of
each projection or shape evaluation and the function of each application.
In every incomparable case this spine reaches one of the following.

1. A β step for ordinary application, projection or shape evaluation.
2. A Figure 3 disjunction elimination with a cover of the current base.
3. An abort with a proof of contradiction on the current base.

`Reduction` proves that case 1 has a common syntactic step and that
case 2 has such a step on each face. `Step.subject` produces a
judgmental equality to that reduct at **each** original typing, including
conversion of a dependent second projection. This restricted reduction
relation does not attempt to compute all judgmental equalities.

`Tracking` tests a possible next proof of semantic coherence.
`Computes` asks that each typing tree have **some** tree for the reduct
with the same observation. This property already follows from the full
equations, and can instead be tested directly on a proposed evaluator.
`Computes.back` propagates independence backwards along a step.
`Heads.examples` proves independence for all four examples above using
only the local head and computation laws. It has no ambiguity or global
independence premise.

Using only the preceding results would still require comparing the chosen
reduct trees, establishing the restriction equations on the two faces,
and handling arbitrary nested spines. No normalization, decidability,
or unconditional interpretation of C in Reedy fibrations follows here.

## Stage 1 review — from four examples to all typed spines

The new argument uses the existing syntax of system C. Keep the motive
of J. An application, projection or evaluation can still have two
incompatible hidden annotations. Retaining the typing trees as certificates
suffices for the following comparison.

1. `Access.fundamental` erases types to arities. For every point assignment
   and every reducible ordinary assignment, a well-typed term is reducible.
   The closing substitution uses unit as a dummy variable at every arity.
   It serves only to measure descent. No RSTT typing of this substitution
   is asserted.
2. `Access.termination` gives accessibility for the union of the immediate
   children needed by the comparison and the spine contractions. Both
   branches of a disjunction count as contractions, even without a proof
   of the corresponding face. This handles descent after a face change.
   The proof uses one typing. It does not equate the simple types inferred
   by two different typings. It omits η, J computation and general
   reduction under arbitrary contexts.
3. `Coordinates.Local.independent` uses this order outside the two
   conversion inductions. A common reduct may have different witness
   trees on the two sides. On a cover use one reduct per face.
   This removes the entire residual spine comparison from the premises.
   Matching heads, formation compatibility, existential computation,
   cover detection and the empty face remain model obligations.
4. `Step.reindex` transports every old step through a mixed assignment.
   `Examples.newRedex` tests the reverse hazard. Substitution for a rigid
   variable creates the ambiguous application. Reapply accessibility to
   the resulting typing rather than assuming its height decreased.
5. `Faces.localLaws` derives local descent from tracked restrictions,
   separation in a common fiber and the empty face. After independence,
   `TreeIndependent.pull` and `pullType` identify arbitrary tracking
   witnesses with canonical reindexing.

For a new signature the remaining test is to construct the witnesses
directly in the target. In the current grammar the geometric pilot
uses a separate uniqueness proof based on subterminal fibers.
Using `Equations.computes` or `Basic.facesEq` as input there would
presuppose the independence that these lemmas are meant to establish.

## Check

Run in this directory.

```sh
lake build
lake env lean Checks.lean
```

The audit traverses every declaration in `RSTT.Descent` and rejects
axioms beyond `propext`, `Quot.sound` and `Classical.choice`.
