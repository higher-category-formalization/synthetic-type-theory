# A graph interpretation of the ordinary layer

[Research goals](../../research-goals.md) · [Lean entry point](Semantics/Graph.lean) · [Foundation rules](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derivation.lean) · [Earlier experiments](identity.md)

Import `Semantics.Graph` and open `RSTT.Semantics.Graph`. The theorem
[`sound`](Semantics/Graph/Soundness.lean) interprets every constructor
of the current Foundation derivation family C, including arbitrary
ordinary λ, ordinary β and η, dependent J, both point comparisons and
(*). It takes an interpretation of the point and tope signature,
proofs of its extra laws, a derivation and a valid assignment. The
ordinary rules are proved in the model. There is no restriction on which
rules may occur inside the derivation.

The models use partial equivalence relations (PERs) on sets of
observations. They have discrete identity types. The variant allowing
small demands represents all external dependent functions between the
interpreted fibers. The finite variant gives a precise example of what
can go wrong with that comparison. Both validate the same syntax.

## Why use graphs?

The [tree evaluator](Semantics/Relative.lean) has values for pairs and
sections, and a single stored result for an ordinary function. A tree
constructor holding arbitrary functions from the tree to itself would
violate strict positivity. The [typed calculation](Semantics/Typed.lean)
handles arbitrary functions at particular fibers. Recursion on raw
terms there faces a different problem. Ordinary λ carries no domain
annotation, and evaluating an application can involve an intermediate
type chosen by the typing derivation.

[Observations](Semantics/Graph/Observations.lean) gives one evaluation
of the raw syntax before choosing a typing. A graph is a predicate on
tokens. The token `arrow d t` in a graph f says that observing all
tokens in the demand d from the argument is enough to observe t from
the result. Thus

```
t ∈ app f x     iff   ∃ d, arrow d t ∈ f and d ⊆ x
arrow d t ∈ λF  iff   t ∈ F(observed d).
```

Here d ⊆ x means that every token indexed by d belongs to x. Abstraction
first reads its argument at the small input `observed d`. In
`term_approx`, each observation of the unrestricted result is forced
by a sufficiently large demand on one parameter. The application case
combines the demand for the function token and the demands for all the
argument tokens it uses. The λ case keeps the new argument fixed.
This proves `beta` for arbitrary raw bodies, with equality of graphs.
Ordinary η holds on the quotient. Untyped graphs can have different
tokens and still agree on every typed input.

## The five judgments

[Relation](Semantics/Graph/Relation.lean) defines the PER of A as
`rel ρ γ A`, with ρ the point assignment and γ the ordinary store.
For a fixed point assignment the theorem uses two related stores γ and δ.
This makes respect for representatives available inside dependent
applications, binders and conversions.

| Judgment | Semantic content |
| --- | --- |
| Context | Each declaration is formed over every pair of related assignments at the preceding prefix. `context` also works when the final context has no assignments. |
| Formation | `Good ρ γ δ A` checks the recursive formation conditions. `Good.stable` gives a PER and equality of relations over γ and δ. |
| Typing | Formation and relatedness of the two evaluations of the same raw term. |
| Type equality | Formation of both types and equality of their PERs. |
| Term equality | Formation and relatedness of the left evaluation over γ and the right one over δ. |

For Π, related graphs map related inputs to related outputs. The
codomain PER is taken at the left input. Its agreement with the PER at
the right input is part of the proof of stability. For a path type the
relation on proof values holds precisely when the endpoints are related.
In [`based`](Semantics/Graph/Rules.lean), constancy of both applications
of J is valid because the motive's PER agrees at related endpoints and
path proofs. This discrete calculation does not resolve the
[groupoid obstruction](identity.md#what-the-annotation-preserves) to
erasing the motive in other interpretations.

[Substitution](Semantics/Graph/Substitution.lean) proves point and
ordinary reindexing on terms, relations and formation. In particular
the resulting graphs and PERs are equal in Lean. The [context
lemmas](Semantics/Graph/Context.lean) handle the lifted substitution
through the whole dependent suffix of (*). Shape-relative comparison
uses equality of points at this assignment on this face. The evaluator
observes sections at all points of their domain. Conditions outside the
domain do not enter the extension PER.

[`interpret`](Semantics/Graph/Carrier.lean) returns a class in the
quotient of a PER on its field. At a fixed judgment the two choices of
typing derivation give definitionally the same element by
`independent`. Conversion gives equality of quotient types by
`convert`, and a judgmental equation gives equality of elements by
`agreement`. The [function comparison](Semantics/Graph/Functions.lean)
checks evaluation of λ at arbitrary semantic arguments and compatibility
with application. The latter uses heterogeneous equality because one
target fiber uses a chosen representative and the other a syntactic
substitution.

## Function spaces and sizes

Let the point carrier have Lean level u, the pointed ground set level
v, and let ℓ = max u v. A demand has indices in `Type ℓ`. The tokens,
observation predicates and their quotients can live in `Type (ℓ+1)`.
[`Good.cover`](Semantics/Graph/Small.lean) constructs for each formed
type a family indexed in `Type ℓ` meeting every equivalence class.
`Cover.Small` is the quotient of those indices by the induced relation.
`include_shrink` and `shrink_include` give inverse laws for the comparison.
The Π step of the proof codes a graph by the output classes at the
domain representatives. Only realized codes are needed.

`Functions.evaluate` injects the interpreted Π into the Lean space of
dependent functions on the quotient. A sufficient condition for
surjectivity is `Isolated`. Every representative has a demand it meets
and every other typed value meeting the demand is in the same class.
A table of output representatives can then be read by testing the
argument using those demands.

- **Small demands** (`G.finiteOnly = false`).
  [`Good.isolated`](Semantics/Graph/Full.lean) proves the condition
  for every type of the present grammar. For functions, use one result
  test per domain representative and collect the application tokens
  witnessing all these tests. The cover keeps this demand small.
  `full_product` gives a unique representing class for every external
  dependent function. There is no finiteness hypothesis on the ground
  set or semantic interval.
- **Finite demands** (`G.finiteOnly = true`).
  [`Limits.missing`](Semantics/Graph/Limits.lean) uses the pointed set
  of natural numbers as the ground type. Every sequence has a graph.
  A functional testing equality with the constant zero sequence cannot
  have one. The response at zero would already hold for a sequence that
  changes outside the finitely many inputs inspected.

These calculations establish a size comparison for the interpreted
grammar. They supply neither codes for an internal universe nor chosen
classifying maps in Reedy models. Adding an ordinary type constructor
requires extending the induction for the small cover and isolation.

## Transferring particular proofs

1. [**RS 3.6**](Semantics/Graph/Triangle.lean). For every shape, packing
   and unpacking identify the interpreted diagram quotient with all
   functions from the semantic points to the interpreted target.
   `Triangle.equation` transfers the actual
   [`TriangleRetract.retract`](../../formalization/Foundation/Foundation/RSTT/Simplicial/TriangleRetract.lean)
   including its ordinary λ terms and internal equation. The functions
   are precomposition with the fold and restriction by
   `inclusion_at` and `projection_at`. More generally `retraction`
   and `inverse` apply to any judgmental retract and isomorphism.
2. [**RS 4.6–4.8**](Semantics/Graph/Extensionality.lean).
   `instance46` gives a single graph for all families, inclusions and
   assignments. It reads the center of the supplied contraction at each
   point. Boundary agreement follows from the contraction there. Thus
   the witness uses no choice of an output at an empty fiber. Applying
   the interpretation of `Relative.equivalenceRule` to this witness
   gives `Happly.iso`, an external two-sided inverse for the interpretation
   of (4.7). The same argument turning isEquiv data into an external
   inverse is available as `inverseOfRealizer`.
3. [**RS 5.5**](Semantics/Graph/Segal.lean).
   `Segal.action_eq` identifies the map in the theorem with actual
   restriction of functions along Λ²₁ ⊆ Δ². `Segal.inverse` applies the
   first internal implication of
   [`theorem55`](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Characterization.lean)
   to any *semantic* element of the interpreted Segal predicate.
   It returns an inverse with both laws for this restriction.
   Conversely, in the small-demand model,
   [`realizerOfInverse`](Semantics/Graph/Equivalence.lean) codes the
   centers of the fibers supplied by an external inverse. Applying the
   second implication yields `Segal.fromInverse`. The combined statement
   `Segal.criterion` is an equivalence of inhabitance propositions.

The [chain tests](Semantics/Graph/Examples.lean) explain the scope of
this last transfer. With a two-element interval all points of the
triangle already lie in the horn. The converse gives Segal evidence for
every interpreted type in the small-demand model. With a three-element
interval the middle diagonal point lies outside the horn. Two functions
can agree on the horn and differ there, so `Segal.collapse` forces
any two elements of an interpreted Segal type to agree. In particular
there can be no such evidence for the two-valued ground type.
The current unit syntax has introduction and formation only, so these
pointed sets are permitted. The singleton is the usual unit instance.

These examples show why validation in discrete sets leaves a separate
comparison problem for Segal spaces. The ambient functions here have
no higher coherence data. [RS Appendix A.3](https://arxiv.org/pdf/1705.07442v5#page=74)
uses a different interpretation and a Reedy trivial fibration condition.
The remaining work includes interpreting the rules in that model,
coherent choices for substitution, and identifying the interpreted
shapes, maps and equivalences there. A general theorem for arbitrary
comprehension categories would also need explicit hypotheses on
judgmental equality and the interpretation of raw syntax.

## Checks

Run `lake build` and `lake env lean Checks.lean` in this package.
The [audit](Checks.lean) traverses the imported
`RSTT.Semantics.Graph` namespace and allows only `propext`,
`Quot.sound` and `Classical.choice`. Choice enters, for example, in
selecting representatives, collecting demand witnesses and deciding
which side of a cover holds. The two negative judgment tests use
the unrestricted soundness theorem, so auxiliary λ and J steps are
allowed in any proposed derivation.
