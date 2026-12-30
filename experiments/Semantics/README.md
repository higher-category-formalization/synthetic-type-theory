# Semantic experiments for extension types

`Semantics.Abstract` re-exports [the shared CwF interface](../../formalization/Foundation/Foundation/Semantics/Comprehension.lean).

The experiments address different parts of the [research goals](../../research-goals.md). The [graph interpretation](graph.md) validates all derivations of the current ordinary layer in discrete models and transfers particular results to Lean function spaces. The earlier tree interpretation covers two fragments. A Reedy model and comparison to external libraries of ∞-categories remain open.

Run the following commands in this directory with the pinned toolchain.

```sh
lake build
lake env lean Checks.lean
```

## Full derivations in discrete models

Import [Semantics.Graph](Semantics/Graph.lean). In `RSTT.Semantics.Graph`, [`sound`](Semantics/Graph/Soundness.lean) takes a model of the extra cube and tope laws, an arbitrary Foundation derivation and a related pair of assignments. No syntactic support check is needed. [The study](graph.md) covers partial equivalence relations on graphs of observations, interpretation of ordinary λ and J, substitution, derivation independence, the size of the quotients and two choices of function spaces.

The transfers include [the actual internal retraction of 3.6](Semantics/Graph/Triangle.lean), [4.6 and the proof of 4.8(i)](Semantics/Graph/Extensionality.lean), and [both implications of 5.5](Semantics/Graph/Segal.lean). The last one identifies the induced map with restriction of functions on points and illustrates why the interpretation of Segal types depends on the chosen model.

## Comprehension and base changes

[Abstract](Semantics/Abstract.lean) defines a category with families in four universe levels. Terms carry their types. A chosen context extension represents a substitution paired with a term above it. The term–section correspondence, the lift equations and the pullback property follow from those data.

- `Tel.rebase_comp` compares the entire reindexed dependent suffix and the map to its old total context. Equality includes the chosen contexts.
- `Tel.cartesian` proves existence and uniqueness of lifts for a telescope by pasting the one-step squares.
- [Sets](Semantics/Sets.lean) instantiates this structure with Lean types and dependent sums. A valuation of B assigns sorted points satisfying its faces. `Valuations.pull` interprets a syntactic `BaseMap` in the opposite direction, using the model of the tope laws. `Valuations.reindex` specializes composition to telescopes over these valuation spaces.

This gives an interpretation of changes of base. An interpretation of a syntactic dependent context as a telescope in a general target still needs to be constructed.

## Earlier fragment checks

[Relative](Semantics/Relative.lean) proves all five judgments pointwise by induction on a supplied Foundation derivation, assuming a model of the extra tope laws and a valid assignment. `Supported` excludes the eight ordinary Π rules and the three curried J rules anywhere in that tree. `WithJ` also permits ordinary Π formation and application, their congruences and the three J rules by storing constant ordinary functions. [BasedTest](Semantics/BasedTest.lean) checks an open term using both motive binders. Dependent Σ, Figures 3 and 4, (2.2), the additional `pointOn` rule and (*) are covered. `Separation.not_constant` gives an explicit countermodel to a proposed judgmental equality in this fragment. See [the assumptions and limits](relative.md).

## Open diagrams, based J and relative extensionality

[The interpretation study](identity.md) gives precise hypotheses and limits for these checks.

- [Triangle](Semantics/Triangle.lean) validates the open bodies of RS 3.6 at any supported input, builds direct supported proof trees at a generic ground-valued diagram and obtains a retraction between interpreted diagram types.
- [PointOn](Semantics/PointOn.lean) separates cancellation on the face, reindexing of an entire telescope and agreement with substitution in the syntax.
- [Typed](Semantics/Typed.lean), [Fibers](Semantics/Fibers.lean) and [Functions](Semantics/Functions.lean) check ordinary Π, curried J and RS 4.6 in sets. External functions act on interpreted fibers. The typed calculation for J agrees with the constant-function calculation on the tree fibers. The separate graph evaluator handles arbitrary nested functions and the internal Section 4 judgmental isomorphisms.
- [RelativeFunext](Semantics/RelativeFunext.lean) realizes the actual type of the 4.6 witness in the tree interpretation. [Happly](Semantics/Happly.lean) shows that the interpreted term (4.7) gives an isomorphism between the interpreted fibers.
- [Motives](Semantics/Motives.lean) tests erasure of the J motive in a one-object groupoid. Two motives with the same endpoint fibers can give different values on the same loop.

## Coherence for a fixed inclusion and display

[Coherence](Semantics/Coherence.lean) tests the representing property in [RS v5, A.10–12](https://arxiv.org/pdf/1705.07442v5#page=70) in sets. Fix maps j from K to L and d from E to V. `Parameter` records a family on L and a compatible boundary on K. `project` sends a section to its family and restriction.

A classifier consists of a single pullback square from this projection to a chosen display. Precomposition then reindexes names strictly. The file proves naturality, evaluation, boundary, β, η and inverse correspondences between bodies and lifts after every context map. `Classifier.canonical` takes the projection itself as the display. Choosing classifiers inside one fixed universe for all such problems, varying j, and verifying fibrancy remain separate obligations.

## Code size and fiber size

[Universes](Semantics/Universes.lean) separates the level of codes from that of decoded fibers. For L in `Type l` and fibers in `Type u`, sections with a prescribed boundary live in `Type (max l u)`. The boundary condition is a proposition. The level of K does not raise this bound.

Given an explicit isomorphism from R in `Type r` to L, `represented` supplies names decoding to equivalent section types in `Type (max r u)`. `Horn.compare` uses the inclusion of Λ²₁ in Δ² in the three-element interval model. It compares the direct code for a lifted triangle with the code using its original small presentation. An arbitrary small presentation, closure of an object universe and a resizing principle are not inferred.

## Axiom audit

[Checks](Checks.lean) reports the dependencies of the principal results and scans the graph interpretation namespace. The relative interpretations use `Classical.choice` in addition to `propext` and `Quot.sound`. The audited structural, coherence and level comparisons from the earlier experiments require at most the latter two. No experiment is imported by Foundation.
