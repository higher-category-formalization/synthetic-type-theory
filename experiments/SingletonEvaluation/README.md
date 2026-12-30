# Evaluating family maps at the center

Import `FlatParameters.SingletonEvaluationFixed` and open
`RSTT.FlatParameters.Derivation.SingletonMap`.

1. For arbitrary a,b : X → U₀ on X = Σ(A : U₀), I = A, the map
   `ev a b` evaluates a dependent function at the center (I, refl).
   `extend a b` transports a function between those fibers to every point
   along the chosen contraction.
2. `sectionPathTyped` uses path induction to compare this extension after
   evaluation with the original section. `evLeftTyped` uses mixed-universe
   function extensionality for the resulting path of sections. The reverse
   composite computes by contraction at the center and transport along
   reflexivity. `evEquiv` combines the laws into the internal equivalence
   test for evaluation, from U₁ to U₀.
3. `comparisonTyped` specializes evaluation to the decoded constant diagrams
   of two categories in any ordinary context. `evaluationBeta` computes its
   first projection on any family map. No lift assumptions enter the
   equivalence.

[Examples](Examples.lean) extend a function between the two underlying
types and prove automatic preservation for that extension. The pilot
modules moved into
[FlatParameters](../../formalization/FlatParameters/FlatParameters).

```sh
cd formalization/FlatParameters
lake build FlatParameters.SingletonEvaluationFixed
lake env lean -j1 ../../experiments/SingletonEvaluation/Checks.lean
lake env lean -j1 ../../experiments/SingletonEvaluation/Examples.lean
```
