# Composition and right cancellation of local cocartesian edges

This is the closure property used in the proof of LICS Lemma 35.
Import `FlatParameters.EdgeComposition` and open
`RSTT.FlatParameters.Derivation.EdgeComposition`.

For a family A of small types on X, assume `Categories.pointRezk`,
`Triangle.inner` and `Categories.coherent`. For every triangle f in X
and every section t above f, the rule is

    local(t₀₁) → ((local(t₁₂) → local(t₀₂)) × (local(t₀₂) → local(t₁₂))).

Here `local` is `TT.localEdge` applied after restricting the family
and section to that edge, via `Promotion.DiagramTest.P`. Both implications
are terms of the internal syntax. Projection gives composition and right
cancellation, as in [Examples.lean](Examples.lean). There is no additional
hypothesis on the base. The conclusion is about the three edges of a
given triangle.

* `compositionTyped0 Γ` and `compositionTyped1 Γ` type `composition n`
  at `rule n` for X in U₀ and U₁ respectively.
* `squaresTyped Γ n` works at every base level for sections over squares
  restricted to their lower triangles. The extra step for arbitrary
  triangles uses function extensionality from a small shape into the
  total space, supplied at levels zero and one.
* `criteriaTyped Γ` works directly over a triangle. It takes the usual
  inner restriction and a marked diagonal restriction as inputs.
  The two closed rules discharge the latter via Theorem 26.

## Pilot review

1. **Restriction and marking.** With height v and section t, mark a
   value y by a map from v = 0 to y = t. The experiment checks that
   restriction equivalences for these marks persist for sections with
   an extra parameter u ≤ v and marking at u = 0. The retraction first
   uses that u ≤ v and v = 0 imply u = 0, then clips by u ∧ v. Evaluation
   at u = v can therefore be checked on either of two sections of the
   height map. The comparison with the marked diagonal test identifies
   the resulting line predicate with local cocartesianness.
2. **Geometry.** The right side uses the inner horn. For the diagonal,
   `Promotion.Squares.overEdgeTyped` supplies the fixed outer horn.
   The comparison with the marked diagonal keeps the initial path,
   including its change along the two proofs of 0 ≤ 0. The proof uses
   the path of order witnesses and evaluation of function paths.
3. **Generalization and checks.** To pass from squares to arbitrary
   triangles, sort a map into Σ x, A(x). This transports the base and
   the section together. Restricting the resulting eta expansion at
   the three faces computes to the original restrictions. The separate
   audit checks both universe instances, the square result, and the
   intermediate proof dependencies.

The pilot sources were moved into
[FlatParameters](../../formalization/FlatParameters/FlatParameters).
Recheck from the repository root with

```sh
cd formalization/FlatParameters
lake build FlatParameters.EdgeComposition
lake env lean -j1 ../../experiments/EdgeComposition/Checks.lean
lake env lean -j1 ../../experiments/EdgeComposition/Examples.lean
```
