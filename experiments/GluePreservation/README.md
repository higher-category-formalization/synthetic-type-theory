# The gluing map preserves local cocartesian edges

[LICS 2026, Lemma 36](../../formalization/FlatParameters/FlatParameters/Glue36Preserves.lean)
uses the family A over X × I, the two endpoint families and the transport α
of Lemma 35. At (x, i) the map sends z to the pair consisting of the transport
of z along i ∨ (−) and a function of p : i = 0 recording z in the corresponding
fiber of α. The second coordinate contains an equality.

Import `FlatParameters.Glue36Preserves` and open
`RSTT.FlatParameters.Derivation.Glue36`.

* `entireTyped0 Γ` and `entireTyped1 Γ` give internal terms for bases in
  U₀ and U₁, respectively. They take X, A, the pointwise Rezk condition,
  innerness, coherent local lifts, `GluingHorn.LocalCut.localUnary` and
  pointwise simpliciality. The output is `GlueLift.Preserves` for the
  explicit map `glue` and the target `bundle` for those same choices.
* For an open family on a U₁ base, `Applied.gluePreserves` gives the four
  tests for the target and preservation for the map, with an explicit choice
  of lifts. `Applied.glueFromFour` takes the choices from the source tests.
  `Applied.glueByDescent` replaces unary locality by the separation rule
  at level one, comparison units and their checks from `Probes.Descent`.
  These premises remain visible. The proof does not require an unrestricted
  unary inequality on the interval.
* [Examples](Examples.lean) applies the construction to the decoder pulled
  back over Cat × I. The equivalence assertion of Corollary 37 is separate.

## Review of the three stages

1. **The two motions.** Apply the square argument to a line with variable
   first coordinate and an arbitrary vertical segment. The endpoints come
   with paths. Reindex the actual sections and their marking predicates
   using function extensionality and the set property of I. The segments
   k ∨ (−) and k ∧ (−) give `Motion.shiftTyped` and `Motion.climbTyped`.
   Both proofs use the triangle criterion for the original family.
2. **The equality in the fiber.** For k(0) = 0, edge uniqueness identifies
   the input section with the climb of a marked section of the lower family.
   A pointwise comparison through the intermediate height supplies a path
   h(i) from α(z) to the shifted climb. To retain the specified lower slot,
   start with its path transported along climb(0, z) = z. Append the
   inverse of h(0) followed by h(i). At zero the backtracking path cancels
   by based path induction. This uses no uniqueness of paths in A. The
   resulting equality is between elements of the whole fiber. Apply the
   decorated-edge criterion of Lemma 28 to the two markings.
3. **Actual terms and universe levels.** Substitute the original assignment
   of lifts into both comparisons. Compute on pairs, then use product
   decomposition to recover arbitrary base lines. `Glue36Check` reuses the
   elimination-spine comparison from `RhoSpine` to keep large conversions
   feasible. Every successful check supplies a typing derivation. The
   dependency audit checks both levels, the use of both movements, the
   fiber correction and the original decorated-edge criterion.

The tested modules are in
[FlatParameters](../../formalization/FlatParameters/FlatParameters).
Recheck from the repository root with

```sh
cd formalization/FlatParameters
lake build FlatParameters.Glue36Preserves
lake env lean -j1 ../../experiments/GluePreservation/Checks.lean
lake env lean -j1 ../../experiments/GluePreservation/Examples.lean
```
