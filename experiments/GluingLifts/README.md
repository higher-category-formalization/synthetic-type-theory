# Selecting edges in a directed gluing

Import `FlatParameters.GlueLiftIdentity`, then open
`RSTT.FlatParameters.Derivation.GlueLift`. This is the selection step
toward LICS Lemma 28 for [relative gluing](../RelativeGluing/README.md).

Let F and G be small families over X, with h a fiberwise map. On a line
(x,k) in X × I write Qᵢ for k(i) = 0. The input `Preserves` asks that
h send coherent local edges to coherent local edges after restriction
along each line in X. The predicate is the actual `TT.localEdge`.

`Selected` is the following type of data, for **every** line and every
starting value in the glued fiber.

* A section v of Gl on that line and a path from v(0) to the requested
  value.
* A coherent local edge in G given by the first projection of v.
* For each witness of Q₀, a section wᵢ of the fibers of h at the first
  projection. Its first components give a coherent local edge in F.
  For every i and every q in Qᵢ, there is a path from the second
  component of v(i) evaluated at q to wᵢ.

`openSelection` constructs this data from two `Categories.four` records
over X in U₁, preservation, and the same unary locality input as Lemma 27.
`withTriangle` also handles X in U₀ using the triangle form of the target
inner test. It uses pointwise simpliciality and coherent choices on both
families. Only G needs the Rezk and inner hypotheses in this step.
`decoderSelection` specializes the construction to the identity of the
decoder `TT.objects` over `TT.cat` with the A6, unit and A7 inputs of
[comparison descent](../ComparisonDescent/README.md).

## Pilot review

1. `sourceReady` and `alignReady` keep the source path in the type
   of marked lifts. Choose the G edge first. Given a point of Q₀,
   take the specified lift in F. This is where preservation is used.
   Its image under h agrees with the G lift, including the source
   path, by the comparison from Lemma 31 and
   `LocalSelection.reattach`. Transport the fiber data along this path.
2. `accessTyped` applies the unary test to t ↦ k(i ∧ t). On the test,
   k(i) = 0 implies k(0) = 0. Locality in the simplicial target extends
   a function defined on Q₀ to Qᵢ. Its agreement with every original
   value uses that Q₀ is a proposition. `gateChecked` applies this to
   the varying fibers and retains the endpoint computation.
3. `packageReady` uses dependent path induction and function
   extensionality to combine the base path and the pointwise starting
   paths. `chooseReady` handles an arbitrary starting pair by Ση.
   `selectionTyped` specializes the general construction to actual
   interval lines. `applyGraph` handles the four open arguments, and
   `keepsIdentity` checks the identity example using typed Πη.

The conclusion records marked data in F and G. Proving that the chosen
glued edge itself satisfies the contractibility condition requires a
further comparison of marked triangle restrictions.

## Reproduction

From `formalization/FlatParameters` run

```sh
lake build FlatParameters.GlueLiftIdentity
lake env lean -j1 ../../experiments/GluingLifts/Examples.lean
lake env lean -j1 ../../experiments/GluingLifts/Checks.lean
```

The target passed 1,309 jobs. The examples and independent audit
passed, covering 10,614 declarations and nine dependency checks.
