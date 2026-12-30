# Splitting the interval power of a total space

For X in U₀ or U₁ and A : X → U₀ the comparison is

    (I → Σ x, A x) → Σ v : I → X, Π i, A (v i).

It takes the first and second projections of each value. Its inverse
pairs the two functions pointwise. The first inverse law uses function
extensionality and dependent sum elimination.

For the second law let E(v) denote the η expansion of v. The problem
is to show (E(v), E(w)) = (v,w). A path E(v) = v alone does not
specify what happens to the dependent function w under transport.
[PowerEta](../../formalization/FlatParameters/FlatParameters/PowerEta.lean)
uses the path to transport the assertion universally quantified over
w. At E(v), expanding a second time gives the same term by β.
The remaining equality comes from applying the pairing map to
the typed η path of w. This works with two different universe levels.

[PowerNaturality](../../formalization/FlatParameters/FlatParameters/PowerNaturality.lean)
checks the square for an arbitrary family map by conversion in an
open context. The square is stable under all substitutions.
[PowerStep](../../formalization/FlatParameters/FlatParameters/PowerStep.lean)
then applies the [transfer theorem](../PowerTransfer/) in every
dimension. Given the strong test at m for the map on total spaces of
sections, it gives the test at m+1 for the original map. To apply
this by induction one still needs closure of the hypotheses.

The [client](Examples.lean) uses this step at m = 0 and checks
3,333 reachable declarations and thirteen required dependencies.
The integrated build completed 959 jobs. To repeat from
formalization/FlatParameters use `lake build FlatParameters.PowerStep`
and `lake env lean -j1 ../../experiments/PowerSplit/Examples.lean`.
