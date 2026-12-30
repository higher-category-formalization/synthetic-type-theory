# Transferring tests of fibers in every cube dimension

Consider a square A → B over C → D, with both vertical maps
equivalences. All four types are in U₀ or all in U₁. The maps and
types are available under a flat lock. The proof of vertical
invertibility may be ordinary. Here `Strict` means pointwise
conversion of the two composites after arbitrary substitution.

For each m the stronger test `strong m` asks for a contraction of
the fiber of the m-fold power map at every flat m-cube. It keeps the
contraction in the ordinary context. [PowerTransfer](../../formalization/FlatParameters/FlatParameters/PowerTransfer.lean)
transfers this test from the bottom to the top of the square.

The proof uses mixed function extensionality to power an equivalence,
β-reduction to power the square and the equivalence of fibers of a
commuting square at a specified path. The chosen path in the bottom
target is reflexivity at the image of the flat cube. No naturality
of a preselected inverse is assumed. `allDims` uses neither A5 nor A6.

The separate `criterion` uses A5 on each fiber and A6 on the given
map. [Examples.lean](Examples.lean) composes these stages and audits
3,222 declarations reachable from the transfer, including eight
required dependencies. This is the general comparison needed to
change the presentation of the powered total spaces in Lemma 34.

Run `lake build FlatParameters.PowerTransfer` and
`lake env lean -j1 ../../experiments/PowerTransfer/Examples.lean`
from formalization/FlatParameters.
