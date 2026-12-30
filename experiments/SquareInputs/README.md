# Inputs for recovery from the diagonal

[PromotionRemaining](../../formalization/FlatParameters/FlatParameters/PromotionRemaining.lean)
applies the [conditional contraction theorem](../CoherentPromotion/)
in the open context of [PromotionUnit](../PromotionUnit/). The base
universe is arbitrary. The fibers are small. All the terms refer to
the same choice of lifts obtained by reindexing along lines.

The first test extends the constant-line computation to **every**
point of a square. For i, j, x and r it gives a path from the value
at r of the lift of x along the constant line at i in row j to x.
A computation only for i = j would miss the off-diagonal vertices.

The second test uses the constant triangle at each point of the
bottom edge for its Segal hypothesis, and the original pointwise
Rezk hypothesis there. Innerness on the projected triangle and
the two constant-line computations are supplied internally.
This leaves one premise. For each triangle whose bottom edge is local,
the normalized extension of its diagonal must recover that triangle.
`Squares.fromRecovery` consumes an actual derivation of this equation.
It then yields contractibility of the outer horn extension space
for arbitrary prescribed local sides. This is a reduction of LICS
Theorem 26 and does not prove the recovery premise.

The audit follows 6,837 declarations for each conditional result,
with the same exceptions for function extensionality described in
[PromotionUnit](../PromotionUnit/). Run
`lake env lean -j1 ../../experiments/SquareInputs/Examples.lean`
from `formalization/FlatParameters` after the build.
