# Local lifts in a constant Segal and Rezk family

The client checks two terms of the modal syntax in arbitrary contexts.
For a small type Z satisfying the Segal and Rezk tests, the first takes
s : I → Z and a witness of local cocartesianness over the constant family.
It returns a path s(i) = s(j) for all i,j. The second takes a full
choice of lifts over that family. It identifies the value of the chosen
lift at every parameter with its specified source, including at 1.

## Test and review

A direct appeal to uniqueness of lifts of the same source would also
require a local-edge proof for the constant section. The pilot avoids
that obligation. Mark s at s(0) and use the dependent triangle
Y(i,j) = s(j). Its side is the constant section, its diagonal is the
expansion of s. Locality of s moves along the typed function η-path.
Thus only the diagonal vertex is known to be initial in the marked
construction of [ReturnLoops](../ReturnLoops/README.md).

1. Obtain a return edge p from the diagonal to the side by initiality.
   Compose it with Y, retaining the marked path at the source. The
   resulting endomorphism of the initial vertex contracts. This gives
   one return triangle on the marked section type.
2. Evaluate that triangle at 1. For the other triangle use the raw
   triangle underlying p. Its side recovers s and its diagonal is
   constant. The compatibility check uses the formula for Y and
   i ∧ 1 = i. There is no second initiality hypothesis.
3. The two triangles have precisely the common-edge data needed by
   the three pushouts of the walking isomorphism. Apply the Rezk
   test on Z. In the lift statement concatenate with the supplied
   path at the source. No judgmental equation for a lift is assumed.

The final conversion between the abstract boundary and the raw type
uses explicit congruences on both pairs, the common path and the
homotopy fiber. This avoids normalizing the whole marked proof.
The pilot was integrated in
[ConstantUnit](../../formalization/FlatParameters/FlatParameters/ConstantUnit.lean).
The dependency search in [Examples.lean](Examples.lean) checks types,
bodies and constructors. It excludes the category and space codes,
the promotion argument, gluing and the external classifiers.

Run `lake env lean -j1 ../../experiments/ConstantTransport/Examples.lean`
from `formalization/FlatParameters` after building the package.
The computation is a step in Theorem 26. It does not assert uniqueness
of dependent horn extensions in arbitrary squares.
