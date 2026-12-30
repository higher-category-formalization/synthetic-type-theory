# Applying the three-vertex result to a square

In the context of [SquareInputs](../SquareInputs/) let Q be a square
in the base and let Y(i,j) = A(Q(i,j)). For t = (i,j,p) in the triangle
use the innerness assumption on the following five triangles.

| Test | Triangle |
| --- | --- |
| Whole square | Q(i,j) |
| Bottom edge, first coordinate | Q(i,0) |
| Bottom edge, second coordinate | Q(j,0) |
| Right edge, first coordinate | Q(1,i) |
| Right edge, second coordinate | Q(1,j) |

[ProbeInputs](../../formalization/FlatParameters/FlatParameters/ProbeInputs.lean)
checks each restriction and its conversion to the corresponding
`TT.innerAt` test. The result of
[ProbeVertices](../../formalization/FlatParameters/FlatParameters/ProbeVertices.lean)
is valid at arbitrary base universe level. For an interval-indexed
family of triangle sections it remains to check the three vertex
conditions. This does not itself produce the interpolation.

From `formalization/FlatParameters` after building, run
`lake env lean -j1 ../../experiments/VertexProbes/Examples.lean`.
The test checks both the open and abstracted judgments, and follows
the open derivation through its dependencies.
