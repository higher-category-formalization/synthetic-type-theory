# Composition on principal downsets

The Lean 4.36.0 pilots were checked before promotion to
[FlatParameters](../../formalization/FlatParameters/FlatParameters/).
From that package run
`lake env lean -j1 -DElab.async=false ../../experiments/CutComposition/Examples.lean`.
The [examples](Examples.lean) recast the statement using the existing
script definitions of Sorting.fiber, Segment.pt and Segment.cut.
The equality of the cuts is definitional.

For a pointwise Segal family B on the interval write K(i) for the
type of j with a witness of j∧i=j. Suppose P and Q give maps
from each K(i) into B(i). Assume Pᵢ(i,leSelf i)=Qᵢ(0,botLe i).
The [result](../../formalization/FlatParameters/FlatParameters/CutComposition.lean)
gives a triangle F in each B(i). Its three computations are

* F(edge01 j) = Pᵢ(cut(j,i))
* F(edge12 j) = Qᵢ(cut(j,i))
* F(diagonal j) = F(diagonal (j∧i)).

The first and second fields remain separate so each can be projected.
[CutBoundaries](../../formalization/FlatParameters/FlatParameters/CutBoundaries.lean)
compares the actual elements of K(i) for j=0, j=1 and j∨i. In particular
(j∨i)∧i=i follows by commutativity and absorption. Transport along each
comparison supplies the matching path and both tail conditions for
the two interval functions. The [coherent filler](../RelativeHorn/)
provides the triangle. Its corner equation is not retained in the
three-field output. No compatibility in a second interval direction
is assumed or asserted.
