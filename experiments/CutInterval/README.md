# Vertical edges as based intervals

For a family A on I and x : A(0), write D for the fiber of
evaluation at zero and E(v,w) for the **marked** boundary fiber
from [VerticalEdges](../VerticalEdges/README.md). The experiment
tests a term of Π v w : D, E(v,w) → (I → D). In the curried
triangle representation a value at j has underlying section
i ↦ t(i,j ∧ i). The second component in D is a path. It uses the
contraction of K(0), where K(i) = Σ k : I, k ∧ i = k, to move the
input marking. The comparison at the diagonal uses the actual
path in TT.common, including the action on the order proof.

## Evaluation

[Examples](Examples.lean) checks the result after substituting the
interval constants and literal TT.toBoundary. The construction
produces the terminal endpoint paths and a constant realization
for each marked identity. Both endpoint paths were checked before
passing to the fiber. The exposed graph only retains the endpoint
needed by [InverseDiagrams](../InverseDiagrams/README.md).

[OnlyReturns](../../formalization/FlatParameters/FlatParameters/OnlyReturns.lean)
now asks for two return triangles in D for opposite marked edges.
For p : E(v,w), q : E(w,v) one short edge of each must agree with
the constructed realization of p, and their diagonals must agree
with realizations of some elements of E(v,v) and E(w,w). This is
an open geometric input. The application to LICS 31–32 in
`liftsUnique` and `codeSubtype` is conditional on this input.
The experiment uses A1, paths and lattice operations. No external
classification theorem or Cat∞ object supplies these intervals.
