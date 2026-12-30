# Factorization into local transport and a vertical arrow

For A : I → U₀ with pointwise Rezk and Segal types, a choice of local
lifts and the inner test on the repeated-target triangle, write

    S = Π i, A i
    H = Σ (z : Σ f : S, Σ g : I → A(1), f(1) = g(0)), localEdge A z.1
    V = Σ t : dtriangle A, localEdge A (side t).

[HornFactor](../../formalization/FlatParameters/FlatParameters/HornFactor.lean)
produces a term of the following type in the object calculus.

    Σ r : S → H, isEquiv r × (Π z : V, r (diag z.1) = read z)

Here read gives the two short edges with the specified matching
path and the mark. Thus the identification of the equivalence
on a triangle is a path in the full marked type.

* [TransportFactor](../TransportFactor/) identifies V with S by
  the diagonal, using the uniqueness of a lift with specified start.
* [ShortEdges](../ShortEdges/) identifies unmarked triangles with
  matching pairs by dependent innerness. [HornShort](../../formalization/FlatParameters/FlatParameters/HornShort.lean)
  attaches the locality label on the output and checks its actual
  pullback by calculation of the first edge. The mark in V has
  the original type of local-edge witnesses.
* [HornSpan](../../formalization/FlatParameters/FlatParameters/HornSpan.lean)
  takes the center over a diagonal, then reads the two short sides.
  The contraction in the diagonal fiber computes the displayed
  comparison. Cancel the diagonal equivalence to prove invertibility.

For the application in Lemma 34 one must still check the map of
vertical factors and the change of parameters under a preserving
transformation. [TransportStart](../TransportStart/) compares the
local factor. The pilot audit for the factorization traversed 6,062
declarations and checked both restriction proofs. From
formalization/FlatParameters run `lake build FlatParameters.HornFactor`
and `lake env lean -j1 ../../experiments/TransportHorn/Examples.lean`.
