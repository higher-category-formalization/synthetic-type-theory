# The diagonal of a triangle with local first edge

This is one of the two restrictions needed for the transport
factorization in LICS Lemma 34. For a line A : I → U₀, put

    S = Π i, A i
    V = Σ t : Π i j, (j ≤ i) → A i, localEdge A (side t).

The actual map V → S sends (t,h) to i ↦ t i i (leSelf i).
[FactorLong](../../formalization/FlatParameters/FlatParameters/FactorLong.lean)
proves its invertibility in the object calculus given pointwise
Rezk, pointwise Segal and a term of hasLocal A. The diagonal
projection uses no choice of lift. The inverse uses that term.

## Experiment and review

1. Write p for evaluation at zero. The outer boundary is
   B = Σ f g : S, p f = p g. Mark its first side by the local
   predicate. For each marked boundary the fiber of restriction
   before attaching the mark is contractible by the very definition
   of locality. [FactorMarked](../../formalization/FlatParameters/FlatParameters/FactorMarked.lean)
   uses the dependent label comparison to prove the same assertion
   for the map from V to the marked boundaries.
2. Over g, choose the local lift with initial value p g. To compare
   it with a given boundary one needs uniqueness of the whole
   triple (f, path at zero, local proof). The path at zero need not
   be unique on its own. [FactorBoundary](../../formalization/FlatParameters/FlatParameters/FactorBoundary.lean)
   uses the comparison of triples to prove the inverse law on
   displayed pairs. The first attempt to certify three nested
   eliminations exceeded the pilot memory limit. [FactorInduction](../../formalization/FlatParameters/FlatParameters/FactorInduction.lean)
   instead transports the motive along the reconstruction of an
   arbitrary boundary from its projections. This gives elimination
   on marked boundaries with the path component retained.
3. [FactorProjection](../../formalization/FlatParameters/FlatParameters/FactorProjection.lean)
   composes the two equivalences. [FactorRaw](../../formalization/FlatParameters/FlatParameters/FactorRaw.lean)
   checks the computations on the original dependent triangles.
   Use [ReturnLoops](../ReturnLoops/) to supply pointed uniqueness.
   The proof of Segal closure from innerness belongs to the
   application to families over a category.

The short-edge restriction, compatibility with a map preserving
lifts, and the passage from flat tests to a total equivalence
are separate obligations in Lemma 34. From formalization/FlatParameters
run `lake build FlatParameters.FactorLong` followed by
`lake env lean -j1 ../../experiments/TransportFactor/Examples.lean`.
The pilot audit followed 5,727 declarations through proof bodies,
including the explicit comparison of triples. It rejects the raw
universe codes and the external classification packages.
