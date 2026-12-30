# Fixed first edge and the actual pointed diagonal

Fix A : I → U₀ and a section f. The terms in
[FixedTest](../../formalization/FlatParameters/FlatParameters/FixedTest.lean)
derive both directions of the following comparison.

    localEdge A f  ↔  isEquiv (Σ t, side t = f) (Σ g, g 0 = f 0) forget
    forget(t,e) = (diag t, (common t)⁻¹ · ap (λ s. s 0) e).

The two identity proofs in this formula have different sources.
The first is induced by equality of order witnesses. The second
comes from the path fixing the bottom edge.

* [SliceFixed](../../formalization/FlatParameters/FlatParameters/SliceFixed.lean)
  specializes the two directions of [FixedEdge](../FixedEdge/)
  to one local edge. For the reverse implication use the
  equivalence test itself as the predicate on edges.
* The target of that restriction still contains a first side and
  its identification with f. [SliceProjection](../../formalization/FlatParameters/FlatParameters/SliceProjection.lean)
  eliminates these data. Its inverse takes the first edge to be f,
  reverses the given path at zero and takes reflexivity for the
  matching side. The first experiments split the computation into
  the case of reflexive matching, transport along the reconstruction
  of a boundary, and path induction on the matching path.
* [FixedMap](../../formalization/FlatParameters/FlatParameters/FixedMap.lean)
  checks the forward map by explicit congruences under both path
  inductions. Full automatic reduction of the composite exhausted
  the pilot memory limit. [FixedTypes](../../formalization/FlatParameters/FlatParameters/FixedTypes.lean)
  derives the types of the two path operations directly and uses
  ordinary comparison of the endpoint applications.

The two implications do not require any choice of lifts, Rezk
condition, or intervening classification theorem. The pilot audits
covered 3,268 and 3,270 declarations. In formalization/FlatParameters
run `lake build FlatParameters.FixedTest` and
`lake env lean -j1 ../../experiments/FixedTest/Examples.lean`.
