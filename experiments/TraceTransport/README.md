# Composition of marked traces

For a line A of small types and x : A(0), write D for the homotopy
fiber of evaluation at x. Write V for the type of dependent triangles
with a marking at the first vertex. A trace maps V to I → D.

[ReturnTriangles](../ReturnTriangles/) gives composition on diagrams
in B(i) = Σ y:A(i), Π p:0=i, y = transport(A,p,x). The result of
this experiment, `Realization.assembledTyped`, transports that operation
to V. Only the pointwise Segal hypothesis is used from the two geometric
hypotheses in the ambient context.

1. Postcompose all three sides by the map collecting anchored sections.
   Reflection of paths gives the required match before composition.
2. Change the indexing type of traces. In each direction a representative
   and a pointwise comparison suffice. Use the forward comparisons on
   the two short edges and the backward comparison on the diagonal.
3. A marked triangle lifts to anchored values by J. In the reverse
   direction currying and uncurrying reconstruct a dependent pair.
   The original and reconstructed diagrams agree by Σ elimination and
   function extensionality, with both coordinates present.
4. Instantiate the abstract transfer at the cut, the actual triangle,
   and the family of anchored values. The equality at the seam and the
   three output comparisons are paths of marked sections.

## Review

The first combined kernel computation for the pair comparison exceeded
the pilot memory limit. Factoring out homotopy under precomposition
and checking the final β steps directly kept it within the limit.
The [client](Examples.lean) checks the result and expands the general
composition type. Run `lake build FlatParameters.TraceSpecial` followed
by `lake env lean ../../experiments/TraceTransport/Examples.lean`
in [FlatParameters](../../formalization/FlatParameters/).

Here the long side is represented by a marked triangle. The proof
that it lies over the required loop boundary for opposite edges
is a separate step.
