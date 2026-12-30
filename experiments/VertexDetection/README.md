# Three vertices detect the endpoints of a family of triangles

[VertexDetection](../../formalization/FlatParameters/FlatParameters/VertexDetection.lean)
is a derivation in the modal calculus. Take D : I → I → U and a family

    K : I → (Π i j : I, j ≤ i → D(i,j)).

Assume innerness of D and of the two projections of each of its
bottom and right edges. At the three vertices require paths from
K(k,i,j,p) to K(0,i,j,p) for every k and every order witness p.
Then K(0) = K(1). One must supply the family K. Agreement of two
arbitrary triangles on their vertices alone would not suffice.

## Construction and review

* Generalize the relative extension theorem from constant to
  dependent targets. Path induction in the fiber of the restriction
  equivalence, followed by dependent function extensionality with
  computation, extends specified pointwise paths and remembers
  their values over the horn.
* For a family of sections F(k,i), compare F(0,i) with F(i,i)
  using innerness along the first projection and F(i,i) with F(1,i)
  using the second. The input at an endpoint z is a family c(k)
  of paths from F(k,z) to F(0,z). Use c(i) followed by the inverse
  of c(j) when comparing parameters i and j there. The two
  computations at the shared corner reduce to cancellation.
* Apply this calculation to the bottom and right edges of K.
  In both cases the path at their common vertex uses c(0) followed
  by the inverse of c(1). These expressions can involve different
  proofs of 0 ≤ 1. Dependent action of the path family along
  uniqueness of order witnesses gives the square needed to patch
  the edges. This keeps the supplied paths even when the type
  D(1,0) has higher paths.
* Innerness of D reflects the resulting boundary equality to the
  triangle. Function extensionality recovers equality in the
  original curried presentation.

The [client](Examples.lean) checks the published statement directly
and audits the full dependency closure. It excludes the earlier
initiality and stationarity arguments, classifier codes and external
constructions. The only allowed entries from the gluing namespace
are the type and proof of function extensionality. Run
`lake env lean -j1 ../../experiments/VertexDetection/Examples.lean`
from `formalization/FlatParameters` after the build.
