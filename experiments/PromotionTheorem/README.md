# Promoting locally cocartesian edges over squares

For X : Uₙ, A : X → U₀ take proofs of pointwise Rezk, innerness on
all triangles, and coherent local lifts. For **every** Q : I → I → X
put D(i,j) = A(Q(i,j)). The restriction to j ≤ i has a bottom and
a diagonal section meeting along a specified path. The conclusions
of [PromotionTheorem](../../formalization/FlatParameters/FlatParameters/PromotionTheorem.lean)
are

* `Squares.fibers` contracts the extension type for every such pair
  with locally cocartesian bottom, including the corner path.
* `Squares.fixedEdge` proves equivalence of restriction with that
  bottom edge fixed in both source and target.

The choice is used on entire families of horizontal segments.
There is no choice of fillers from a collection of inhabited
vertex fibers. No composition law, interval normal form, simplicial
reflection, or univalence of a universe of categories is assumed.
In particular the criterion holds without testing simpliciality of
the base. The conclusion is formulated for restrictions of squares.
Passing to arbitrary dependent triangular diagrams and comparing the
map of total diagram types from Definition 19 require further work.

## Review

The earlier [square experiment](../SquareInputs/) identified a missing
recovery equation. Applying [constant transport](../ConstantTransport/)
at every point and [vertex detection](../VertexDetection/) on the
[five reindexed diagrams](../VertexProbes/) now supplies the remaining
hypotheses of [interpolation](../CoherentPromotion/).
The normal form uses a single diagonal and horizontal lifts. Its
recovery equation compares the side by uniqueness as a **marked**
local lift and compares all three vertices of the interpolating family.
This gives the requisite path of entire triangle sections. The
[fixed-edge comparison](../FixedEdge/) then applies to this family.

The pilot passed for arbitrary universe n, independently tested for
both U₀ and U₁. The transitive audits in `Examples.lean` check types
and proof bodies, including opaque bodies, and enforce positive and
negative dependencies. They reached 7416 and 7454 declarations,
respectively, in the pilot. Neither proof reaches the raw Cat test,
the raw category or space code, HCFP classification, straightening,
or the interval estimates for gluing. Run from formalization/FlatParameters
after the build with `lake env lean -j1 ../../experiments/PromotionTheorem/Examples.lean`.
