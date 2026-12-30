# Evaluating a transformation at a point

[GrothPoint.lean](NaturalYoneda/GrothPoint.lean) uses the `GrothAction` import and the
HCFP prism for transformations. The declarations live in
`RSTT.Simplicial.GrothPoint`.

For diagrams F and G of small spaces on any simplicial set B, take a
vertex x of B. The value `fiber G x` is the strict pullback of the pointed
spaces projection along the constant map at G(x). Given a vertex z of
F(x), `component F G x z` sends the right mapping space from F to G into
this pullback. More generally, `evaluate` accepts any point v of the total
space of F together with its projection equation over x.

* `family` computes the first projection of this map on any simplicial
  parameter. It restricts the endpoint of HCFP's chosen prism first to
  the transformation family and then to the input. The second projection
  has terminal codomain Δ[0].
* `vertex` reads the endpoint for a single transformation using the
  zero-simplex Yoneda equivalence.
* `interpreted_at` postcomposes the §8 comparison
  [GrothAction.original](../../formalization/GrothAction/GrothAction.lean)
  with the same section evaluation. Its homotopy takes values in G(x).

For a vertex a of A, the indexing simplicial set is the universe lift of
Aᵒᵖ. The source is HCFP's printed representable at a. The input
`identityPoint a` comes from the literal identity in the strict slice.
`yoneda a P` and `yoneda_vertex` specialize the map and the vertex formula
to an arbitrary presheaf P. The mapping space uses the diagram vertices
of the two presheaves. No identification with a separately presented
mapping space is implicit.

[Comparison.lean](NaturalYoneda/Comparison.lean) identifies this evaluation
with the strict-slice calculation and proves its weak equivalence for a
quasicategory A. The calculation fixes a and P. Varying both coherently
requires additional arguments.
