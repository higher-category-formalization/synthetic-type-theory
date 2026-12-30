# The fixed endpoint fiber of a flat cylinder

Let X be the large singleton of I, Y = X → Cat, D its postcomposition
map to X → U₀ and M(u,v) the dependent maps from D(u) to D(v). Let W
be the target of the cylinder comparison over X. We prove

    Σ z : Y × Y, M(z.1,z.2) ≃ W

with a triangle over Y × Y. Here the Σ on the left extends over M
alone. The result identifies the ordinary fiber of W at (u,v) with
M(u,v), including the two paths in the homotopy fiber.

1. NamedIssue gives a name with reflexivity at each end, using the
   automatic preservation theorem on X. NamedForward abstracts this
   operation. Its five projection equations keep track of both paths.
2. NamedUnpack uses [endpoint transport](../Diagram38Change/) along
   both paths. One inverse law uses the resulting equality of triples
   and uniqueness of labels. For the other, NamedAdjust computes on
   reflexivity. NamedLeft uses typed Π-η and the dependent pair
   induction of NamedTriples.
3. NamedFiber gives the triangle by pair induction. It restricts the
   equivalence to a homotopy fiber and applies the independent proof
   for a display projection. Evaluation on the singleton gives the
   function type for constant names.
4. NamedDua restricts the [cylinder comparison](../ArrowIdentity/)
   along the [actual endpoint evaluation](../Diagram38Projection/).
   Its conclusion is ♭Hom(A,B) ≃ ♭(A → B), for flat A,B. Unboxing
   the left side requires a further argument. The locality, A4 and
   detection inputs remain explicit.

The experiment was checked before integration into
[NamedDua](../../formalization/FlatParameters/FlatParameters/NamedDua.lean)
and its imports. From formalization/FlatParameters reproduce with
`lake build FlatParameters.NamedDua` and
`lake env lean ../../experiments/NamedArrows/Examples.lean`.
The independent client inspects the whole dependency graph, rejects
the external classifiers and verifies the explicit endpoint fiber.
