# Yoneda evaluation for an arbitrary presheaf

For a small quasicategory `A`, a vertex `x`, and any presheaf `F` of small
spaces, `RSTT.BiEvaluation.weak` states that the actual evaluation

```text
rightMap(J x, F) → sections over the strict slice at x → fiber over F(x)
```

is a geometric weak equivalence. The indexing simplicial set is the
universe lift of `A.op`. The target is a strict pullback of HCFP's
`pointedSpacesProjection`, in the same universe as the source.

* `sections_weak` applies `GrothAction.diagram_weak` to the pair of
  diagrams and restricts along the cofinal map from the strict source.
* `identity_weak` uses `HorizontalSections.over` with coefficient `F`.
  The evaluation point is the literal identity in that source.
* `representable_evaluate` compares this map to HCFP's two maps for
  `F = J y`. Only the presentation of the second vertex changes.
  `representable_weak` then specializes the general theorem.

The proof uses the interpreted action of §8 and the transferred
evaluation of §9. It does not require a representability witness for the
coefficient or an external proof of the Yoneda evaluation theorem.
The statement is pointwise in the two variables. Additional work is
needed to package it as an equivalence of two-variable diagrams.

[Comparison.lean](NaturalYoneda/Comparison.lean) relates this map to
the [point calculation](GrothPoint.md) by an equality of simplicial
maps after the change of source vertex `asDiagram`.
