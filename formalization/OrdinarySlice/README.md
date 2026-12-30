# Ordinary Yoneda evaluation and fixed-source arrows

Run `lake build` and `lake env lean Checks.lean`. The package uses the
ordinary nerve and its strict Yoneda comparison in `FamilyTransfer`,
together with `ArrowColumns` for the HCFP fixed-source object.

## The comparison

Let b be a point of a double X in the ordinary presentation. For any
presentation P of paths with source `global b`, `strict P` gives an
isomorphism of doubles from its representing object A to
`Families.Covariant.Based.Object b`. The construction works at arbitrary
universe u for X and A. The change from the small singleton to the
universe-level terminal object is explicit.

- `standard` proves that the strict based object itself is such a
  presentation. It translates paths along the comparison between the
  interpreted shape and the horizontal one-simplex, with both endpoints.
- `strict_target` and `strict_unit` identify the projection and marked
  identity. `strict_geometric` proves that the two comparisons to HCFP
  agree after applying the isomorphism.
- `Ordinary.evaluates` uses the existing `Diagram.evaluation` to compare
  evaluation of a section with the value of the corresponding ordinary
  natural transformation on the identity.

## Geometric output

Take an ordinary category C with objects and arrows in Type u, a point
d and a set-valued functor F at the same level. Write X for the vertically
constant ordinary nerve and let S present paths out of the point d.
`Ordinary.overEquiv S` identifies natural transformations from Hom(d,–)
to F with **all strict maps over X** from HCFP's fixed-source arrows to
the nerve of the category of elements of F. Full faithfulness on maps
of doubles follows from currying. `Ordinary.evaluation_at_identity`
computes precomposition with HCFP's actual `constantArrowPoint` as the
image of the value at the identity in F(d). The statement
`Ordinary.every_map` uses the inverse comparison for arbitrary maps.

All these equations are strict equalities. This comparison concerns
ordinary maps. It does not infer an equivalence of derived mapping spaces
or a Reedy lifting property from those equations. The vertically constant
nerve is the input of the earlier ordinary Yoneda calculation. The Rezk
classifying diagram with its additional vertical isomorphisms is treated
separately in `experiments/ClassifyingDiagram`.

## Interpreted evaluation

`Applied` uses `NerveReedy` and `ReedyYoneda`. Supply just C, F and d.
The presentation is now the actual context of a target and an arrow
out of d in the split model.

- `Ordinary.encode` identifies ordinary natural transformations with
  global points of the interpreted double dependent product.
- `Ordinary.interpreted` computes the value of `Lines.ev` on such a
  point as the image of the ordinary value at the identity.
  `Ordinary.commutes` compares it directly with the HCFP constant arrow.
- `Ordinary.weak` applies the transferred theorem on the entire vertical
  mapping space. The Reedy conditions come from `NerveReedy.fibrant`
  and `NerveReedy.left`. This uses the fixed-source version, which
  applies even to a category with nonidentity isomorphisms whose
  vertically constant nerve fails completeness.
