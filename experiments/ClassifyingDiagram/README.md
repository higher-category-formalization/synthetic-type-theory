# The Rezk classifying diagram and finite pointed sets

Run `lake build` and then `lake env lean Checks.lean` from this directory.
The package uses the HCFP revision selected by `formalization/ReedyModel`
and the small independent examples in `experiments/FinTransfer` and
`experiments/ModalFin`. The checks print axiom dependencies, scan every
local declaration and verify selected proof bodies against the actual
HCFP and ordinary constructions.

## The construction

For a small ordinary category C, `diagram C` applies the HCFP coherent
nerve to the simplicial nerve of C. The theorem `complete` uses
`coherentNerve_completeSegal_conditions_of_quasicategory` to establish
`IsCompleteSegalSpaceSpec`. The natural equivalences `cells` and `grids`
identify bidegree (m,n) with functors from the product of [m] and the
indiscrete groupoid on n+1 objects. This is the classifying diagram
of C with its isomorphisms. Both simplicial actions are explicit.
In particular vertical paths include changes by isomorphisms.

For an object a, the HCFP covariant representable is a Reedy left
fibration. Over a grid D its fiber in bidegree (m,n) is equivalent
to Hom(a,D(0,0)). Inserting a constant first column and using composition
gives the inverse. The join calculation in `Reindex` and `Action` proves
that restricting along (θ,η) sends f to f followed by the map of D
from (0,0) to (θ 0,η 0).

For any ordinary set-valued family F with a specified natural
representation `Names a F`, the theorem `Names.over_base` exhibits a
bisimplicial isomorphism over the base between this representable and
the classifying diagram of the category of elements. The proof reconstructs
a compatible marking of the entire grid from its initial value.
`Names.left` transports the HCFP lifting tests along the resulting
isomorphism of arrows. It applies to the image of the actual forgetful
functor. This argument uses ordinary representability and does not
assert a classification of arbitrary left fibrations.

## The finite pointed example

- `Pointed.Size` is the skeleton with all basepoint-preserving maps.
  The free object with one non-basepoint represents the entire underlying
  set. The second marking can itself be the basepoint.
- `Pointed.forgetMark_left` proves the Reedy left fibration property for
  forgetting the mark. `Pointed.marked` recovers its value at every vertex.
  `Pointed.endpoint` identifies the endpoint of a horizontal lift with
  the §8 transport from the ordinary experiment. Tests include composition,
  identities, the two projections, fold and the transposition.
- `Pointed.nondegenerate` proves that the vertical transposition gives
  a nondegenerate loop in the HCFP object space. `Pointed.loop_horizontal`
  shows that it acts by the same permutation as the horizontal arrow.
  A vertically constant ordinary nerve loses this test.
- `Cut.selected` and `Cut.natural` compare the classifying diagram with
  the vertex restriction in the modal experiment. They work for any
  ordinary set-valued decoding family on that side. For concrete sets,
  `Pointed.All` includes all finite pointed sets with carriers in Type 0,
  using universe lifts. `Pointed.equivalence` proves the ordinary
  equivalence with the skeleton. `Pointed.all_complete` and
  `Pointed.all_left` establish both geometric properties directly
  at the larger level, avoiding any resizing principle.

The geometric calculation is external. It neither constructs a universe
of spaces in RSTT nor assumes directed univalence there. The comparison
with the earlier §8 example concerns its ordinary transport calculation.
[FinYoneda](../FinYoneda/README.md) applies the transferred synthetic
Yoneda theorem to both presentations and computes the strict vertex fiber.

The canonical Lean sources for ClassifyingDiagram now live in [formalization/RezkExamples](../../formalization/RezkExamples/). This experiment builds those same modules and retains its own checks.
