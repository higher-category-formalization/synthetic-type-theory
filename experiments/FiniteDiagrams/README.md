# Two triangles with arbitrary bisimplicial parameters

Run `lake build` and `lake env lean Checks.lean` from this directory. The
namespace is `RSTT.Simplicial.Split.Parameter.Pasting.Finite`. The sole
package dependency is [RezkComparison](../../formalization/RezkComparison).
The [ordinary applications](../FiniteApplications) use a separate package.

## What the finite diagram represents

Let E be the finite bi-inverse weight used in the comparison with RS A.25.
For bisimplicial sets W and X in a common universe, `equiv W X` identifies
maps from W into the power of X by the vertically discrete E with exactly
the following data over W.

| Part | 01 | 12 | 02 |
| --- | --- | --- | --- |
| Left triangle | e | l12 | constant at the source of e |
| Right triangle | r01 | e | constant at the target of e |

Here e is a map from W times the interpreted line to X. Both triangles are
maps from W times the interpreted triangle. The two reverse edges each
have the expected endpoints by `Data.src_l12`, `Data.tgt_l12`,
`Data.src_r01` and `Data.tgt_r01`. They may be chosen independently.
There are no fibrancy or Segal hypotheses in this representation.

`face01`, `face02` and `face12` compare the sides used in the split §5
pasting construction with the cofaces of the ordinary standard simplex.
`adjunct` moves the weight across the exponential adjunction and then uses
the adjunction between vertical discreteness and the zero row. This gives
maps into the zero row of the **power by W**. Thus all vertical parameters
are retained. The two horn conditions are precisely the four equations
above by `left_iff` and `right_iff`. Existence uses `Weight.glue` and
uniqueness uses `Weight.ext` on the pushouts. The resulting bijection is
natural in W by `natural`.

## Maps out of the representing power

The three restrictions and their corresponding HCFP arrows are related
by isomorphisms of arrows. The proof uses the actual exponential
evaluation and its naturality in the weight.

| Map | Action | Weight inclusion | Comparison |
| --- | --- | --- | --- |
| `source` | Initial vertex of the shared edge | `Weight.source` | `sourceIso` |
| `edge` | Shared edge | `Weight.edge` | `edgeIso` |
| `first` | Initial vertex of a line | `Weight.src` | `firstIso` |

`source_edge` computes the composite. `identity` chooses both triangles
constant, with the computation rules `identity_at`, `source_identity`
and `edge_identity`. These describe the geometric degeneracy. A comparison
with the syntactic proof of identity-to-isomorphism at reflexivity
is proved in [RezkGeometry.Identity](../../formalization/RezkGeometry/RezkGeometry/Identity.lean)
for the underlying edge. The based comparison for the full diagrams is
in [RezkGeometry.Based](../../formalization/RezkGeometry/RezkGeometry/Based.lean).

On a Segal space, `source_iff` identifies the Reedy trivial fibration
condition on `source` with Rezk completeness. On a complete Segal space,
`edge_iff` identifies the same test on `edge` with geometric discreteness.
`first_iff` gives the corresponding statement for `first` directly from
the definition of that geometric test. The proof of `edge_iff` uses
cancellation and the ambient lifting theorem for spaces with Kan zero row.

The checks scan the entire package for axioms beyond `propext`,
`Classical.choice` and `Quot.sound` and verify selected proof dependencies.

The canonical Lean sources for FiniteDiagrams now live in [formalization/RezkGeometry](../../formalization/RezkGeometry). This experiment builds those same modules and retains its own checks.
