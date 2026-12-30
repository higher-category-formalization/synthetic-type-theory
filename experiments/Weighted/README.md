# Weighted limits, horn tests and relative matching maps

[RS v5, Appendix A.3](https://arxiv.org/pdf/1705.07442v5#page=74) · [Preceding experiment](../Simplicial/README.md) · [Research goals](../../research-goals.md)

The experiment proves the equivalence in [A.21](https://arxiv.org/pdf/1705.07442v5#page=75)
**as an equivalence of explicit lifting tests**. It also compares both
families of weighted tests in A.23, for all dimensions. The proofs work
for an arbitrary bisimplicial set X. No model structure, Reedy fibrancy
hypothesis or universe of the object language is needed for the tests.

## Use from ordinary Lean

Import `Weighted`. The example takes the relative matching hypothesis
for (A.22) and extracts a statement in simplicial sets about a specific
Foundation horn. The same proof works at any inner vertex in any dimension.

```lean
import Weighted
open RSTT RSTT.Simplicial RSTT.Simplicial.Transfer RSTT.Simplicial.Transfer.Weighted
universe u

example (X : Double.{u}) (h : MatchingTest (Double.a22 X)) :
    BoundaryTest (restriction (inclusion (hornInSimplex 3 2)) X) :=
  (shape_horns X).mpr ((a21_matching X).mpr h) 3 2 (by decide) (by decide)
```

The predicates use the following conventions.

- `BoundaryTest` asks for lifts against every inclusion ∂Δ[n] → Δ[n].
- `HornTest X` applies that test to {Δ[d],X} → {Λᵈⱼ,X} at each
  0 < j < d. The horizontal direction is the categorical direction.
- `RectangleTest` uses all bisimplicial rectangle boundaries.
- `MatchingTest` applies `BoundaryTest` to each relative matching map.
- `ShapeHornTest` uses the images of the actual RSTT inclusions
  `hornInSimplex d j` in the weighted limit. Likewise `Double.rs55 X`
  uses `horn₂₁InSimplex` in an internal power.

[Weighted.lean](../../formalization/Diagrams/Weighted.lean) assembles the results.

| Declaration | Equivalence or application |
| --- | --- |
| `a21_matching X` | `HornTest X ↔ MatchingTest (Double.a22 X)` |
| `shape_matching X` | `ShapeHornTest X ↔ MatchingTest (Double.rs55 X)` |
| `shape_generators X` | `ShapeHornTest X` iff weighted restriction along every Dₘ ↪ Δ[m] × Δ[2] in the RSTT presentation passes the boundary test |
| `nerve C` | `ShapeHornTest C.object` for the vertically discrete nerve of any ordinary category in the preceding experiment |

The nerve example starts with the inverse to restriction of internal
powers constructed in [Simplicial](../../formalization/Diagrams/Simplicial/Comparison.lean).
It obtains lifting for all inner horns, including the map for the
missing face of 5.16. None of these statements assumes an interpretation
of ordinary RSTT derivations in simplicial spaces.

## Adjunctions and tests

[Adjunction](../../formalization/Diagrams/Weighted/Adjunction.lean) defines the weighted limit by

```text
{K,X}ₙ = Hom(K ⊠ Δ[n], X).
```

It proves both inverse equations for transposition between maps
K ⊠ L → X and L → {K,X}, with naturality in all three inputs. The
levels of K, L and X may live in independent Lean universes. Maps in
the resulting simplicial set remember the vertical simplicial action.
The exponential X^(K ⊠ Δ[0]) in [Power](../../formalization/Diagrams/Simplicial/Power.lean)
retains both simplicial actions.

[Pasting](../../formalization/Diagrams/Weighted/Pasting.lean) proves a pushout universal property
for pairs of subobjects given by a cover with its intersection.
[Walls](../../formalization/Diagrams/Weighted/Walls.lean) applies it to the horizontal subobject
P ⊆ A and the vertical boundary ∂Δ[n] ⊆ Δ[n]. This pairs a horizontal
inclusion with a vertical boundary by the external pushout product.
The single condition on a point (x,b) is that x lies in P or b omits
a vertex.

[Interchange](../../formalization/Diagrams/Weighted/Interchange.lean) exhibits two pushout
presentations of the *same* subobject of (Δ[m] × A) ⊠ Δ[n].
The conditions on a triple (a,x,b) are

```text
(a omits a vertex or b omits a vertex) or x ∈ P
(a omits a vertex or x ∈ P) or b omits a vertex.
```

The first describes the rectangle boundary paired with P ⊆ A
by the cartesian pushout product. The second is the external pushout
product of a horizontal union with the vertical boundary. The proofs
glue natural maps and transport extensions over the resulting domain.

In [Tests](../../formalization/Diagrams/Weighted/Tests.lean), `second` combines these presentations,
the original exponential adjunction and the weighted adjunction.
For P = Λ²₁ and A = Δ[2], `a22_level X m n` gives

```text
Lifts(∂(Δ[m] ⊠ Δ[n]), A.22)
  ↔ HasLift(∂Δ[n] → Δ[n], {Δ[m] × Δ[2],X} → {Dₘ,X})
Dₘ = (∂Δ[m] × Δ[2]) ∪ (Δ[m] × Λ²₁).
```

[Matching](../../formalization/Diagrams/Weighted/Matching.lean) identifies {Δ[m],X} with the
vertical column Xₘ by Yoneda. Using {∂Δ[m],X} as MₘX it constructs
the comparison to the pullback

```text
{Δ[m],X} → MₘX ×_{MₘY} {Δ[m],Y}
```

for any map X → Y. The theorem `matching_test` identifies its boundary
tests in all degrees with the rectangle tests for that map.

## Foundation 5.20 and A.23(2)

[Shapes](../../formalization/Diagrams/Weighted/Shapes.lean) uses the shape expression
[`Ordinary.pushoutProduct`](../../formalization/Foundation/Foundation/RSTT/Ordinary/Derived/Extension/ProductFaces.lean)
from the proof of 4.2. In the order needed for A.23(2), the left
inclusion is the boundary of Δ[m], and the right inclusion is Λ²₁
in Δ[2]. `comparePushoutRight` checks the inclusion field of
[`InnerAnodyne.pushoutRight`](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Anodyne.lean)
directly, given the corresponding provider of relative extensionality.
`compare520At` applies to any derivation of this inclusion. The
interpretation retains the underlying value at a point, independently
of its membership proof.

For each inclusion a presentation records an isomorphism on its
target and an exact membership criterion on its source. The product
of presentations uses `contains_product` and `contains_union`.
Applying it to the boundary and horn presentations from the
[Simplicial package](../../formalization/Diagrams/Simplicial/Boundary.lean) gives a
commuting square with isomorphisms on both sides between Dₘ ↪ Δ[m] × Δ[2]
and the interpretation of the shape inclusion. The comparison
continues through weighted restriction, including the induced map.
Semantic validation of the internal contraction term of 5.20 and its
relative extensionality premise is a further problem.

## The combinatorial step at all dimensions

[Filtration](../../formalization/Diagrams/Weighted/Filtration.lean) proves `a23_tests`. This is the
consequence of A.23 needed for A.21, with **both** implications proved
directly. The proof uses only finite constructions at each dimension.

### From the generators to all inner horns

1. The two transpositions convert all generator tests into the
   rectangle tests on (A.22).
2. [Coface](../../formalization/Diagrams/Weighted/Coface.lean) attaches the missing horizontal
   face to a horn and then fills the full rectangle. The common part
   is exactly the smaller rectangle boundary, including the vertical
   condition. Thus (A.22) also lifts against the external pushout
   product of a horizontal horn and any vertical boundary.
3. [Retract](../../formalization/Diagrams/Weighted/Retract.lean) uses an explicit monotone map.
   For an inner vertex j of [d], classify an index i by whether it
   is less than, equal to or greater than j, giving c(i) in [2].
   Send (i,b) to i when b = c(i) and to j otherwise. This map is
   a left inverse to i ↦ (i,c(i)). If the [d]-coordinate misses a
   vertex other than j, the output still misses it. If the second
   coordinate omits 0 or 2, the output omits 0 or d respectively.
   Applied to simplices and carried along the vertical coordinate,
   this gives the required retract. This is a construction on ordinal
   maps. Its use of a case distinction does not introduce any new
   syntactic operation on points.

### From all inner horns to the generators

A simplex of Δ[m] × Δ[2] outside Dₘ reaches every horizontal vertex and
both extreme rows. Let a be its last horizontal position in row 0 and
b its first in row 2. Monotonicity gives 0 ≤ a ≤ b ≤ m.
[Grid](../../formalization/Diagrams/Weighted/Grid.lean) and [Filtration](../../formalization/Diagrams/Weighted/Filtration.lean)
run through a in increasing order and b in decreasing order.
The stages are predicates stable under all simplex operators. At a
fixed pair (a,b) there are up to two attachments indexed by e.

- For e = 0 and a < b, add the simplex whose three rows have horizontal
  positions [0,a], [a,b) and [b,m].
- For e = 1, add the simplex with rows [0,a], [a,b] and [b,m].

[Rows](../../formalization/Diagrams/Weighted/Rows.lean) numbers these vertices by an ordinal of
dimension m+1+e. The vertex (a,1) has index a+1, strictly between the
ends. [Cells](../../formalization/Diagrams/Weighted/Cells.lean) proves that the intersection with
the preceding stage is exactly the horn omitting the face at a+1.
Indeed, among simplices of this cell, hitting every horizontal vertex,
hitting (a,0) and (b,2), and also hitting (b,1) when e = 1 and a < b
amount to hitting every vertex except possibly (a,1). An explicit rank
map factors each new simplex through the cell. This includes all
degeneracies. For m = 0 the sole attachment is the original 2-horn.

[Attachment](../../formalization/Diagrams/Weighted/Attachment.lean) pairs each such step with
the given vertical boundary. A horn lift extends a map on the old
stage, with the full vertical boundary fixed throughout. The final
stage covers the entire product.

## What remains for Proof Transfer

The comparison of lifting properties is unconditional. For a Reedy
fibrant simplicial space the statement of A.21 uses **trivial
fibrations**. Connecting that terminology to this Lean proof still
requires the following identifications in the intended libraries.

- Identify boundary lifting with trivial fibrations of simplicial
  sets. Identify the weighted relative matching maps with those in
  the chosen Reedy model structure and prove its characterization
  of trivial fibrations. Reedy fibrancy of a particular interpreted
  type must also be established separately.
- The proof of `a23_tests` avoids a general construction of saturated
  classes. The literal equality of the classes generated under coproduct,
  pushout, retract and sequential composition in Lemma A.23 remains
  open as a standalone categorical theorem.
- The interpretation of ordinary Π, extension types, identity types,
  `isEquiv`, `isContr` and their equality rules in the chosen model
  must validate the actual internal proofs of 5.5 and 5.20. One needs
  to identify the interpreted restriction with the map of internal
  powers and the interpreted equivalence condition with the appropriate
  lifting property. The shape comparisons here cover the inclusions,
  the induced presheaf maps and the lifting tests.
- The analogous transposition for [A.25](https://arxiv.org/pdf/1705.07442v5#page=76)
  can reuse `second` after a suitable presentation of the vertex
  inclusion in the free bi-invertible arrow. The subsequent argument
  about completeness requires additional work.

### Library interfaces to investigate

These are possible adapters identified from the Mathlib documentation.
This package checks the concrete constructions against Lean and the
local Simplicial library. It has no Mathlib dependency.

- [SSet.stdSimplex.objEquiv](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.html)
  relates a simplex to an order map. Compare our `Arrow` via its
  underlying monotone function, first checking precomposition and
  universe lifts. Then compare `rim` and `hornPart` with
  [SSet.boundary](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.html)
  and [SSet.horn](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Horn.html).
- [SSet.rlp_monomorphisms](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/CategoryWithFibrations.html)
  identifies lifting against monomorphisms with lifting against the
  Quillen generating cofibrations. An adapter would first compare
  `HasLift` with the categorical lifting property, including both
  triangles of each square.
- [Mathlib's inner anodyne pushout products](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.html)
  include `SSet.prodStdSimplex.innerAnodyneExtensions_unionProd_ι`.
  The displayed product there puts the horn first. The comparison with
  Dₘ requires the symmetry isomorphism. The general
  `SSet.innerAnodyneExtensions_pushoutObjObjι` also applies to a mono
  on the left and an inner anodyne map on the right. This offers a
  second route to the forward implication for the generator tests
  after proving compatibility with weighted limits.
- For bisimplicial sets, curry the two presheaf indices, compare
  `Double.box` with the external product and use the proven adjunction
  to characterize `limit` by its universal property. Keep the
  horizontal and vertical orientations fixed during this step.

## Reproduction

Use Lean 4.36.0 from `experiments/Weighted`.

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) tests the interface on a tetrahedral horn,
the degree-zero generator and arbitrary ordinary nerves. It traverses
all 635 imported declarations in `RSTT.Simplicial.Transfer.Weighted`,
permitting only `propext` and `Quot.sound`.
