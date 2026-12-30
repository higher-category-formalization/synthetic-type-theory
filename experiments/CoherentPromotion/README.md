# A dependent horn extension from horizontal lifts

The target is the promotion step in LICS 2026, Theorem 26 on p. 52:13.
The local condition of the published theorem includes the triangle
and the path between its restrictions at the initial vertex. The earlier
arXiv v1 formulation used a closure of local lifts under composition.
The construction here uses no composition hypothesis.
All terms live in `FlatParameters`. The family below takes values in
the bottom universe.

## First review, the boundary

[PromotionBoundary](../../formalization/FlatParameters/FlatParameters/PromotionBoundary.lean)
and [PromotionMatch](../../formalization/FlatParameters/FlatParameters/PromotionMatch.lean)
work over arbitrary small types. Suppose evaluation `k : S → A` admits
`f : A → S` with `k ∘ f ~ id`, and `l : G → A`. To compare the records
`(f x, g, p)` in the sum of `k s = l g`, first identify their G coordinates,
then use contractibility of the fiber of `k ∘ f` at `l g`.
This retains arbitrary paths p. It requires no set condition on A.

[PromotionExtension](../../formalization/FlatParameters/FlatParameters/PromotionExtension.lean)
applies the argument to a square `D : I → I → U` and operations
`M(i,j,h) : D(j,j) → D(i,j)` for `h : j ≤ i` with `M(j,j,refl) ~ id`.
The bottom side through x is `f(x)(i) = M(i,0,botLe i)(x)`.
Given a diagonal g, take `T(g)(i,j,h) = M(i,j,h)(g j)`.
Restriction of T gives the entire boundary record. Its corner is
the action of T on uniqueness of the two order witnesses.
The comparison with `(f(x), g, p)` uses the first review argument.

## Second review, the horizontal operation

[PromotionCurves](../../formalization/FlatParameters/FlatParameters/PromotionCurves.lean)
constructs a line `r ↦ j ∨ (i ∧ r)` with explicit endpoint equalities.
[PromotionSegment](../../formalization/FlatParameters/FlatParameters/PromotionSegment.lean)
takes transport along this line in row j, correcting the source and target
using the endpoint equalities. For i = j, absorption and function
extensionality identify the line with the constant one. The interval is
a set, so the endpoint corrections may be compared with reflexivity.
This proves the required unit for M from the endpoint computation for
the constant line at j. The computation is only propositional.

## Third review, the actual input

[PromotionRows](../../formalization/FlatParameters/FlatParameters/PromotionRows.lean)
specializes both steps to the actual interval constants. Its inputs are

* a square D,
* `H : Π j:I, Π l:I→I, hasLocal (λ r. D(l r,j))`,
* the endpoint law at `l = λ _. j` saying the chosen lift from x ends at x.

Transport sends x to the terminal value of the chosen section.
`startLocalTyped` gives `f(x)(0)=x` and `boundLocalTyped` gives the
restriction equality for every x, g and p. The proof uses the chosen
sections from H. At this stage neither their universal property nor
iso-innerness is needed. The endpoint law remains an explicit premise.

The fourth review below compares this side with the selected lift.
Contractibility of extension fibers on arbitrary triangles remains
an additional obligation for the full theorem.

The individual modules were checked in a private pilot directory before
the package build. [Examples.lean](Examples.lean) applies both terms and
exposes the full restriction equality by reducing the predicate code.

```sh
cd formalization/FlatParameters
lake build FlatParameters.PromotionRows
lake env lean -j1 ../../experiments/CoherentPromotion/Examples.lean
```

## Fourth review, recovering the specified local section

[PromotionDiagonal](../../formalization/FlatParameters/FlatParameters/PromotionDiagonal.lean)
works with `A : I → U` and a square `m : Π i j, A j` with `m(i,0)=x`.
A path to the same constant on the bottom edge can be adjusted to
compute to reflexivity at the common corner. Use the disjunction
eliminator on the two prescribed paths, then cancel restriction to the
inner horn. Only innerness of `λ _ j. A j` is used.
The result gives `m(j,j)=m(1,j)` for each j.

Write `s(i,r)` for a section evaluated at r on the segment from 0 to i.
[PromotionAxes](../../formalization/FlatParameters/FlatParameters/PromotionAxes.lean)
applies the diagonal lemma to the two squares
`s(i ∨ j,j)` and `s(j,i ∨ j)`, with their values corrected to lie over j.
Their diagonals agree by idempotence. Their terminal columns give
`s(1,j)` and `s(j,1)`, respectively. The first square has constant
start by the specified starting equation for each lift. For the
second, the chosen lift of the constant line must be pointwise constant.

[PromotionClip](../../formalization/FlatParameters/FlatParameters/PromotionClip.lean)
uses exactly the segments and endpoint markings of the preceding
construction. [PromotionRecovery](../../formalization/FlatParameters/FlatParameters/PromotionRecovery.lean)
takes A to be the bottom row of D, extracts the chosen sections from H
and identifies the normalized bottom side with `fst (H 0 id x)` as
sections. [PromotionLocalSide](../../formalization/FlatParameters/FlatParameters/PromotionLocalSide.lean)
transports the latter's `TT.localEdge` witness to that very normalized
side. Its two extra premises on the row are the literal inner horn
test above and the pointwise computation for the constant line through 0.
[SideExamples.lean](SideExamples.lean) checks the resulting lifting
law including its entire homotopy fiber.

The comparison uses no composition condition on selected lifts.
The contraction just obtained is for the row family `A(i)` in a
triangle. Contractibility for an arbitrary family `D(i,j)` still
requires a separate argument.

```sh
cd formalization/FlatParameters
lake build FlatParameters.PromotionLocalSide
lake env lean -j1 ../../experiments/CoherentPromotion/SideExamples.lean
```

## Fifth review, the remaining equation

[PromotionReduction](../../formalization/FlatParameters/FlatParameters/PromotionReduction.lean)
turns the geometric uniqueness question into a single recovery equation.
For any triangle t whose side is locally cocartesian in the bottom row,
it remains to show

```text
T(diag t) = t.
```

This equation compares the underlying sections of the square on the
triangle. No equation in a homotopy fiber or extra computation on
boundary paths occurs in this premise.

The reduction has three steps.

1. [PromotionSlide](../../formalization/FlatParameters/FlatParameters/PromotionSlide.lean)
   replaces the normalized side by any specified local side.
   Lemma 31, via `Realization.obligation` and `LocalSelection.reattach`,
   gives propositionality of the choice with its specified starting
   path from the pointwise Segal and Rezk conditions on the bottom row.
   This is where the prescribed comparison of the starting points matters.
2. [PromotionCover](../../formalization/FlatParameters/FlatParameters/PromotionCover.lean)
   restricts both sides of the boundary map by a proposition P on its
   target. A section and retraction on the corresponding underlying
   objects determine a quasi-inverse on the dependent sums.
   [PromotionFibers](../../formalization/FlatParameters/FlatParameters/PromotionFibers.lean)
   uses `Vertical.reflectTyped` to recover contractibility of the
   original fiber at each boundary satisfying P.
3. Take P to say that the bottom side is locally cocartesian.
   [PromotionAtData](../../formalization/FlatParameters/FlatParameters/PromotionAtData.lean)
   supplies the explicit extension, its starting equation, and the
   local-edge property from the previous reviews. The earlier row
   assumptions and both constant-line computations remain explicit.
   [ReductionExamples.lean](ReductionExamples.lean) exposes the
   quantified conclusion and reduces the premise to the equation above.

```sh
cd formalization/FlatParameters
lake build FlatParameters.PromotionReduction
lake env lean -j1 ../../experiments/CoherentPromotion/ReductionExamples.lean
```

## Review 6. Interpolation and cancellation on a row

1. [PromotionStages](../../formalization/FlatParameters/FlatParameters/PromotionStages.lean)
   interpolates from j to i by s = j ∨ (i ∧ k) when j ≤ i. The dependent
   family may use both proofs j ≤ s and s ≤ i. Their uniqueness follows
   from the order laws. No general uniqueness of identity proofs is used.
2. [PromotionStagesAt](../../formalization/FlatParameters/FlatParameters/PromotionStagesAt.lean)
   supplies the two diagonal vertices and both endpoint identifications.
   A comparison of the triangles at k = 0 and k = 1 then requires vertex
   detection and constancy of the value at (1,0). [PromotionMiddle](../../formalization/FlatParameters/FlatParameters/PromotionMiddle.lean)
   computes that vertex from a comparison on the bottom row.
3. [PromotionInterpolant](../../formalization/FlatParameters/FlatParameters/PromotionInterpolant.lean)
   normalizes the segment transport on all rows, by repeating each row
   in the second variable. [PromotionRowEquality](../../formalization/FlatParameters/FlatParameters/PromotionRowEquality.lean)
   compares triangles with the same diagonal, assuming uniqueness of
   the marked sides at a specified starting point and contractibility
   of one boundary fiber. This retains the specified path between the
   two starting values. The next step is to specialize this criterion
   to the actual local edges on the bottom row.

```sh
cd formalization/FlatParameters
lake build FlatParameters.PromotionRowEquality
lake env lean -j1 ../../experiments/CoherentPromotion/InterpolationExamples.lean
```

## Review 7. Recovery from the diagonal

1. [PromotionRowCancel](../../formalization/FlatParameters/FlatParameters/PromotionRowCancel.lean)
   applies the row comparison to the literal boundary map. The local-edge
   proof on the second side supplies contraction for the specified pair
   of sections and common starting path.
2. Let z be a triangle. At (i,j), transport z(s,j) along the horizontal
   segment from s to i. At j = 0 this gives a triangle with local
   bottom side. Its diagonal equals the original side of z by the
   constant-line rule. The repeated side of z also has that diagonal,
   and its side is local by hypothesis.
   [PromotionTransportSide](../../formalization/FlatParameters/FlatParameters/PromotionTransportSide.lean)
   therefore supplies the row comparison and the missing vertex.
3. [PromotionRebuildBeta](../../formalization/FlatParameters/FlatParameters/PromotionRebuildBeta.lean)
   checks that the endpoint s = j gives precisely the extension from
   the diagonal. The endpoint s = i gives z by the same constant-line
   rule. [PromotionReconstruction](../../formalization/FlatParameters/FlatParameters/PromotionReconstruction.lean)
   supplies the last premise of the restriction criterion. The
   constant-line rule on all rows already suffices for the normalization
   step. The earlier diagonal unit premise is retained in the shared
   telescope. The theorem still takes vertex detection as an input.
   [ReconstructionExamples.lean](ReconstructionExamples.lean) combines
   this proof with the earlier fiber criterion and the conversion to
   restriction equivalence with the bottom side fixed.

```sh
cd formalization/FlatParameters
lake build FlatParameters.PromotionReconstruction FlatParameters.FixedHorn
lake env lean -j1 ../../experiments/CoherentPromotion/ReconstructionExamples.lean
```

## Review 8. Intrinsic triangles and fixed sides

1. [TriangleCorner](../../formalization/FlatParameters/FlatParameters/TriangleCorner.lean)
   allows the type above a pair (i,j) to depend on the witness of j ≤ i.
   Transport between the two witnesses at (0,0) comes with an action
   on every section over those witnesses. Path induction compares this
   pair with the identity and ordinary path action when the family
   ignores the witness. Both components must be compared together.
2. [TriangleEdgeBeta](../../formalization/FlatParameters/FlatParameters/TriangleEdgeBeta.lean)
   checks that the restriction over a square with the ordinary action
   gives the same fixed-edge map as the original square test.
   [TriangleOverPlane](../../formalization/FlatParameters/FlatParameters/TriangleOverPlane.lean)
   applies this to the actual theorem for squares.
3. [TriangleOrderTransfer](../../formalization/FlatParameters/FlatParameters/TriangleOrderTransfer.lean)
   applies the sorting retraction at each element of Δ². Extensionality
   transports the whole test along a single path of triangles, including
   the original edge and the path naming it. The result
   [TrianglePromotion](../../formalization/FlatParameters/FlatParameters/TrianglePromotion.lean)
   works over every map Δ² → X, for an arbitrary base universe and small
   fibers. [TriangleExamples.lean](TriangleExamples.lean) checks the
   expansion of the test to the map on marked boundaries. Comparing
   its total space with the pullback formula for ρ is a separate step.

```sh
cd formalization/FlatParameters
lake build FlatParameters.TrianglePromotion
lake env lean -j1 ../../experiments/CoherentPromotion/TriangleExamples.lean
```

## Review 9. Restriction over the type of triangles

1. [RhoLift](../../formalization/FlatParameters/FlatParameters/RhoLift.lean)
   constructs a contraction of the fiber of the map of sums at an
   individual target. RhoInsert, RhoNormal and RhoPair use the
   contraction in the corresponding vertical fiber and path induction
   on the path between base points. This retains the paths between
   triangles and requires no uniqueness of identity proofs.
2. [RhoFixed](../../formalization/FlatParameters/FlatParameters/RhoFixed.lean)
   uses Vertical.lift for the path naming a fixed total arrow. The
   individual contractions in RhoFaceFiber come from Triangular.fixedEdge.
   [RhoPointwise](../../formalization/FlatParameters/FlatParameters/RhoPointwise.lean)
   compares the induced predicate on that first edge with the local
   condition on the original family, including the projection and η paths.
3. [RhoRestriction](../../formalization/FlatParameters/FlatParameters/RhoRestriction.lean)
   derives the fixed-arrow equivalence over all base triangles at once.
   [RhoExamples.lean](RhoExamples.lean) expands the map and the two path
   spaces for X in U₀ or U₁ and A with small fibers. Both the source
   and the target still use sections above base triangles. The literal
   function space into Σ X A and the pullback of horn diagrams require
   separate comparisons.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoRestriction
lake env lean -j1 ../../experiments/CoherentPromotion/RhoExamples.lean
```

## Review 10. The function space of total diagrams

1. [RhoExtract](../../formalization/FlatParameters/FlatParameters/RhoExtract.lean)
   and [RhoJoin](../../formalization/FlatParameters/FlatParameters/RhoJoin.lean)
   split functions with domain in U₀ and small displayed fibers over
   X in U₀ or U₁. At the larger level the retraction uses GlobalExt.
   In the inverse law the pair of a diagram and a section changes
   along the propositional η of the diagram.
2. [RhoCoordinates](../../formalization/FlatParameters/FlatParameters/RhoCoordinates.lean)
   checks computation of uncurrying by eliminating both Σ constructors.
   RhoCurry supplies the inverse paths. RhoProjection combines the two
   equivalences for Δ², without ignoring the order witness.
3. [RhoInduced](../../formalization/FlatParameters/FlatParameters/RhoInduced.lean)
   moves a path naming an edge by path induction and composes the
   induced maps on the fibers. [RhoEta](../../formalization/FlatParameters/FlatParameters/RhoEta.lean)
   gives the commuting path using the Σ-η comparison. Thus RhoSource
   uses the first edge H ∘ edge01 of an actual triangle H : Δ² → Σ X A.
   [SourceExamples.lean](SourceExamples.lean) checks the evaluation
   of the map on both projections. The target is still a boundary
   section over a base triangle.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoSource
lake env lean -j1 ../../experiments/CoherentPromotion/SourceExamples.lean
```

## Review 11. The pullback of the displayed horn projection

1. [RhoHorn](../../formalization/FlatParameters/FlatParameters/RhoHorn.lean)
   defines the two outgoing edges together with their path at the
   common vertex. Above them are sections with a path after transport.
   RhoHornFaces computes the two edges and their common-vertex path
   from a triangle. RhoCorner uses path induction to compare the old
   transport on order witnesses with transport over that base path.
2. [RhoReplace](../../formalization/FlatParameters/FlatParameters/RhoReplace.lean)
   changes only the common-vertex proof. RhoHornStep and RhoSpecialize
   give the equivalence for each triangle. RhoPullback uses the display
   projection comparison, including its inverse path on arbitrary
   points of the fiber. RhoBoundary assembles the global comparison by
   inserting a reflexive path in the horn type.
3. [RhoPreserves](../../formalization/FlatParameters/FlatParameters/RhoPreserves.lean)
   verifies by calculation that the displayed map preserves the first
   edge. RhoArrow applies the comparison to the restriction on the
   fibers of this edge and derives its invertibility for any locally
   cocartesian arrow. [PullbackExamples.lean](PullbackExamples.lean)
   checks the pullback, both base faces, and the labeled restriction.
   The remaining presentation comparison exchanges the displayed horn
   for the two total edges and a single path in Σ X A.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoArrow
lake env lean -j1 ../../experiments/CoherentPromotion/PullbackExamples.lean
```

## Review 12. Two ordinary edges in the total space

1. The input consists of two functions into `Σ X A` and a path between
   their values at a common point. The type of endpoints is arbitrary.
   [RhoPairPaths](../../formalization/FlatParameters/FlatParameters/RhoPairPaths.lean)
   specializes the identity-system construction to these two points.
   Starting the path elimination at an arbitrary element of the sum
   avoids treating a pair of projections as definitionally equal to it.
2. [RhoTwoEdges](../../formalization/FlatParameters/FlatParameters/RhoTwoEdges.lean)
   uses the equivalence for a function into a sum twice, then the path
   equivalence. [RhoRegroup](../../formalization/FlatParameters/FlatParameters/RhoRegroup.lean)
   moves both projected edges and the base path into one horn.
   Its inverse laws use dependent elimination down to six components
   in each order. In particular the path between sections is retained.
3. [RhoTotalHorn](../../formalization/FlatParameters/FlatParameters/RhoTotalHorn.lean)
   composes the two equivalences for any small pointed type and any
   family of small types on a base at either level. [HornExamples.lean](HornExamples.lean)
   reconstructs the domains and checks computation of the first
   projected edge, the second section and both fields of the path
   code. The comparison over the base is the next check.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoTotalHorn
lake env lean -j1 ../../experiments/CoherentPromotion/HornExamples.lean
```

## Review 13. The two pullbacks over the first edge

1. [RhoPathProjection](../../formalization/FlatParameters/FlatParameters/RhoPathProjection.lean)
   uses path induction in the total type. The first component of the
   code of an arbitrary path is identified with the action of the
   first projection. [RhoOuterProjection](../../formalization/FlatParameters/FlatParameters/RhoOuterProjection.lean)
   applies the path to a constructor of base horns. Reduction of the
   comparison shows the square over the base horn commutes.
2. [RhoOuterEquivalence](../../formalization/FlatParameters/FlatParameters/RhoOuterEquivalence.lean)
   computes the actual interval instance of the preceding equivalence.
   [RhoOrdinaryHorn](../../formalization/FlatParameters/FlatParameters/RhoOrdinaryHorn.lean)
   compares the recovered first edge with the given total arrow using
   the same eta path as the restriction of a total triangle.
3. [RhoOuterFiber](../../formalization/FlatParameters/FlatParameters/RhoOuterFiber.lean)
   applies the equivalence over the horn to the fiber at every base
   triangle and totalizes it. [RhoOuterFixed](../../formalization/FlatParameters/FlatParameters/RhoOuterFixed.lean)
   applies the fiber comparison a second time, this time over a total
   arrow. [OrdinaryExamples.lean](OrdinaryExamples.lean) checks these
   judgments against the resulting explicit expressions, with both
   of their path arguments. The remaining map comparison concerns
   restriction of a total triangle into this target.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoOuterPullback
lake env lean -j1 ../../experiments/CoherentPromotion/OrdinaryExamples.lean
```

## Review 14. Restriction of the total diagram

1. [RhoProjectionAction](../../formalization/FlatParameters/FlatParameters/RhoProjectionAction.lean)
   proves the action of the first projection on the common-vertex
   path agrees with the action of the projected diagram.
   [RhoActualMap](../../formalization/FlatParameters/FlatParameters/RhoActualMap.lean)
   uses this path to land in the ordinary homotopy pullback. The
   restriction to the first face is a computation.
2. In [RhoCornerCode](../../formalization/FlatParameters/FlatParameters/RhoCornerCode.lean)
   a point is a base path, a path over it and an equality after
   applying a map to the base path. The latter map can insert the
   path as the third component of a base horn. RhoCornerTotal and
   RhoCornerDisplayed define two such points by encoding the path
   of total vertices or by comparing transports of the sections.
   RhoCodeOrigin checks both reduce to the same point at reflexivity.
3. [RhoCodeComparison](../../formalization/FlatParameters/FlatParameters/RhoCodeComparison.lean)
   derives their agreement for arbitrary order witnesses by path
   induction. [ActualExamples.lean](ActualExamples.lean) computes
   both faces, their source path and preservation of the first edge.
   Comparing entire restrictions on the fibers is a further step.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoCodeComparison
lake env lean -j1 ../../experiments/CoherentPromotion/ActualExamples.lean
```


## Review 15. The ordinary restriction on the fibers

1. [RhoPointMarker](../../formalization/FlatParameters/FlatParameters/RhoPointMarker.lean)
   inserts any common-vertex code into the two-edge horn. Its first
   total edge is independent of the chosen code, by the same eta
   path used when splitting a total triangle. RhoCodePreimage identifies
   the domain of insertion with the type used in Review 14.
2. [RhoCodeAction](../../formalization/FlatParameters/FlatParameters/RhoCodeAction.lean)
   sends the comparison of the two codes to a path in the homotopy
   pullback over the given arrow. This construction uses any path
   from the first edge to that arrow. RhoCodeAtArrow specializes to
   the point of the source fiber. The remaining calculations use
   [RhoSpine](../../formalization/FlatParameters/FlatParameters/RhoSpine.lean)
   to reduce along eliminators and compare the surviving fields.
   Each successful check has a proof of the original conversion
   relation. The eta term is represented by a variable during the
   comparison and restored by simultaneous substitution.
3. [RhoSquareTyped](../../formalization/FlatParameters/FlatParameters/RhoSquareTyped.lean)
   obtains the actual commuting square, with a path over every
   point of each source fiber. [RhoOrdinaryRestriction](../../formalization/FlatParameters/FlatParameters/RhoOrdinaryRestriction.lean)
   cancels the equivalence from Review 13 against the displayed
   restriction of Review 11. [RestrictionExamples.lean](RestrictionExamples.lean)
   tests both levels against independently written ordinary
   pullbacks. Only pointwise Rezk fibers, innerness and the
   coherent lifting hypothesis are required for the family.

```sh
cd formalization/FlatParameters
lake build FlatParameters.RhoOrdinaryRestriction
lake env lean -j1 ../../experiments/CoherentPromotion/RestrictionExamples.lean
```
