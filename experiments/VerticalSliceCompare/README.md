# Vertical markings and the image of unstraightening

The pilot follows [LICS §6](https://doi.org/10.4230/LIPIcs.LICS.2026.52).
The Lean files that passed the checks were promoted to
[HornLifts/Preserving](../../formalization/HornLifts/HornLifts/Preserving).
[Examples](Examples.lean) use the public package. All arguments use a
simplicial base in universe u, with nerves and diagram parameters in u+1.

## Review 1. Does the marking change preserve all compositions?

A bijection on vertices of a mapping space would leave the enriched
functor laws open. The first test evaluates both sides of composition
on a common arbitrary parameter. The evaluation morphisms agree as
maps of simplicial sets. Choosing the two projections of the product
of the two enriched Hom objects gives the enriched composition law.
After raising universes, the range on each Hom is exactly the
vertex-spanned subcomplex cut out by preservation of local lifts.
The resulting enriched functor to the selected subcategory is invertible
on each Hom, and forgetting and restoring the vertical markings are
inverse on objects. This gives a strict enriched isomorphism.

## Review 2. Does the condition really cut down the arrows?

The same objects support a second quasicategory allowing all maps over
the base. Its mapping spaces are Kan by the comparison with sharp
maps from a minimally marked source to a naturally marked target.
The first quasicategory maps monomorphically into this one and the map
is bijective on vertices. To check the distinction, use the identity
of the interval and the projection of the square onto its second
factor. The diagonal is an actual edge between those objects. Its first
coordinate on the generating edge is noninvertible, so the edge
has no lift. This gives the obstruction in Cartesian orientation.

The nerves of the selected and unrestricted categories are constructed
before any appeal to the classification of fibrations. The diagram
criterion is tested also after currying. It checks all the arrows of
the combined diagram, including those in the parameter.

## Review 3. What enters the comparison with standard straightening?

The opposite base implements the cocartesian convention. The naturally
marked objects identify the enriched category of projections with the
bifibrant one. The comparison with the vertical presentation is a strict
isomorphism, and the composite forgetting to the ambient marked slice
computes on the original projection. The chosen bifibrant model uses
the model structures supplied by the HTT identity-label theorem.

Only the final comparison with functors to Cat∞ invokes the standard
straightening equivalence. Its restriction to the selected diagrams is
an equivalence of quasicategories. The inverse is up to a natural
equivalence. A lift of an ambient diagram into the selected subcategory
is unique on the nose, while its classifier is unique up to homotopy.
These conclusions apply to the simplicial presentation. Proving
classification by the internal glue term of §6.1 would additionally
require interpreting that term and comparing its evaluation with this
external map.

## Review 4. Which comparison paths does the inclusion retain?

Apply the coherent-nerve comparison to both inverse triangles of an
equivalence. Each gives an edge from the identity to the corresponding
composite in the mapping space. The mapping spaces between the chosen
vertical objects are Kan. A reversed path on the walking isomorphism
therefore supplies a cylinder over the base. Applying the inverse
criterion in HTT's unmarked Cartesian equivalence development proves
that this map preserves local lifts. As a result every diagram with a
Kan parameter lifts uniquely, and the induced map on cores is an
isomorphism.

For general diagram shapes a mixed edge can be separated into horizontal
and vertical edges. Their composite is related to it by the path from
the composition triangle. The mapping-space fibration lets the
preservation test propagate along this path. In a family varying over
a Kan complex, vertical edges are equivalences and therefore pass the
test. To see that the image is a union of connected components, reverse
the vertical edge and use a second product triangle. These proofs supply
the diagram-core image and its Kan fibration property without the
standard classification.

## Review 5. Does an ambient comparison path enlarge a classifier fiber?

The comparison square for mapping paths has identity on sources and a
monic Kan fibration on targets. Its source comparison is both a
monomorphism and a trivial Kan fibration, hence invertible. This lets
the calculation use the actual mapping-path construction after inclusion
in the unrestricted diagram core. The standard equivalence on functor
categories induces a homotopy equivalence on cores. Together these give
the endpoint factorization used for the contractibility and relative
extension results.

The diagonal test now rules out even a path to a selected diagram.
The relative extension example keeps a prescribed classifier and
comparison on a subcomplex. The strict lift to vertical presentations
still requires a separate object test. Neither the homotopy fiber of a
map into the whole marked slice nor the internal glue construction is
identified here.

## Review 6. Can the geometric lifts be computed independently?

Yes. Apply the mapping-path factorization to the identity on the core
of preserving diagrams followed by its inclusion. The new
`restriction_factor`, `liftsOver_iff`, `liftFiber_iff` and
`liftFiber_contractible` use only this calculation on the geometric side.
The standard classifier first enters when we compare the *sources* of
two mapping-path spaces.

For a family z, `compare_strict` takes either endpoint factorization to
a trivial Kan fibration over the pullback of the selected subcomplex
along z. The latter pullback is monic over the parameter. Consequently
the explicit comparison over the parameter commutes with these two
projections. Two-out-of-three proves `compareFibers_weak` even when
some vertices of z fail the test. The map keeps the path and applies
unstraightening to the source, as checked by `compareFibers_path` and
`compareFibers_source`. The independent examples exercise both steps.
The three geometric results on families and points give the mask
`00000000` in the full graph audit. The comparison gives `10011101`,
which includes the standard equivalence.

[Split diagram codes](Split.md) continues the calculation in
CategoryUniverse. It tests a single code over the whole parameter
product and compares the resulting space of choices with geometric
lifts.

## Verification

From the repository root, with the pinned Lean toolchain available, run

```sh
cd formalization/HornLifts
lake build HornLifts
lake env lean -j1 Checks.lean
lake env lean -j1 Independence.lean
lake env lean -j1 ../../experiments/VerticalSliceCompare/Examples.lean
```

The first audit checks kernel axioms and selected proof routes. The
second crosses package boundaries and compares each reachable set with
the expected presence or absence of selected results. For example, the
two quasicategory proofs and the non-fullness witness reach none of the
eight monitored declarations. The marked comparison reaches model
selection but neither classifier-existence theorem. The graph counts
types and opaque proof bodies as well as definitions.
