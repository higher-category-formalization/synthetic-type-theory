# Two composable arrows in the space classifier

This pilot uses the small Reedy left fibration classifier `Spaces` from
[DirectedUniverse](../DirectedUniverse/README.md) and the one-arrow
comparison from [DirectedInverse](../DirectedInverse/README.md).
The Lean namespace is `RSTT.Simplicial.DirectedUniverse.Triangle`.
The ambient Lean level is `u + 1` for slots in `Type u`.

## The Segal condition

[Shape](../../formalization/SpaceClassifier/DirectedTriangle/Shape.lean) proves `segal_space`,
the HCFP theorem `IsSegalSpace (obj Spaces)`. It also proves that the
actual restriction

```text
forget    Spaces^Δ[2] → Spaces^Λ[2,1]
```

is a Reedy trivial fibration. Both exponents are bisimplicial internal
homs. The shapes are horizontal and vertically discrete. The conclusion
applies to arbitrary diagram parameters and relative lifting problems.

The proof uses three steps.

1. [Coordinates](../../formalization/SpaceClassifier/DirectedTriangle/Coordinates.lean) writes the triangle
   as `u ≤ t`. The spine satisfies the further disjunction `u = 0 ∨ t = 1`.
   [Square](../../formalization/SpaceClassifier/DirectedTriangle/Square.lean) constructs a two-step collage for
   any composable maps of left fibrations A → B → C over Γ. First form the
   one-step collage for A → B over Γ × I, then map it to C × I and take
   the next collage. Its restriction to the triangle supplies a family.
   The left tests follow by pullback and two applications of
   `Inverse.closed`. The fiber presentations use slots at the maximum of
   the three input levels. `Corners.align` fixes all three prescribed codes
   and their elements exactly.
2. [Motion](../../formalization/SpaceClassifier/DirectedTriangle/Motion.lean) and
   [Recovery](../../formalization/SpaceClassifier/DirectedTriangle/Recovery.lean) compare any family to the
   one rebuilt from its two short edges and their transport functions.
   Sweeping t forward by maximum keeps u fixed and stays inside either
   shape. Use (A.29) to lift this sweep while imposing the chosen action
   at the origin and the constant lift on the whole right edge. Now
   sweep along the right edge by the earlier one-arrow construction.
   The two compatibility equations give a map to the nested collage.
   [Vertices](../../formalization/SpaceClassifier/DirectedTriangle/Vertices.lean) proves that at horizontal
   degree zero this map preserves raw elements and is bijective in every
   vertical degree. The vertex criterion for maps of left fibrations,
   followed by ordinary univalence, gives a vertical homotopy of codes.
3. [Equivalence](../../formalization/SpaceClassifier/DirectedTriangle/Equivalence.lean) uses the same argument
   twice, on the full triangle and on the spine, giving both homotopies
   for one weak inverse of restriction. The inverse need not fix the
   short edges strictly. The identification with the Foundation horn and
   its Reedy fibration theorem upgrade the weak equivalence to triviality.
   The split-model comparison and (A.21) then give the HCFP statement.

## The middle face

[Composition](../../formalization/SpaceClassifier/DirectedTriangle/Composition.lean) proves `Based.composition`
for every triangle over every parameter Γ in level `u + 1`.
The action of d₁ agrees up to vertical homotopy with the composite of
the action of d₂ followed by that of d₀. The homotopy stays over the two
endpoint codes. The maps in this comparison are the actual transports
of `Action.comparison`.

[Lift](../../formalization/SpaceClassifier/DirectedTriangle/Lift.lean) retracts the square onto the triangle
by sending (t,u) to (t,min(t,u)). Use the prescribed lift of d₂ as
initial data and that of d₀ as the relative condition at t = 1 for
(A.29). Restriction to the diagonal gives a lift computing the composite.
[Relative](../../formalization/SpaceClassifier/DirectedTriangle/Relative.lean) strengthens the argument of
`Inverse.compare_lift` to keep track of the base throughout the comparison
with the chosen lift.

## The two-arrow comparison

[Pairs](../../formalization/SpaceClassifier/DirectedTriangle/Pairs.lean) constructs the strict pullback of
the function object with itself along source and target. An element
records two functions and an equality identifying the shared code.
[Glue](../../formalization/SpaceClassifier/DirectedTriangle/Glue.lean) proves that the analogous pullback
of the arrow object is exactly the spine power, up to an explicit
isomorphism. `Two.action` restricts a triangle to the spine and applies
the one-arrow comparison to its two edges.

- `Two.directed_two` proves that this total map is a levelwise weak
  equivalence. Right properness handles the two base changes of
  `Inverse.directed_univalence`, using the fibrations projecting an
  arrow to its target and a function to its source.
- [Internal](../../formalization/SpaceClassifier/DirectedTriangle/Internal.lean) proves fibrancy of both
  displays over the three codes. `Two.internal` gives a section of the
  split internal equivalence predicate on `Two.action` in this context.
  `Two.witnesses` gives a trivial fibration of witnesses. The proof
  uses `Fibers.equiv_iff` to pass from the total map to the predicate.
- [Prescribed](../../formalization/SpaceClassifier/DirectedTriangle/Prescribed.lean) gives a concrete
  alternative to the weak inverse used to prove the Segal condition.
  `Two.prescribed` fills the two one-step collage arrows for given maps
  f and g of decoded families over Γ. `Two.edges` gives both short faces
  by strict equality. `Two.triangle` compares the three transported
  functions to f, g and g ∘ f by vertical homotopies over their respective
  endpoints. The third edge is supplied by a chosen filler. There is no
  assertion of equality of its raw code with the one-step collage code
  of g ∘ f. `Two.unique_fill` connects any two fillers by a homotopy fixed
  on both short edges. `Two.substitution` proves strict naturality for the
  chosen extension of parameterized composable arrows by precomposition.

## Products and size

[Constant](../../formalization/SpaceClassifier/DirectedTriangle/Constant.lean) treats a fixed Reedy fibrant
diagram K. Given a left fibration over Γ × K, its dependent product
along Γ × K → Γ is a left fibration (`Constant.product_fibration`).
The proof uses a horizontal deformation of each initial-vertex test
times K. It keeps the K coordinate unchanged, so the relative lifting
property for (A.29) applies. K can carry nontrivial higher structure.
With presentations of the projection and codomain displays at levels
v and w, `Constant.classify` names the product in the space classifier
for slots at level max v w.

Dependence of the codomain on both Γ and K is allowed. Varying the
domain covariantly with Γ changes the problem. The existing
[variance counterexample](../../formalization/SpaceClassifier/DirectedUniverse/Variance.lean)
has a domain supported at 1 and the empty codomain. Both are left
fibrations, and the ambient product lacks forward transport. Even the
Segal and directed univalence results above leave that example intact.

## Scope and verification

The Segal theorem controls higher spine fillers through the HCFP Segal
condition. The explicit comparison with functions and their action
here reaches two arrows. [SpaceCompleteness](../SpaceCompleteness/)
establishes Rezk completeness of `Spaces`. Higher simplicial coherence
of the function comparison and identification with an external
∞-category of spaces remain separate questions. The results concern
the split Reedy model. A syntax with directed universe rules, strict
computation laws for its codes and a proof of soundness of such rules
remain to be supplied. No resizing or inaccessible cardinal assumption
is used.

Run the following in this directory with the local dependencies of
`DirectedInverse` available.

```sh
lake build
lake env lean -j3 Checks.lean
```

[Checks.lean](Checks.lean) audits all declarations from the package
against `propext`, `Quot.sound` and `Classical.choice`. It also traverses
the proof bodies of the principal results to check their dependencies.

The canonical Lean sources for DirectedTriangle now live in [formalization/SpaceClassifier](../../formalization/SpaceClassifier). This experiment builds those same modules and retains its own checks.
