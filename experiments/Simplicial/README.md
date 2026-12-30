# From interval coordinates to simplicial restriction

[Research goals](../../research-goals.md) · [Graph interpretation](../Semantics/graph.md)

This Lean 4.36 experiment compares the map of diagram objects associated
with the inclusion in [RS 5.5](https://arxiv.org/pdf/1705.07442v5#page=24)
to the bisimplicial exponential in [RS (A.22)](https://arxiv.org/pdf/1705.07442v5#page=75).
It also computes the inverse on the vertically discrete nerve of an
ordinary category. The comparison uses a simplicial interpretation of
Foundation's **point and tope layers**. A relative soundness theorem
interpreting ordinary derivations in a Reedy model remains open.

Import `Simplicial` and open `RSTT.Simplicial.Transfer`. The package has
one local dependency, Foundation. Its definitions of ordinals and
presheaves keep the tests independent of a Mathlib revision.

## All degrees simultaneously

The Foundation model [chain n](../../formalization/Foundation/Foundation/RSTT/Models/Chain.lean)
uses Fin (n+2) as its interval. Read a value q as the monotone function
from [n] to [1] which is 1 on the last q entries. Then zero and the
largest value represent the two constant maps. [Ordinal](../../formalization/Diagrams/Simplicial/Ordinal.lean)
proves the two inverse equations, the order comparison, and the action
of **every** monotone map by precomposition.

[Shapes](../../formalization/Diagrams/Simplicial/Shapes.lean) acts on atomic coordinates of the
Foundation value trees. Evaluation commutes with this action. A true
tope stays true under pullback. The converse would be false since
precomposition can identify two functions. This suffices for an
arbitrary Foundation shape to define a simplicial subset of its cube
and each derived inclusion to define a natural map.

For a monotone a from [n] to [d], form the augmented sequence
w = (0, t_d, …, t₁, 1) of lengths. Its jth entry is the number of
indices i with a(i) + j > d. This gives a table of final segments.
[Table](../../formalization/Diagrams/Simplicial/Table.lean) recovers a by reading the table in
the other direction. [Simplex](../../formalization/Diagrams/Simplicial/Simplex.lean) connects it
to the actual nested tuples, including dimensions 0 and 1. In
particular `Simplex.iso d` is a natural isomorphism in every dimension.
The reverse direction uses the semantic soundness of
`simplexAdjacent` to recover the inequalities for a free semantic tuple.

The face indexed by j says that the two entries straddling the
threshold for j are equal. Equivalently a omits j. Thus unions of
Foundation faces identify the boundary and every horn with their
usual simplicial subsets. [Boundary](../../formalization/Diagrams/Simplicial/Boundary.lean) checks
the abbreviated formulas of §5 as well. The map in `hornSquare` uses
`horn₂₁InSimplex`, exactly the proof of inclusion used in
[Segal.stages](../../formalization/Foundation/Foundation/RSTT/Simplicial/Segal/Characterization.lean).

The [middle point](../../formalization/Diagrams/Simplicial/Examples.lean) of the three-element chain
on the diagonal corresponds to the long edge 0 → 2 at degree 1. The
identity simplex of degree 2 is missing from the horn as well.
Considering the sets at each degree in isolation would permit
arbitrary unrelated values at these points. The example below uses
compatibility of the diagram across all degrees.

## Restriction between internal powers

[Double](../../formalization/Diagrams/Simplicial/Double.lean) uses presheaves on a pair of simplex
categories. For a bisimplicial set X and K the definition of
[power](../../formalization/Diagrams/Simplicial/Power.lean) is

```text
(X^K)(m,n) = Hom((Δ[m] ⊠ Δ[n]) × K, X).
```

The library proves both equations for the cartesian closed adjunction.
`Double.compare55 X` gives a square with invertible sides between the
following maps for **any** X, in any Lean universe.

- `Double.rs55 X` uses the horizontal images of
  `shape (simplex 2)` and `shape horn₂₁`.
- `Double.a22 X` uses the external products of the standard simplex and
  the standard horn with Δ[0].

The square includes the action of the actual restriction maps.
`Comparison.transfer` transports a two-sided inverse and its equations.
[Lifts](../../formalization/Diagrams/Simplicial/Lifts.lean) proves that the existence of diagonal
fillers against any fixed map is invariant under this comparison.
`RectangleTest` uses all rectangle boundaries, with a pair of ordinal
maps on the boundary when at least one omits a vertex.
`a22_test` transposes these lifting problems to extension problems for
pairs of maps agreeing on their intersection. This expresses the first
adjunction calculation in the proof of [A.21](https://arxiv.org/pdf/1705.07442v5#page=75).

The internal power here keeps both simplicial indices. A weighted limit
{K,X} is instead a simplicial set with n-simplices given by maps
K ⊠ Δ[n] → X. The [weighted experiment](../Weighted/README.md)
proves the second transposition and the comparison of the two families
of tests of Lemma A.23. The [typed diagram experiment](../SimplicialModels/README.md)
identifies the restriction term's denotation with the map tested here. A
comparison with a model structure must also justify the characterization
of Reedy trivial fibrations by the stated lifting tests.

## A test on nerves

[Cat](../../formalization/Diagrams/Simplicial/Nerve.lean) records an ordinary category with object
and arrow types at independent levels. The values of composition on
noncomposable pairs are unused. A simplex of the nerve N(C) records
the objects, all arrows, identities and composites of a functor [n] → C.
The vertical direction is discrete. This supplies a test with general
noninvertible and parallel arrows.

1. [Sample](../../formalization/Diagrams/Simplicial/Sample.lean) probes a map W × Λ²₁ → N(C) by
   vertices, edges and triangles for an arbitrary bisimplicial parameter
   W. For a generalized element of W in degree (m,n) this gives two
   adjacent strips over [m].
2. [Extension](../../formalization/Diagrams/Simplicial/Extension.lean) completes the strips. An arrow
   from (i,0) to (j,2) factors via (j,1). Composition on the two strips
   and associativity show that passing through any intermediate index
   gives the same answer. The completed diagrams are natural in both
   simplicial directions. Restriction and completion are inverse.
3. [Comparison](../../formalization/Diagrams/Simplicial/Comparison.lean) applies this construction to
   the universal horn and curries the result. This gives actual inverses
   `Cat.a22Inverse` and `Cat.rs55Inverse` for the two maps of powers.
   Their existence implies the rectangle tests.
4. [Composition](../../formalization/Diagrams/Simplicial/Composition.lean) compares the Foundation
   point expressions for the bottom edge, right edge and diagonal with
   ordinal cofaces. `Cat.inverse_diagonal` proves that reading the
   diagonal of the reconstructed triangle at a parameter vertex computes
   the composite in C. [Examples](../../formalization/Diagrams/Simplicial/Examples.lean) checks the
   one-object category of endomorphisms of Bool. Following constant true
   by negation gives constant false. In the opposite order the answer
   would be constant true.

This last test concerns the inverse to a map of powers. The internal
Segal proof in Foundation still needs an interpretation in simplicial
spaces, with its identity types, extension types, substitution and
equality judgments. The ordinary nerve example assumes no such
interpretation. In particular it does not promote the pointwise graph
model to a model of higher identity types.

## Library comparisons still to make

The next step for a package with a Mathlib dependency is to implement
adapters at a compatible revision. Relevant declarations in the published
documentation include the following.

- [SSet](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Basic.html)
  and [SSet.stdSimplex.objEquiv](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.html)
  for the ordinal-map coordinates, including universe lifts.
- [SSet.boundary](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.html)
  and [SSet.horn](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Horn.html)
  for identifying the subobjects and their inclusions.
- [CategoryTheory.nerve](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.html)
  for the comparison between explicit strings and categorical functors.
  This comparison must take the two cofaces and the diagonal to their
  intended maps.

A later Reedy package would need the bisimplicial model structure,
fibrancy of the target, exponentials and weighted limits, and the
comparison with the semantic interpretation.

## Reproduction

Run the following in `experiments/Simplicial`.

```sh
lake build
lake env lean Checks.lean
```

The [audit](Checks.lean) checks public examples, prints the axioms of
selected comparisons and traverses the entire imported
`RSTT.Simplicial.Transfer` namespace. All 760 declarations passed with
only `propext` and `Quot.sound` permitted.
