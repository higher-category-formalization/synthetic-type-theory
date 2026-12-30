# Testing decorated operators against Higher Algebra

The pilot modules now live in [HAComparison](../../formalization/HAComparison/).
The [downstream examples](Examples.lean) use only `import HAComparison`.
Follow the [package build instructions](../../formalization/HAComparison/README.md#build-and-check)
to isolate the HTT revision used by HA. Run all three checks in that
package, including the last command which reads this directory's example.

## Stage 1. The base and the marking

The original [FinLifts](../FinLifts/) base is the skeleton with an extra
slot at index zero. HA uses an option of lifted indices. The review
checked both inverse equations on pointed functions, preservation of
composition, inertness in both directions and the exact formula for
each coordinate projection. This gives a strict isomorphism of the
base nerves. The total categories stay unchanged.

The crucial test was whether the marking agrees for every edge. The
color inequalities must all be equalities for an edge to be coCartesian.
The proof transports the old unique factorization test through the
bijection of base hom sets. Adding inertness of the pointed map recovers
the precise HA condition. A strict increase from color 0 to 1 over the
identity fails this test.

## Stage 2. Operations and the ∞-operad axioms

The [nerve criterion](https://github.com/higher-category-formalization/higher-algebra/blob/7bbeff83d7f138fe259cc343f6b9094cc249d6db/HigherAlgebra/Operad/NerveCriterion.lean)
requires strongly coCartesian ordinary lifts, reconstruction of operations
and assembly of objects. With nontrivial decorations several operators
can have the same underlying map. The proof uses the original equivalence
of operation sets for every choice of projections, subtracting each
chosen label during reconstruction. This handles empty operation spaces
and empty output lists. The resulting theorem is HA's
`Operad.IsInfinityOperad` for both versions of the example.

For a separate check of the mapping-space comparison, we analyzed the
two implementations of right mapping spaces. In HA's subset over a
fixed arrow, every simplex is determined by any vertex. The vertex
gives an edge and hence an actual decorated arrow. Reading this arrow
commutes with all simplicial operators. HA's chosen postcomposition
triangle shows that projecting adds exactly the label of the chosen
leg. Thus the simplicial isomorphism intertwines the component maps.
The product cone in HA uses these same maps.

## Stage 3. Global lifts, fibers and maps

In both cases the product of coherent transports along the standard
projections is a categorical equivalence for every choice of transports.
The proof uses HA's criterion for Segal objects with inert lifts and
Segal mapping spaces. It needs no assumption of global coCartesian
fibrancy. Transporting the old lift test across the base isomorphism
proves that only the all-maps version is a coCartesian fibration.

The inclusion into the all-maps example preserves and reflects inert
edges. Its image contains all edges over inert base maps, including the
strict vertical increase of stage 1. The binary fold rules out even a
simplicial map over the base in the reverse direction. Changing the
abelian group by any homomorphism preserves composition because the
homomorphism commutes with the sums of labels. The zero homomorphism
therefore removes any obstruction to existence coming from the groups.

[Examples](Examples.lean) uses two input colors, 3 and −1, and the
sum as output. With labels in `ZMod 2`, the space over the fold has
exactly two simplices in every degree for the unrestricted example
and none in the restricted one. The file also applies the fiber theorem
to arbitrary binary projection transports in the restricted example.
