# From the square to the two-simplex

The Axiom 2 declarations were first tested in an isolated copy of
TriangulatedSyntax. Run `lake env lean ../../experiments/IntervalAxioms/Axioms.lean`
in [TriangulatedSyntax](../../formalization/TriangulatedSyntax/).
Run `lake env lean ../../experiments/IntervalAxioms/Examples.lean`
in [FlatParameters](../../formalization/FlatParameters/) after building.

1. `TrianglePath` gives a path in the nested sum from paths on the
   coordinates. Two uses of J reduce the comparison of proof fields
   to uniqueness of proofs of the order. `SortedTriangle` uses meet
   and join to construct (max, min) and the path back on comparable
   pairs. It needs neither linearity nor decidability of the order.
   The specific instance uses `TT.simplex 0`.
2. `TriangleTest` transfers a test along the retraction. Function
   extensionality at the small type of triangle endomorphisms
   suffices. `InnerTriangle` compares this operation with the
   double power map of the given family. The restriction map on a
   triangle goes to dependent sections over the actual `TT.horn`.
3. For the reverse direction, restrict a square. The two composites
   are identities by propositionality of the horn test and mixed
   function extensionality. The first two large combined checks were
   stopped for memory usage. Separating `BiImplication` and the
   propositionality of sections made the Lean kernel checks tractable.
4. `InnerComparison` checks substitution of the comparison term.
   `InnerFamily` applies the resulting equivalence under the other
   three fields. `AllTriangles` sums over families, then abstracts the
   flat base. The nine examples expose the comparison before and after
   summing and explicitly test the decoder.

This replaces the square test in the [earlier calculation](../CatCodes/).
It leaves the full local lift structure intact. The step to cocartesian
lifts for simplicial bases and the proposition proofs of LICS 31–32
remain independent obligations.
