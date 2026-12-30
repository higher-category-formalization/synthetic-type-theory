# Comparing triangles relative to the inner horn

These pilots were checked before promotion to
[FlatParameters](../../formalization/FlatParameters/FlatParameters/).
From that package run
`lake env lean -j1 -DElab.async=false ../../experiments/RelativeHorn/Examples.lean`.
The [examples](Examples.lean) spell out the general statements.

For F,G from the simplex to a small Segal type, prescribe paths α, β
between their values on edges 01 and 12. The two presentations of the
corner use distinct proofs of 0 ≤ 1. Let q be the identification of
these proofs by order uniqueness. The input square is

    α(1) · ap(G(1,0,–),q) = ap(F(1,0,–),q) · β(0).

[RelativeComparison](../../formalization/FlatParameters/FlatParameters/RelativeComparison.lean)
constructs a pointwise path between F and G on the entire simplex.
Two computation paths recover α and β at every parameter.

First extend values into any family D on the simplex, assuming a path
over q in D. Extend the prescribed values to sections over each order
fiber by normalizing the contraction at its center. The given path
over q makes the two sections equal at the corner. The rule for a
truncated disjunction gives a section at each horn coordinate.
[RelativeSplit](../../formalization/FlatParameters/FlatParameters/RelativeSplit.lean)
uses the two dependent pair eliminators with their motives. The
certificate for the second field of a pair derives its target sort
by substitution, retaining the typing of a split in the first field.
[RelativePatch](../../formalization/FlatParameters/FlatParameters/RelativePatch.lean)
then gives a section on the actual horn with the prescribed computations.
Path induction specializes the input square to the required path over q.

For the extension to the simplex use
[RelativeRestriction](../../formalization/FlatParameters/FlatParameters/RelativeRestriction.lean).
This theorem applies to any small map j at which the target is local.
Path induction along the restriction equivalence follows from contraction
of a fiber. The happly equivalence gives the computation on the given
boundary homotopy. These results establish existence with both boundary
laws. Contractibility of coherent fillers remains open.

## Lattice specializations

Fix i in the interval. A tail condition on f is a family of paths
f(j∨i)=f(1). At 1 the supplied family can contain a loop. The
[endpoint adjustment](../../formalization/FlatParameters/FlatParameters/RelativeAdjust.lean)
allows a family of paths to a constant to be changed to any specified
value at the corner. Use this to supply the comparison square. The
general comparison theorem above keeps the original boundary values
when its square is already given.

1. Given the tail condition on the lower edge of H, compare the
   two triangles H(s∨i,t) and H(1,t). The lower comparison has a
   constant target. The upper one uses 1∨i=1 and order uniqueness.
   At j∨i=j this gives H(j,j)=H(1,j), in particular at i.
2. Given the tail condition on f, compare f(t∨(s∧i)) and f(s∧i).
   On the lower edge use 0∨(s∧i)=s∧i. The right edge has constant
   target f(1∧i) and the tail condition supplies the paths to it.
   Evaluating at (j,j) and using absorption gives f(j)=f(j∧i).
3. With both short-edge tail conditions, apply step 1 at j∨i and
   at 1. Together with the right-edge condition these paths give
   H(j∨i,j∨i)=H(1,1). Apply step 2 to the diagonal of H.
4. The [final package](../../formalization/FlatParameters/FlatParameters/RelativePackage.lean)
   applies this to the coherent Segal filler. Its edge equations
   transfer the two tail conditions from the input arrows. Its whole
   witness, including the original corner equation, is retained as
   the first projection.

The [examples](Examples.lean) check all four steps with the interval,
meet, join, triangle, edges, diagonal and Segal expressions of
TriangulatedSyntax. The endpoint adjustment in the auxiliary comparison
does not identify an arbitrary supplied loop with a constant path.
