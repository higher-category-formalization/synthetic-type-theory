# Return triangles and the remaining input to Lemma 31

Use the marked triangle spaces E(v,w) in [VerticalEdges](../VerticalEdges/)
and the pointed section type D in [PointedRezk](../PointedRezk/).
Here is the exact open input `Realization.needed`. Its context consists of
a line A of small types, pointwise Rezk and Segal witnesses, and a
specified x : A(0). No lift or locality witness is in the context.

* Give r taking each p : E(v,w) to an interval in D with r(p)(1) = w.
* For each v give a loop in E(v,v) whose image is pointwise equal to v.
* For p : E(v,w), q : E(w,v), give two triangles U,V in D. Compare
  U₀₁ and V₁₂ pointwise to r(p). Compare the two diagonals pointwise to
  the images under r of loops in E(v,v) and E(w,w), respectively.

The second arrow q is available for constructing the two triangles.
There is no prescribed value on the unused short edges. This weakens
the geometric obligation while retaining enough data to use every
attachment in the walking isomorphism. The tests require points of
dependent sums, including their comparison paths.

## Review of the derivations

1. `Inverses.closeTyped` uses contractibility of each loop space to
   compare its diagonal to the specified constant. `compareTyped`
   identifies the common edge by concatenating paths and applies
   nullity to the first triangle. Its values on the diagonal and the
   common edge at one give v and w. This proves uniqueness of initial
   objects under exactly the indicated tests.
2. `Realization.resultTyped` specializes the internal argument to the
   actual marked triangles. It applies the three pushouts and Rezk
   closure of the fiber of evaluation, including the marking at zero.
   `Realization.obligation` and `unique` allow the construction to
   use the pointwise Segal witness.
3. `Triangle.fiberSegal` restricts the displayed inner condition to a
   constant triangle and computes the actual Segal restriction. In
   particular `universalSegal` applies to the decoder of the code.
   `Realization.coherent` reindexes both pointwise hypotheses along
   arbitrary input lines. It uses the closed rule under binders,
   preserving dependence on the line.
4. `Realization.subtype` applies that result to the family over pairs
   of labels. `Directed.readsDiagrams` propagates the same input to the
   slice computation, still requiring the flat tests for gluing.

The open derivation of the realization data is a remaining proof
obligation. None of the last three implications supplies that
derivation. The branch also does not give the global outer horn
condition of Theorem 26.

After building `formalization/FlatParameters`, run
`lake env lean ../../experiments/InverseDiagrams/Examples.lean` there.
