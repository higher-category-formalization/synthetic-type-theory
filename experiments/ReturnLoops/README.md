# Return triangles and propositionality of the category test

The final client in [Examples](Examples.lean) uses the original
`TT.hasLocal`, `Categories.coherent`, and `TT.catTest`. The
proofs are judgments in the modal syntax with the flat parameter
rules.

## Construction

Fix a line A and x : A(0). Let D be the homotopy fiber of evaluation
of sections over x. Let V be the type of dependent triangles with
a specified starting path. For v,w in D let E(v,w) be the homotopy
fiber of boundary restriction from V over the corresponding marked
boundary. A local choice v makes E(v,w) contractible for every w.

1. [TraceTransport](../TraceTransport/) supplies composition of
   representatives in V, with comparisons on all three sides in D.
   For p : E(v,w) and q : E(w,v) the endpoint paths give the match
   needed for composition.
2. At zero compare the diagonal with 01. At one compare it with 12.
   These comparisons involve the order witnesses in the simplex.
   [LoopAtEnds](../../formalization/FlatParameters/FlatParameters/LoopAtEnds.lean)
   uses the triangle coordinate lemma. The diagonal representative
   starts and ends at v.
3. The reconstruction of the marked boundary from its two
   coordinates lifts this representative to E(v,v). Reverse the order
   of composition for E(w,w). Both triangles now contain the same
   realized p, once on 01 and once on 12. The return data include
   constant representatives.
4. When v and w are both local choices, contractibility in the two
   endomorphism types moves the diagonals onto constant representatives.
   The Rezk test on D now compares v and w. The two starting paths
   participate in this equality.
5. Apply the argument to every line, obtaining the required Segal
   tests from innerness on constant triangles. Function extensionality
   gives `Realization.lemma31` and `lemma31Large`.
6. The projection from pairs of labels has pointwise Rezk fibers
   and is inner by the first label and the four-condition comparison.
   The large instance of the argument gives uniqueness there, and
   [SubtypeTest](../SubtypeTest/) gives `Realization.lemma32`.
   Its result is Π A : U₀, isProp(catTest A).

## Evaluation and review

The proof of 31 needs no simpliciality assumption on the base and
uses small fibers over a base in U₀ or U₁. It proves uniqueness of
coherent choices without converting a vertexwise choice to a coherent
one. It does not imply the existence or the global outer horn property
of Theorem 26. Compare the [diamond](../TinyInterval/DiamondPilot.lean).
The [projection application](../../formalization/FlatParameters/FlatParameters/SliceByLines.lean)
still takes the interval estimate and coherent line lifts.

The [kernel audit](Dependencies.lean) traverses the types, bodies
including opaque proofs, and inductive constructor lists for each
entry. It rejects dependencies on the external classifier and
straightening packages, the cubical model and the gluing argument.
It also checks that only 32 reaches the raw test and none of these
proofs uses the completed Σ expression `TT.cat`. The audit concerns
Lean declarations. The primitive rules of `Judges` and the remaining
problem of interpreting all of them are separate.

From `formalization/FlatParameters` run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/ReturnLoops/Examples.lean
lake env lean -j1 ../../experiments/ReturnLoops/Dependencies.lean
```
