# The flat point criterion for maps of families

[The client](Examples.lean) extracts LICS Lemma 34 from the two
four-condition records and preservation. It traverses the types and
bodies of the proof dependencies. The graph must reach both directions,
the line comparison and product closure, and avoid the existing
classifier, external categories and straightening.

For a base X in U₀ or U₁, families A and B with small fibers and a
map f over X, the two judgments express the following conditions.

* The actual total map (x,a) ↦ (x,f(x,a)) is an equivalence.
* For each flat x, the ordinary map f(x) is an equivalence.

[The result](../../formalization/FlatParameters/FlatParameters/FiberDetection.lean)
is an iff on inhabitation in each context. It uses the A5 and A6 rules
as explicit parameters. X, A, B and f must typecheck under the flat
lock. The preservation and structure witnesses and the proof at flat
points are ordinary. The printed statement marks X, A and B explicitly.
Our application of A6 to the total map needs the annotation on f as
well. The proof for an arbitrary ordinary f is not asserted here.

## Experiment and review

1. Restrict the inner test on squares to constant squares and to those
   constant in the second variable. This supplies Segal and lower horn
   tests on each line. Together with fiber Rezk, the coherent selection
   and preservation, this is exactly the input to the line comparison.
   No assumption on X or pointwise simpliciality is used in the proof.
2. For x varying along a line, form the family of sections, over Xᴵ.
   A line in Xᴵ is a square of X. Apply the product lemmas to its
   columns. The resulting section family again has all the line tests
   and the induced transformation preserves the marked edges.
   Factoring a section into a marked edge and a final fiber arrow
   transports equivalence at flat points to equivalence over every flat
   line. No case split at a variable interval point occurs.
3. Iterate in the dimension, keeping the family and its transformation
   variable. [PowerSplit](../PowerSplit/) moves each higher test through
   the splitting of total sections. [TotalContraction](../TotalContraction/)
   starts the induction. [PowerTransfer](../PowerTransfer/) applies A5
   and A6 only at the end. The converse uses path induction in the total
   fiber and requires no geometric axiom.
4. Checking the entire dependent tuple by normalization exhausted the
   pilot's memory allowance. Separating the one-family rule and the
   constructor of the paired test made it possible to verify both
   universe levels with kernel proofs. The formal modules keep these
   two steps separate.

From `formalization/FlatParameters`, run `lake build` and
`lake env lean ../../experiments/LineInduction/Examples.lean`.
