# Evaluation at zero and preserving transformations

For a small line of types A let L(A) = Σ f : Π i, A i, localEdge A f.
[StartLine](../../formalization/FlatParameters/FlatParameters/StartLine.lean)
shows that evaluation at zero L(A) → A(0) is invertible if the
values are Segal and Rezk and there is a term of hasLocal A. A
section is given by the chosen lift. The initial equality of the
chosen lift gives one inverse law. For the other law use uniqueness
of the entire triple including the path at the initial value. In
the pilot, transporting along the Σ reconstruction from
`LocalFamilies.repChecked` made the computation of this law
substantially smaller than applying a nested eliminator.

[StartResult](../../formalization/FlatParameters/FlatParameters/StartResult.lean)
gives the following application. Suppose A and B have these
properties, α : Π i, A i → B i, and h sends a witness of locality
for f to a witness for i ↦ α i (f i). The actual action on
marked sections is

    (f,d) ↦ (λ i. α i (f i), h f d).

If α(0) is invertible then so is this action. [StartSquare](../../formalization/FlatParameters/FlatParameters/StartSquare.lean)
proves that the two evaluations agree by conversion. Use this
square to compose on one side and cancel on the other. The
result is in the ordinary fragment, so the map h is a dependent
operation. The theorem concerns L(A). The rest of the argument of
LICS Lemma 34 still has to compare arbitrary arrows, including
their vertical factors, and use the appropriate flat tests.

After building FlatParameters, run
`lake env lean -j1 ../../experiments/TransportStart/Examples.lean`
from formalization/FlatParameters. The pilot check of the action
visited 5,784 declarations including the proofs of pointed
uniqueness and cancellation, with no dependency on the universe
codes, external classification or straightening.
