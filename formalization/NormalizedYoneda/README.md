# Normalized two-variable Yoneda

Import `NormalizedYoneda` and use `RSTT.NormalizedYoneda.yoneda A` for
a quasicategory `A : SSet.{u}`. The hypotheses are on A alone. This
package uses the same HCFP and Mathlib revisions as
[NaturalYoneda](../NaturalYoneda/README.md).

## What is natural

Let K be the universe lift of A, let P be HCFP's presheaf category
`Kᵒᵖ → spaces`, and let J be `printedYonedaEmbedding A`.
Work in the right fibration convention over `W A = K × Pᵒᵖ`.

* `T A` pulls the twisted arrow projection of P back along `J × id`.
* `D A` pulls the opposite of the pointed spaces projection back along
  evaluation in the same orientation.
* `Comparison A` consists of one map over W and a normalization at
  each identity. Its opposite is over `Wᵒᵖ`, with the coordinates of
  `Kᵒᵖ × P` recovered by `split A`.

The existence proof corrects a comparison on the whole of `Tw(K)`.
This handles both variables before choosing a representable or a
presheaf. `Comparison.equivalence` gives an inverse up to homotopy
over W. `Comparison.universal` gives a geometric weak equivalence
after every base change in the left fibration convention.

## What is computed

Given x, a row test `B : Row x` lifts the tautological cylinder of
fixed-source arrows at the identity. Such a lift always exists.
For every G and every such B, `result M x G B` restricts the
comparison M to the right mapping space from Jx to G, via B.
The target is the strict fiber of pointed spaces over G(x).

* `atIdentity` gives a simplicial homotopy to `GrothPoint.yoneda x G`,
  which evaluates the actual transformation at the literal identity.
* `atIdentity_weak` uses `BiEvaluation.point_weak`, hence the interpreted
  §8 action and transferred §9 evaluation of the earlier library.
* `row_weak` uses the transferred weak equivalence twice, together
  with two-out-of-six. It detects invertibility of M itself.

The theorem specifies a natural equivalence of families and computes
its action up to homotopy for every test. It does not choose
higher coherence data relating the homotopies for different tests.
The embedding in the statement is the printed embedding. Transport
of this normalization along arbitrary equivalences to other
presentations is a separate question.

## Proof and audit

[Experiment review](../../experiments/NormalizedYoneda/README.md)
describes the three stages. The proof of `Cone.universalCone` uses
the implementation of the HCFP classifier through `import all`.
The rest of the library only uses its public statement.
A change of HCFP revision should recheck this computation in particular.

Run `lake build` and `lake env lean Checks.lean` in this directory.
The audit checks the axioms of every declaration and follows proof
dependencies. It tests separately that the identity computation needs
neither the original equivalence nor the transferred weak equivalence,
and that the combined theorem uses both.

Run `lake env lean -j1 ../../experiments/NormalizedYoneda/Examples.lean`
for a [client](../../experiments/NormalizedYoneda/Examples.lean) that
uses one comparison under all base changes and evaluates families of
transformations at the identity.
