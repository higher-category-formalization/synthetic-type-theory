# Internal Yoneda and composition of coefficients

[InternalCoefficient.lean](NaturalYoneda/InternalCoefficient.lean) works in the open
syntax of [Foundation](../../formalization/Foundation/). Its namespace is
`RSTT.Simplicial.Segal.Yoneda.Coefficient`. The only import is
`Foundation.RSTT.Yoneda`. The experiment uses no external HCFP theorem.

Fix a term a of A and families P, Q, R over A. Write M(P) for maps
from the outgoing family of a to P. The coefficient maps h from P to Q
and k from Q to R are ordinary dependent functions. They can depend
on the entire ambient telescope. We use the following Foundation terms.

* `Target.pasted k h` is the pointwise composite. The proof `compose`
  types it with arbitrary source P. The specialization P = Hom(a, –)
  is the existing `Target.pastedTyped`.
* `Target.post h` acts from M(P) to M(Q). The proofs `postIdent`
  and `postCompose` compare actual functions by judgmental equality.
  Their proofs use ordinary β and η, with `assoc` underneath the
  binder of `post`. The equations for ordinary substitution are already
  [pasted_sub and post_sub](../../formalization/Foundation/Foundation/RSTT/Simplicial/Yoneda/TargetEvaluation.lean).
* `evaluationComposite` applies `Target.evaluationSquare` to the
  composite, then replaces both actions using `component` and
  `postCompose`. In mathematical notation it derives the judgment
  `(k(a) ∘ h(a)) ∘ ev_P ≡ ev_R ∘ (post k ∘ post h)`.
  This requires neither covariance nor a Segal base.
* `yonedaComposite` applies [Target.yonedaSquare](../../formalization/Foundation/Foundation/RSTT/Simplicial/Yoneda/TargetYoneda.lean)
  and changes its endpoints by the same judgmental equalities. The
  resulting internal path joins `(post k ∘ post h) ∘ yon_P` and
  `yon_R ∘ (k(a) ∘ h(a))`. Only P and R require covariance.
  Weak ordinary function extensionality is an explicit argument.

If Q is also covariant, there is another candidate path obtained by
pasting the two separate squares. Comparing those two proofs requires
a higher path. This experiment does not provide that comparison.
The parameter a remains open. Substitution in it does not by itself
establish naturality along an arrow between two choices of a.
The geometric transfer
also needs comparisons with the external operation on sections.

## Checking

This standalone file can use the existing Foundation build. Run the
following commands from the repository root.

```sh
cd formalization/Foundation
lake build Foundation.RSTT.Yoneda
lake env lean ../../experiments/NaturalYoneda/NaturalYoneda/InternalCoefficient.lean
```

The [package checks](Checks.lean) also audit these declarations.
