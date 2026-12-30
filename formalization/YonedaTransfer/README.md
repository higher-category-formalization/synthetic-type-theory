# External Yoneda in the split model

This package transfers the evaluation of RS 9.1 and its transport inverse.
The starting data for `Input.transfer` are an external Reedy left fibration
over a Reedy fibrant base and a generalized object x of the base. It
returns the actual reading of the type of maps, readings of both terms
and levelwise weak equivalences of the two total objects. The target of
evaluation is the pullback of the given display at x.

## How the proofs enter the model

* `Local` expresses validity at every legal environment. Its two-hypothesis
  rule supplies sections to a derivation with two extra variables.
* `Ext` isolates the one weak instance used by `Functions.ext`, for the
  family of based path spaces. The generic pointwise proof is abstracted
  at a context extension. Both the weak instance and this abstraction
  are supplied to the local proof. No uniform syntactic operation for
  choosing extensionality terms is assumed.
* `Inverse` uses the actual `Ordinary.Inverse.equiv` derivation with the
  two function paths in context.
* `Yoneda` uses `componentPath` given a Segal witness, or
  `Direct.component` otherwise. Both use `compute` and the same terms.
  `Proof.both` proves local validity of both internal equivalence types.
  The application to an external family uses the direct proof.
* `Natural` transfers both squares of 9.2 for any read fiberwise map.
  The evaluation square is a common reading. The inverse square is
  inhabited in the identity type, using `Target.onEdge` and local Π
  extensionality three times.
* `Meaning.names` reads the entire isEquiv formula including the generic
  fiber. `Meaning.criterion` compares sections to levelwise weak
  equivalences by `Fibers.equiv_iff`. `Application` specializes the
  comparison to both maps over arbitrary probes.

## Stage review

The direct proof removes the Segal premise at this step. Completeness
still matters when comparing fixed-source lines to the join construction.
The two paths compare the specified terms. No strict inverse or coherent
choice of independent witnesses is claimed. The geometric interface for
the next stage must identify the space of dependent functions with a
vertical mapping space and take the identity argument to the constant
arrow. The comparison does not require an internal universe.

Run `lake build` and `lake env lean Checks.lean`.
