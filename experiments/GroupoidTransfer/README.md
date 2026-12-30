# Local transfer of RS 10.10

Import `GroupoidTransfer`. The public statements are in
`RSTT.Simplicial.Split.External.Real`. Run `lake build` and
`lake env lean Checks.lean` here for the declaration and dependency checks.

For a well-formed type A in any legal context of an open Reedy model M,
`theorem1010` equates local validity of `isDiscrete A` and
`Internal.groupoidal A`. Validity means that for every legal environment
over every parameter there exists a section of the family read there.
The groupoidal predicate packages a single Segal witness, completeness
for that witness and inverse data for every arrow using that same witness.

* `forward` follows the steps of `Internal.forward`. These are interpreted
  in pieces so that each use of extensionality is discharged where it
  occurs. `discharge` fills one more hypothesis at a time, including when
  the conclusion itself uses additional semantic hypotheses.
* In RS 7.3 the outer extension in the square argument needs an instance
  of relative function extensionality. `relative46` reads its actual
  family and boundary and uses `Open.Relative.section46`. The resulting
  contraction passes to the triangle by the retraction of 3.6. The proof
  abstracts over the generic horn and applies `Segal.fromGeneric`.
* At the generic arrow, `Internal.generic` extends the identity data by
  contractibility of the space of outgoing arrows. For 10.2,
  `inverseContr` extracts the common inverse as in 10.1. Each of
  precomposition and postcomposition has two pointwise cancellation laws.
  `Assumptions.extensionality` supplies function paths from these laws using
  the local ordinary weak function extensionality instance.
  `Real.equivalence` discharges both function paths by interpreting the
  synthetic inverse criterion. The fibers over the identities contract.
  Their product contracts, and `Triples.contract` then contracts the
  isomorphisms based at a source.
* `backward` uses the original `Internal.backward` derivation with a
  groupoidality hypothesis supplied by the model. It uses no
  extensionality assumptions.
* `group_iff` separates the Rezk predicate and a family of independent
  inverse triangles over every arrow. RS 5.12 supplies the conversion,
  with the generic arrow kept as a parameter.

The transferred implications introduce no additional primitive rule and
do not require a syntactic scheme providing arbitrary extensionality
witnesses. An identification of the interpreted predicates with
external conditions on a bisimplicial set requires geometric comparison
theorems in addition to these implications. [RezkGeometry](../../formalization/RezkGeometry/)
now supplies those comparisons and transfers both implications.

The canonical Lean sources for GroupoidTransfer now live in [formalization/RezkGeometry](../../formalization/RezkGeometry). This experiment builds those same modules and retains its own checks.
