# External covariance in the split Reedy model

This package uses the two declarations `A type` and `x : A ⊢ P(x) type`.
Give them a Reedy fibrant bisimplicial set X and a Reedy fibration p over X.
No internal universe, completeness assumption or definability of p is required.

* `Inputs` assigns the second symbol the display p named at the generic first
  argument. `familyName` computes every occurrence at a read argument.
* `Covariance` reads the actual RS §8 formula. The start pair retains both the
  whole line and the point over its source. The family of extensions over
  that pair uses its second projection as the boundary. Forgetting the
  syntax tags gives `Parameter.Covariance.predicate` by reduction.
* `Context` compares that reading to the chosen classifier of the open model.
  `Input.left` is the equivalence of existence of sections with HCFP's
  left fibration condition. `stageTest` records the corresponding product
  test at every probe, including the empty one.
* `Assume` and `Context` supply a section as a variable. `useAt` interprets
  any derivation there. Pulling back the same witness is strictly stable.
  Independently chosen witnesses agree by a path.
* `Transport` reads an edge and its chosen lift in any legal environment.
  The endpoint at one is the reading of the synthetic action. Both endpoints
  reindex along arbitrary maps. Use `FreeSegal.Transport.along_pull` and
  `close_pull` to reindex the lifted family and its transpose.
* `Weak` realizes a single ordinary weak function extensionality instance
  from stability of trivial fibrations under dependent products. This is
  separate from RS 4.6. A section of this instance does not give a raw
  syntax operation returning a proof at every family.

## Stage review

The geometric A.29 test suffices once the entire type, including its
boundary, has been identified. For Yoneda, keep contexts open and supply
each required hypothesis by a section. This lets the transfer use the
actual component proofs without a global syntactic axiom of extensionality.

Run `lake build` and `lake env lean Checks.lean` here.
