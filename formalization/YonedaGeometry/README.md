# The geometry of the Yoneda terms

This package computes the argument to evaluation, the mapping object
and the morphism whose weak equivalence follows from the internal proof.
For a Reedy fibrant X and a Reedy fibration p over X let a be a vertex.

* `Boundary` restricts the read disjunction eliminator to both faces
  and proves that it coincides with the glued pair of endpoints.
* `Arrows` identifies the total context of x and f from a to x with
  lines starting at a, naturally on arbitrary probes. The outer
  projection is evaluation at one. The chosen unit is the constant line.
* `Probe` identifies maps into the double dependent product with
  sections over the product of the probe and the two-variable context.
  `Call` computes application at a specified pair of arguments.
* `Identity` reads the actual identity introduction at a and identifies
  its point in that context with the constant line.
* `Evaluation` reads `Yoneda.evid` by abstracting the evaluation at that
  point. `Lines.evalAt` gives its equation under the probe comparison.
  `Lines.equivalence` uses the local proof of 9.1 and the left fibration
  hypothesis to prove a levelwise weak equivalence of this particular map.

The additional `Dependent` module verifies local validity of RS 9.5.
It discharges contraction and extensionality for the direct proof by the
connection, first for sections on the coslice, then using the internal
currying equivalence. This is an internal equivalence at every legal
environment. The comparison to HCFP in ReedyYoneda concerns 9.1.

Run `lake build` and `lake env lean Checks.lean`.
