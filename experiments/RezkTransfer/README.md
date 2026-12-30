# Changing the presentation of inverse data

Run `lake build` and `lake env lean Checks.lean`. The modules use only
the internal part of RezkComparison. The declarations live under
`RSTT.RezkComparison.Fillers`.

For a chosen Segal structure, RS 5.12 sends a path from a selected
composite to a specified long edge to a triangle with that boundary.
The two ordinary beta rules for precomposition and postcomposition
are needed to apply this result to the actual fibers in §10.
`compareBi` keeps the two candidate inverses independent.

`Retract` packages the section, retraction and homotopy as terms over
extended contexts. The substitution in the homotopy retains the prefix.
`R.sigma` lifts a fiberwise retraction through a dependent sum using the
round trip between a context of fields and one of pairs. `Product`
does the corresponding construction on independent pairs. Neither
step uses function extensionality. We need homotopy retracts both ways
to transfer contractibility. We make no assertion that the two chosen
retractions are judgmentally inverse.

`toCriterion` and `ofCriterion` exchange completeness and contractibility
of the inverse diagram at each source. `forgetRezk` and `makeRezk`
package this for the Rezk predicate. `allData` instead asks for inverse
triangles over every arrow. `makeGroup`, `forgetEvery` and `forgetAll`
give the corresponding comparison for 10.10. `sendsRefl` identifies the
underlying arrow of the image of reflexivity under idtoiso.
The [geometric comparison](../RezkGeometry/) identifies the interpreted
boundary data and both projections with the geometric restriction maps.

The canonical Lean sources for RezkTransfer now live in [formalization/RezkGeometry](../../formalization/RezkGeometry). This experiment builds those same modules and retains its own checks.
