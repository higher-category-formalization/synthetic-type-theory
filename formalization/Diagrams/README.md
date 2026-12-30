# Diagrams and split displays

These modules have no external mathematical dependencies beyond
[Foundation](../Foundation). They were promoted from the simplicial,
weighted and split-display experiments. Their Lean declaration names
and the imports `Simplicial` and `Weighted` are unchanged.

- `Simplicial` interprets the shapes and constructs powers in bisimplicial sets.
- `Weighted` compares weighted matching maps with rectangle lifting.
- `Diagrams.Extension` represents a dependent extension by a split display.
- `Diagrams.Start` identifies the split initial-face display with (A.29) using the horizontal interval in `Diagrams.Interval`.

Run `lake build` and `lake env lean Checks.lean` here. The original [simplicial](../../experiments/Simplicial)
and [weighted](../../experiments/Weighted) packages now run their regression
checks against this library. The [split family tests](../../experiments/SimplicialModels)
use the two compatibility imports for Display and Extension. The
[Reedy](../Reedy) package compares these constructions with Mathlib and HCFP.

## Local universes

`Diagrams.Split` uses a predicate on displays. Its CwF, dependent
products, sums and named extension types work without external packages.
`Induction` parameterizes a motive together with its base term.
`Twice` gives the curried eliminator of Foundation and its substitution
and computation equations. `Cones` identifies the internal contraction
predicate with a center and a family of paths. `Universal` and `Stable`
implement the arrow of 4.6 given a solution at universal parameters.

The model-dependent proofs supplying these inputs are in
[ReedyModel](../ReedyModel/README.md). The
[stage reviews](../../experiments/Split/README.md) describe the choice of
coordinates and which equations use equality of maps.

## Cube, tope and ordinary contexts

Import `Diagrams.Geometry` separately for integration with the classifying
syntax. It includes shape exchange through a dependent telescope,
Figure 3 gluing, descent to stronger faces and interpretation of
the two arrows of 5.5 under explicit classifier hypotheses.
Run `lake env lean GeometryChecks.lean` for this import. Its audit
permits classical choice. The original `Checks.lean` runs on
`Diagrams` with the original choice-free bound.
