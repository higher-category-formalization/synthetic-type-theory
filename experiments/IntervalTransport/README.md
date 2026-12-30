# Transport along the interval

## Review 1. The vertical map

[Transport35](../../formalization/FlatParameters/FlatParameters/Transport35.lean)
defines the endpoint map for any chosen lifts on the lines
`j ↦ (u,j)`. The choices retain an identification of the initial endpoint
with the given object. [Transport35Map](../../formalization/FlatParameters/FlatParameters/Transport35Map.lean)
checks that they come from choices on all lines and give a map of
families, with either a small or a large base. The explicit type and
the inferred type differ by beta conversion.

## Review 2. Two triangles

[Transport35Square](../../formalization/FlatParameters/FlatParameters/Transport35Square.lean)
uses dependent function extensionality on the given identifications,
so it can move the mark of the original section to the bottom edge.
[Transport35Faces](../../formalization/FlatParameters/FlatParameters/Transport35Faces.lean)
takes the composition and cancellation rule on every triangle as
an explicit input. Apply composition to the lower triangle and
right cancellation to the upper triangle. They have the same
diagonal. The vertical edge formulas are compared by function eta.
[Transport35Sweep](../../formalization/FlatParameters/FlatParameters/Transport35Sweep.lean)
then uses all horizontal lines in the base and the chosen vertical
lifts. This part works for an arbitrary predicate on sections.

## Review 3. Product bases and chosen lifts

[Transport35Combination](../../formalization/FlatParameters/FlatParameters/Transport35Combination.lean)
uses the actual interval and the predicate `TT.localEdge` after
the two triangle tests have been combined. The domain is the
product of an arbitrary type with the interval.
[Transport35Product](../../formalization/FlatParameters/FlatParameters/Transport35Product.lean)
and [Transport35Choice](../../formalization/FlatParameters/FlatParameters/Transport35Choice.lean)
recover the choice `λ u. W (λ j. (u,j))` from the original
`Categories.coherent` hypothesis. The conversion for the vertical
line uses the definition of the line itself, with the original
base point held fixed. The shared L36 map can therefore use the
same transport.

## Review 4. Actual transport

[Transport35Preserves](../../formalization/FlatParameters/FlatParameters/Transport35Preserves.lean)
specializes `EdgeComposition.compositionTyped0/1` to the product.
Both arbitrary choices of vertical lifts and the actual restriction
of the given choices on all lines give `GlueLift.Preserves`.
[Examples](Examples.lean) expands the resulting endpoint map and
its action on the marked sections in both sizes.

The restriction square for the ordinary horn in Definition 19 is
proved separately in
[CoherentPromotion](../CoherentPromotion/README.md). This proof
uses the local predicate on sections underlying the gluing
construction, including the full space of source paths.

```sh
cd formalization/FlatParameters
lake build FlatParameters.Transport35Preserves
lake env lean -j1 ../../experiments/IntervalTransport/Examples.lean
```
