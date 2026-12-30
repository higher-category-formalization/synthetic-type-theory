# Dependent products of families over one line

Fix a small type T and a family A(i,t) of small types depending on an
interval variable and a parameter in T. For each i put D(i) = Π t, A(i,t).
Write vₜ for the section obtained by evaluating v : Π i, D(i) at t.

* `SectionProduct.lineTyped` constructs a local-edge witness for v
  from local-edge witnesses for every vₜ.
* `SectionProduct.liftAllTyped` constructs `TT.hasLocal D` from
  choices of local lifts for each A(−,t).
* `SectionProduct.sendAllTyped` proves preservation of local edges
  by the map on dependent products induced by α(i,t). It assumes
  componentwise preservation, choices of lifts on the source lines
  and the comparison of lifts with fixed start on D, expressed as
  `LocalSelection.compared`. The latter is available by
  `Realization.compareSegal` and `Realization.inverseDataTyped` when D
  satisfies the pointwise Rezk and Segal hypotheses. No choices on
  the target are required for preservation.

## Review

On a triangle (i,j), the mark on a value y in D(i) consists of a
path y = v(i) when j = 0. Function extensionality, univalence,
exchange of the two products and distribution of a dependent sum
give an equality between this marked type and the product of the
corresponding marked types in A(i,t). The proof works for any
type of marking parameters W. The pointwise witnesses are retained.

[SectionOrthogonal](../../formalization/FlatParameters/FlatParameters/SectionOrthogonal.lean)
extends each column separately across any map and verifies both
inverse laws. The family of each column may vary. Applying this
to the diagonal and using the two directions of
[MatchingDiagonal](../MatchingDiagonal/) proves the first assertion.

In forming a section from chosen component lifts, evaluation recovers
an η expansion. The proof transports each mark along the typed η path.
Separating the dependent tuple of chosen lifts from the operation that
selects it allows the kernel to check each computation separately.

Given an arbitrary marked edge v, choose at v(0) a lift known to be
marked in every column. It agrees with v in the type of lifts with
specified starting path by the assumed comparison and
`LocalSelection.reattach`. Transporting the column marks along this
path, applying preservation in each column, and reassembling gives
the third assertion. This is the product step for the higher cube
tests of Lemma 34. Establishing the remaining inputs for the line
calculation and building all the flat cube tests are separate tasks.

The [pilot audit](Examples.lean) checked 4,417 reachable declarations
and ten required dependencies of the preservation theorem. Run from
formalization/FlatParameters after installing the integrated modules.

```sh
lake build FlatParameters.SectionProducts
lake env lean -j1 ../../experiments/SectionProducts/Examples.lean
```
