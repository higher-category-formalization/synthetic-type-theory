# Adjusted transport for Lemma 39

[AdjustedTransport.component](../../formalization/FlatParameters/FlatParameters/AdjustedTransport.lean)
proves `TriangleAssembly.ComponentRule`. Its inputs are a parameter type
in U₁, a small family over the parameterized triangle, its four tests,
coherent choices of lifts, a parameter and a height. The result is a
derivation of the commutativity condition at that pair. The client
[Examples.lean](Examples.lean) also assembles the components into one
term over the whole product.

## Experiment and integration

* Motion compares the chosen endpoints on two equal lines in a set
  with arbitrary endpoint paths. Pair eliminates the two coordinate
  adjustments and Path combines these facts with the square law.
* Configure and Boundary specialize to the interval and the triangle.
  Checking the law directly after specialization failed. The new
  `Input.sorted` checks it over eight variables, including the interval,
  both endpoints and the target. Simultaneous substitution supplies
  the geometric data.
* Fiber restricts the original lifts to a fixed parameter. Square
  applies `SquareTransport.fromFour` to the square
  (i,j) ↦ ((t ∨ i) ∨ j,j). It uses the comparison with the vertical
  line at t and the chosen path along the top. The paths from t to
  t ∨ 0 and from t ∨ 1 to 1 are retained in the bottom transport.
* Projection computes the first projection of the gluing map on a
  pair. Right compares the transported input and the final edge by
  congruence for both transports. This split avoids normalizing the
  discarded seam witness. The [left comparison and assembly](../../formalization/FlatParameters/FlatParameters/AdjustedTransportComparison.lean)
  identify the whole result with the exact gluing condition.
  Applied performs substitution back into an arbitrary context.

The component result has no A4, A5 or A6 premise. Any later
use of these principles in the gluing equivalence is separate.

Run from formalization/FlatParameters

    lake build FlatParameters.AdjustedTransport
    lake env lean ../../experiments/AdjustedTransport/Examples.lean
