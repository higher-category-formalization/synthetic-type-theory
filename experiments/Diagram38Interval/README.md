# Evaluating the large contractible base

This pilot instantiates the large base of the diagram comparison
at X = Σ Y : U₀, I = Y. Each step was checked in the experiment
before promotion to `FlatParameters.Diagram38Interval` and its imports.

1. The center is (I, refl I). The based path contraction gives a
   path from this exact center to any point. On X × I the
   contraction keeps the second coordinate fixed.
2. Evaluate a diagram at the center. Pull an interval diagram back
   by the second projection. At any interval point j, restriction
   along the j-slice commutes by conversion with center evaluation
   in the first direction, and with the constant map in the other.
3. The contraction and function extensionality give the two left
   inverse laws. The right laws use function eta and reflexivity.
   This proves invertibility for each of the four specified maps.
   The codomain can be any type in U₁.

Build `FlatParameters.Diagram38Interval` from
`formalization/FlatParameters` and run
`lake env lean -j1 ../../experiments/Diagram38Interval/Examples.lean`.
The examples specialize to Cat, exercise both endpoints and lift
the projection comparison to the flattened diagram types.
