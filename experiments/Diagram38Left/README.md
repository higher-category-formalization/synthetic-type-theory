# Left inverse on flat diagrams

The pilot applies Corollary 37 to the family decoded by an arbitrary
flat input diagram.

1. In the locked context recover the four tests and the actual
   coherent choice of the diagram. The extra lock for the comparison
   is provided by idempotence of flat.
2. Use the computation on the first projection and the rebuilding
   calculation to identify the family in Corollary 37 with the family
   glued from the forward record. The resulting path is the left
   computation used by the diagram criterion.
3. For an arbitrary branch, choose a fresh flat input. Elimination on
   flat gives the left inverse homotopy for all inputs. The right
   computation remains an explicit premise of the equivalence criterion.

The assumptions for this step are unary locality and the A4, A5 and
A6 inputs of Corollary 37. In the descent variant, the unary locality
input is derived from the displayed probe data and A6.

Each step was checked in the experiment before integration. The example
cancels the flattened forward map on paths using only the left inverse.
Build `FlatParameters.Diagram38Left` from `formalization/FlatParameters`
and run `lake env lean -j1 ../../experiments/Diagram38Left/Examples.lean`.
