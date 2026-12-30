# Small families and names

The pilot addresses the size issue in using the category universe for
LICS Corollary 38. Each stage was checked here before integration
into `FlatParameters.SmallNames` and its imports.

1. Restriction of all four tests works across different base levels. It
   restricts the chosen lifts as actual data. For names, whisker the
   original path in the decoder fiber and compute the associator for
   function composition.
2. For a small base X, use the large type X × (Σ Y : U₀, X = Y).
   The extra coordinate agrees with `SmallPower.thick`. Its reflexivity
   point gives a section. Restricting back returns the original family
   by projection computation followed by function eta.
3. Under the flat lock, pull the tests to the enlarged domain, apply
   the large category classifier and return along the section. Both
   restriction maps act via `mapFlat`. The result includes an actual
   path of functions to the given family. The large-base case uses the
   existing classifier directly.

This proves existence of a flat name. It does not assert an equivalence
on the small base or identify two choices of coherent lifts. The example
uses the separate uniqueness theorem for names after changing base.

From `formalization/FlatParameters`, build `FlatParameters.SmallNames`
and run `lake env lean -j1 ../../experiments/SmallFamilyNames/Examples.lean`.
