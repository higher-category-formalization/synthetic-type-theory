# Dependence of gluing on the arrow diagram

Import `FlatParameters.Glue38` and open
`RSTT.FlatParameters.Derivation`. All comparisons are internal paths or
judgmental conversions in an arbitrary open environment.

1. `Diagram38.rebuild x r` applies `RelativeGluing.Glue` to the three
   projections of a family of arrow codes. `rebuildDecode` computes the
   result on the endpoints and chosen transport of a cylinder A to the
   family `Glue36.Applied.B`. `restoreAction` includes the computation of
   the actual forward map followed by the extracted reverse family.
2. `Diagram38.etaTyped` gives the path back to an arbitrary arrow diagram
   after rebuilding the record of its three projections. The term uses
   both dependent pair eliminations and internal function extensionality.
   `rebuildExpanded` applies this path to the family constructor.
3. `Glue36.Applied.sameTarget` transfers equality of cylinder families
   A and A′ to equality of their glued families, with arbitrary coherent
   choices on each. The first family supplies the pointwise Rezk and inner
   tests. `Diagram38.sameDecode` uses Lemma 31 to eliminate dependence on
   the choices. `Applied.independent` gives the fixed-family instance via
   its four tests. These statements concern families of small types on
   X × I for X in U₁. The final comparison of their names is separate.

[Examples](Examples.lean) compare the actual reverse family with another
choice on a decoded cylinder and apply the diagram eta path to gluing.
The pilot modules moved into
[FlatParameters](../../formalization/FlatParameters/FlatParameters).
Recheck from the repository root with

```sh
cd formalization/FlatParameters
lake build FlatParameters.Glue38
lake env lean -j1 ../../experiments/GlueIndependence/Checks.lean
lake env lean -j1 ../../experiments/GlueIndependence/Examples.lean
```
