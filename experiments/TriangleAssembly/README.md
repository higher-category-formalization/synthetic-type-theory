# A preserving map into the double gluing

[Glue39](../../formalization/FlatParameters/FlatParameters/Glue39.lean)
uses a flat base X in U₁ and a small family over X × Δ². The four tests
include the chosen coherent local lifts. The family used for the target
is obtained by restricting the second gluing. Its first gluing uses the
bottom arrow and its bridge uses the projection followed by the right
arrow. `normalEq` identifies this expression by reflexivity.

## Review

1. The [triangle calculation](../Triangle39/) extends to the square.
   The first assembly experiment isolated the equality of the two
   composites as an explicit premise of `reduction`.
2. [AdjustedTransport](../AdjustedTransport/) proves the pointwise
   equation at arbitrary parameters, including both endpoint corrections.
   Comparing components separately permits kernel checking without
   normalizing the entire proof of agreement in the first gluing.
3. `byPoint` assembles those components over the product. The square of
   equivalences identifies the two glued families. Transport of the map
   from Lemma 36 in the resulting family identity preserves both its
   marking and its total equivalence. Pull back and transport the source
   along the retraction path to obtain the map on the triangle.

`witness` records this construction with existentials for the paths.
Lemma 34 enters through the cylinder comparisons used for both stages
of gluing. The result gives no judgmental computation rule on the short
edges. The two inverse laws over the spine belong to Corollary 40.

The [client](Examples.lean) spells out the iterated target and checks
the dependency closure of Lemma 39, including independence of the Cat
classifier. [Glue39Diagram](../../formalization/FlatParameters/FlatParameters/Glue39Diagram.lean)
then specializes the result to the decoder of a diagram into Cat.

Run from formalization/FlatParameters

    lake build FlatParameters.Glue39Diagram FlatParameters.NamedDua
    lake env lean ../../experiments/TriangleAssembly/Examples.lean
