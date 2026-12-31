# Unboxing the hom type in Corollary 38

The lower-level [argument](../../formalization/FlatParameters/FlatParameters/Directed38Stable.lean)
takes a witness that the constant-line map on Hom is invertible. Apply
A5 to that hom type and invert the resulting equivalence from ♭Hom to
Hom. Compose with [the boxed equivalence](../NamedArrows/). This keeps
both endpoint paths and the ♭ on the function type.

The [Segal route](../../formalization/FlatParameters/FlatParameters/Directed38.lean)
derives the required witness using [the small path codes](../CatSmallPaths/)
for Cat and [the Segal argument](../HomLocality/). The Segal hypothesis
on Cat is an explicit input of this route. It would require Lemma 41
for a proof in that order. The [direct argument](../Edge38/) now
discharges locality by the parameterized cylinder comparison.

From formalization/FlatParameters, run

    lake build FlatParameters.Directed38
    lake env lean ../../experiments/Directed38/Examples.lean
