# Storing a marking at every parameter

For b : I, u : I → U and x : u(b), let

    B(i) = Σ y : u(i), Π p : b = i, y = transport(u,p,x).

Here the transported point is written as the function of p applied
to p. For a pointwise Segal family u, each B(i) is Segal. This
keeps the paths at b in the type on which we use a horn filler.
We do not need decidability of b = i.

## Experiment and review

[Examples](Examples.lean) checks an internal statement for a general
map j and specializes it to the literal Segal test. For any j-local T
and u : X → T, the type Σ y:T, Π w:X, y=u(w) is j-local. Apply
[LocalLimits](../LocalLimits/) to the family of homotopies to each
constant diagram u(w). [LimitParams](../../formalization/FlatParameters/FlatParameters/LimitParams.lean)
separates the comparison of the source and target of restriction
from the common function body. This avoided normalizing the full
isEquiv type in a single kernel computation. The real restriction
term remains the same.

[MarkedValues](../../formalization/FlatParameters/FlatParameters/MarkedValues.lean)
instantiates the result at the zero endpoint in the four-variable
context used for the return triangles. This uses the pointwise Segal
premise. To obtain the triangles themselves one must still compare
these marked sections with the evaluation fiber and identify the
diagonal with the realization of a vertical edge.
