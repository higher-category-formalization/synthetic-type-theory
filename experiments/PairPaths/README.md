# Dependent pair paths with their first projection

[PairPaths](../../formalization/FlatParameters/FlatParameters/PairPaths.lean)
uses X : Uₙ and A : X → U₀ for n = 0 and 1. For i,j : X and
u : A i, v : A j the two proofs give invertibility of

    encode : ((i,u) = (j,v)) → Σ p : i=j, carry 0 X A i u j p = v.

The term transports (refl i, refl u) in the displayed family on
Σ X A. Its first projection is homotopic to ap fst by path
induction. [PairEngine](../../formalization/FlatParameters/FlatParameters/PairEngine.lean)
checks the projection from a computed motive by reducing the type,
checking formation of the resulting dependent sum and using
conversion in the object calculus.

For fixed (i,u), sum the target over all pairs. Its center uses the
two reflexivities. [PairCenter](../../formalization/FlatParameters/FlatParameters/PairCenter.lean)
first contracts the displayed paths by induction at u, then
allows a variable base path by induction at i. The two dependent
sums and the outer pair are eliminated separately. The initial
combined certificate exceeded the pilot memory budget. Explicit
conversions between the curried and uncurried motives keep the
subsequent checks small. [PairCone](../../formalization/FlatParameters/FlatParameters/PairCone.lean)
contracts the total space. The internal identity-system theorem
then gives invertibility of precisely the transport map.

Run `lake build FlatParameters.PairPaths` and
`lake env lean -j1 ../../experiments/PairPaths/Examples.lean`
in formalization/FlatParameters. The audits from the two proofs
visited 2,836 and 2,839 declarations. Both use
`Derivation.identitySystem` and exclude the raw universe codes and
external classification. The separate attempts with bases in U₀
and U₁ keep the fiber at level zero.
