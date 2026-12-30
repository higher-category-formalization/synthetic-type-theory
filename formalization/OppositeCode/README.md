# Pointwise opposites and the variance of unstraightening

The [Grothendieck construction](../Cocartesian/README.md)
at the original HCFP pin takes a diagram on the opposite base encoding
opposites of the desired fibers. This package accepts an arbitrary
covariant diagram `F : B ⟶ catInfinity.{u}` on a simplicial set B of
level u+1. It uses the same construction, with a coherent conversion
of the input.

1. Compose F with HCFP's `catInfinityOpposite`. This changes the values.
2. Apply `SSet.opFunctor.map` to the composite, reversing the indexing
   arrows as well. Use `catInfinity.oppositeIso.hom` to change to HCFP's
   ambient presentation.
3. Apply `Construction.projection` to that classifier. The opposite of
   the result has a marked comparison to the universal Cartesian
   fibration. In the original orientation the result is cocartesian
   and admits coherent local lifts.

The first step implements the operation x ↦ C(x)ᵒᵖ familiar from
ordinary diagrams. HCFP constructs the functor up to homotopy through
geometric realization and singular complexes. `vertex` computes the
encoded object in terms of the chosen functor to Cat∞ followed by
`catInfinityOpposite`. It does not identify the result strictly with
the opposite of the original value.
`edge` compares a given edge represented by f with its objectwise
opposite up to homotopy. `recover` is a homotopy of diagrams after
applying the operation twice. The code commutes strictly with changing
B. These facts do not upgrade the comparison of transition functors to
a single equivalence natural in all parameters.

## Build

Run `lake build` and `lake env lean -j1 Checks.lean` here. For a cold
build on a memory-constrained machine, first build
`+HigherToposTheory.Chapter3.CatInfinityOppositeInvolution:olean`.
This package needs HCFP 43d9eb0e and LeanFormalizations 47b7eaff.
The extra functor is absent at the older pin. The package builds
the source of Cocartesian directly into the OppositeCode cache
using the newer dependency tree throughout. It leaves the older
package's artifacts and its dependency lock unchanged.
