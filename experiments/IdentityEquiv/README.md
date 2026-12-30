# The map in LICS Axiom 1

The experiment started with the reflexivity case. For each x in A and
p from x to y, J identifies the pair (x,p) with the specified center
(y,refl y) of the identity fiber at y. The varying endpoint in this J
is y. A second elimination on the whole Σ pair is necessary to contract
an arbitrary element of the fiber. The resulting family of contractions
is the second component of the identity equivalence.

The integration is in [FlatParameters](../../formalization/FlatParameters/).
`Canonical.typed` uses J on a path of types, with this equivalence at
reflexivity. Only after checking that construction does `Judges.ua`
witness contractibility of the fibers of this particular map. The
[clients](Examples.lean) keep arbitrary open type parameters as well
as a universe instance. Run from `formalization/FlatParameters`.

```sh
lake build
lake env lean -j1 ../../experiments/IdentityEquiv/Examples.lean
lake env lean -j1 Checks.lean
```

The dependency check traverses both eliminators and rejects the
univalence constructor on the formation path. Computation checks the
underlying map at reflexivity. The independent cubical verification in
[Univalence](../../formalization/TriangulatedModel/TriangulatedModel/Univalence.lean)
still needs a common interpretation of all the derivations above.
