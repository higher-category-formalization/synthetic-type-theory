# Horizontal twisted arrows

For a simplicial space X the value of the horizontal subdivision in degree
n is X[2n+1], with operators induced by ordinal sum. The chosen convention
agrees with the right fibration of HCFP before horizontal reversal.
`projection X` reverses the subdivision and both factors of its base. Its
row lies over the opposite of Q × Qᵒᵖ for Q the zero row of X. The map
`unpack Q` presents that row base as Qᵒᵖ ⊗ Q.

## What was checked

- `Relative.extend` glues both end blocks and doubled faces over a
  prescribed simplex downstairs. For any subcomplex the result lifts
  against a trivial Kan fibration. For a right horn the glued region is
  exactly HCFP's inner anodyne doubled horn. Only this file uses
  `import all` for ordinal intersection and cover lemmas in
  `LeanFormalizations.Quasicategories.TwistedArrowHorn`.
- `matching` uses Reedy fibrancy alone. `left` adds the Segal condition.
  Both use vertical parameters by transposing relative restriction. The
  proof works before Rezk completion.
- `row_compare` identifies the actual maps using a product comparison
  isomorphism. `straightHom` straightens the lifted reversed projection.
  `homCode` uses the small Reedy classifier on this diagram. Theorems
  `classified` and `realizes` compare over the whole base and are stable
  under every pullback. This construction makes no choice of Yoneda
  embedding as input.
- `identify` and `restrictCSS` take the external two-variable
  classification as a hypothesis. The latter compares the fixed-source
  pullback to the row of the join representable over a complete Segal
  space, using Qᵒᵖ as input in the covariant convention. The upgraded HCFP
  adapter supplies the hypothesis separately.

## Review

The relative horn argument and the exact comparison on the row separate
two uses of the subdivision. The horizontal proof handles arbitrary
vertical parameters. Straightening on the row supplies a small diagram
that can be curried. The comparison to a join representable is a map
which is a weak equivalence after every change of base. Its existence
does not identify the particular map of mapping spaces induced by the
curried functor. That computation needs the comparison with transport.

Run `lake build` and `lake env lean -j1 Checks.lean` in this directory.
