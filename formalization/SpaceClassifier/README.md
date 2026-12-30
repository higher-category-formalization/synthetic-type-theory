# A complete Segal space of codes for spaces

Import `SpaceClassifier` and open
`RSTT.Simplicial.DirectedUniverse.Completeness`. Run `lake build`
and `lake env lean Checks.lean` in this directory. The source layout
retains module names used in earlier experiments. Their package
configurations now refer to these files.

- `InternalUniverse`, `UniverseBridge` and `Classifier` construct small
  displays and compare their lifting properties with Reedy fibrations.
- `UniverseExtension` supplies the equivalence extension argument and
  univalence for codes. The selected universe of spaces classifies
  small Reedy left fibrations.
- `DirectedUniverse`, `DirectedInverse` and `DirectedTriangle` treat
  transport of the universal family, its comparison with maps,
  the construction of an inverse and the two-arrow Segal comparison.
- `SpaceCompleteness` proves Rezk completeness and the finite diagram
  criterion. This part relies on `RezkComparison` for A.25.

For a universe of slots in `Type u`, the classifier and the universal left
fibration live at level `u + 1`. The theorem `css` proves the HCFP predicate
`IsCompleteSegalSpaceSpec (obj Spaces)`. The conclusion `finite` gives the
ambient trivial fibration of RS A.25. No resizing is used.

Let J be the nerve of the codiscrete category on two objects, D the power
of the classifier by J, and P the product of D with J. The construction
works at the generic pair (u, j) in P. For any two J coordinates x and y,
the two opposite edges and the triangles (x,y,x) and (y,x,y) induce maps
of the decoded families. Both long edges are literally constant.
`Acts.compose` constructs a lift of each long edge that realizes the
composite transport. A constant lift has the same input. The lemma
`unique` applies A.29 to the two lifts and evaluates at the end, so
`round` gives vertical homotopies of the composites to the identities.

`Inverse.code_path` applies ordinary univalence of the classifier to the
resulting equivalence over P. Transposition gives a vertical deformation
of constant-after-evaluation to the identity of D. Evaluation of a
constant diagram is the identity. This proves a levelwise weak equivalence.
The Reedy fibration part follows from the mono of the source vertex.
`identification` and `atSource` identify both the weight and its marked
vertex in HCFP. `complete` passes to the weighted limit and `css` adds
the previously proved Segal condition.

This route uses the composition of **lifts** and ordinary univalence.
It needs no general comparison for composable strings of length three.
The result is independent of the interpretation of the synthetic Rezk
predicate. The comparison with the interpreted predicate at a free type
parameter is now available in [RezkGeometry](../../formalization/RezkGeometry/). Identifying this particular classifier with the
external ∞-category of spaces is a further comparison.
