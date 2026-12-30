# Preservation as a proposition

The pilot tests the witness type for the marked maps used in LICS
Corollary 38. All steps were checked before integration into
`FlatParameters.MarkedNames` and its imports.

1. Check the preservation predicate at its actual level with the
   interval and marking abstracted. Substitute the interval and
   `TT.localEdge`, then a map of arbitrary small families.
2. For two preservation witnesses, apply dependent function
   extensionality over a line in the base, a section in the source
   and its marking witness. The target marking is a proposition by
   the fixed-edge calculation. A large base uses mixed extensionality
   for the outermost product.
3. For a small base, the second name and the preservation predicate
   lie in different universes. Split two pairs and concatenate the
   component paths in the larger universe. Combine this with the
   independent uniqueness of the names.

No Rezk, innerness, or coherence evidence is taken as an input to
uniqueness. The test concerns a fixed family map. It says nothing
about uniqueness of the map itself.

Build `FlatParameters.MarkedNames` from `formalization/FlatParameters`
and run `lake env lean -j1 ../../experiments/MarkedNames/Examples.lean`.
