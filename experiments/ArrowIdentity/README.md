# Recovering the full arrow on the cylinder

The pilot starts with the canonical readout in Diagram38. Its source
consists of codes over X × I. Its target records a family of triples
(A,B,h), names for the two families and a proof that h preserves local
edges. Both sides of the final map are under ♭.

* In ArrowInduction and ArrowSquare, ordinary univalence and two
  applications of identity elimination give an induction principle
  for equivalences. Applying it at both ends proves that a commuting
  square with vertical equivalences gives a path of triples.
* ArrowProjections through ArrowPoint supply the equivalences on
  the two ends of gluing. The bottom projection uses the set property
  of I and the top projection uses disjointness of the endpoints.
* ArrowAtLine and ArrowComponent specialize the comparison to an
  actual chosen lift along the vertical interval. Preservation by
  the projection gives the commuting square. ArrowReadout gives the
  family path by function extensionality.
* ArrowReturn uses uniqueness of decoding, the η path of a record
  and propositionality of its labels. The resulting right inverse
  holds for any name of the glued family. Together with the left
  inverse from Corollary 37 this proves isEquiv for the specified
  readout under ♭.

The integration is in [ArrowReturn](../../formalization/FlatParameters/FlatParameters/ArrowReturn.lean)
and its imports. From formalization/FlatParameters run
`lake build FlatParameters.ArrowReturn` and
`lake env lean ../../experiments/ArrowIdentity/Examples.lean`.
The independent client checks types and transitive proof dependencies,
including the actual raw Cat code. It excludes the external classifier,
straightening and the raw space code. The theorem takes A4, the A5 and
A6 detection rules, and unary locality or its reflection inputs.
Fixing the endpoints and comparison with unboxed Hom are separate steps.
