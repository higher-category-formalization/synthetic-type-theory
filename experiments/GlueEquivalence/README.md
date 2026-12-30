# Recovering an interval family

This test composes the previous independent results for Lemmas 34–36.
The base X is flat in U₁. The fibers of A over X × I lie in U₀.
The target B is built from the two restrictions of A and actual
transport along vertical lines.

The [proof](../../formalization/FlatParameters/FlatParameters/GlueEquivalence.lean)
uses the named map in both tests. Its endpoint restrictions pass the
test at flat points via A4. The upper endpoint uses stationarity on a
constant line. Preservation and the four tests on B follow from
[GluePreservation](../GluePreservation/). The cube argument of
[LineInduction](../LineInduction/) with A5 and A6 now applies to
the total map. The resulting ordinary equivalences on all fibers
give a path of type families by [FamilyPaths](../FamilyPaths/).

In `equivalence` the coherent choice may be any choice available under
the flat lock. The structure witnesses may be ordinary.
`corollary37` uses the witness from the given flat record.
`byDescent` replaces the unary locality premise by the two specified
reflection units, comparison data and simplex tests. These inputs
and A4–A6 are explicit. This is a relative syntactic derivation.
The comparison of maps to the category universe is a subsequent step.

Run `lake env lean ../../experiments/GlueEquivalence/Examples.lean`
from the built FlatParameters package. The [client](Examples.lean)
checks transitive dependence on the actual endpoint computations,
the motion of both boundaries, initial replacement and total detection.
It rejects the external classifiers and the raw universe codes.
