# OpenReedy pilot

The experiments separate determinacy, existence, descent, and the additional section interpreting RS 4.6. The final test unfolds the last parameter at a mixed tuple after erasing tags.

The pilot at `477e095` was integrated in
[formalization/OpenReedy](../../formalization/OpenReedy/).
The implementation and its audit now live together there. To reproduce
the tests, run `lake build` followed by `lake env lean Checks.lean`
from that directory.

## Regression in the integrated model

The small downstream package here now combines the independent
[diagonal syntax test](../DiagonalBase/) and the integrated reader.
[DiagonalReading](DiagonalReading.lean) proves equality of the two
geometric maps in all bidegrees, then equality of the interpreted
families for every admissible assignment of the fresh type. The theorem
`not_reflected` pairs this with the failure of judgmental equality in
the extended syntax. This does not assert a separation for all types
of the bare language.

Run `lake build` and `lake env lean Checks.lean` here to repeat the
test and its axiom audit.
