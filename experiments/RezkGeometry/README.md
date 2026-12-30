# Pilot for the Rezk comparison and transfer of RS 10.10

The [library guide](../../formalization/RezkGeometry/) describes the
two stages, proof strategy and scope. This package retains a test of
the original separate dependencies on [RezkTransfer](../RezkTransfer/),
[FiniteDiagrams](../FiniteDiagrams/) and [GroupoidTransfer](../GroupoidTransfer/).
It compiles the canonical sources in the library. Run `lake build`
and `lake env lean Checks.lean`. The audit also rejects an accidental
dependency on the previously proved geometric 10.10.
