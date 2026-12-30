# DiagramEndpoint pilot

The first verified version is archived at `3d4f34a`. This pilot now uses the
[production sources](../../formalization/DiagramEndpoint/README.md) directly.

The calculation of the composite uses the enriched unit and the literal identity. It supplies a test for the transfer proof, with a separate comparison for restriction to the strict source.

Run `lake build` and `lake env lean -j1 Checks.lean` here.
