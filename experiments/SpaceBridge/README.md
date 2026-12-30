# Space comparison pilot

The verified sources are now in [SpaceBridge](../../formalization/SpaceBridge/README.md).
This package builds those same Lean files via the source directory
setting. The initial comparison is archived in commit b2276ce.
The extension to the actual action was first tested by elaborating
the two additional modules in this experiment against that build.

Run `lake build` and `lake env lean -j1 Checks.lean`.
