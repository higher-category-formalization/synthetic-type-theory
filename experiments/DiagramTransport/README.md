# DiagramTransport pilot

The first verified version is archived at `3c503d7`. This pilot now uses the
[production sources](../../formalization/DiagramTransport/README.md) directly.

The pilot proved the comparison for all diagrams, including the homotopy between the two actual prism lifts. The general counit lifting lemma also applies to the vertical parameters of the Yoneda transfer.

Run `lake build` and `lake env lean -j1 Checks.lean` here.
