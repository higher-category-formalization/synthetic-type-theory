# TwistedHCFP pilot

The first verified version is archived at `8e39bec`. This pilot now uses the
[production sources](../../formalization/TwistedHCFP/README.md) directly.

The complete pilot checked the actual functor, its action on families of maps and the comparison with the inverse evaluation. The audit traced the §8 and §9 dependencies through the external classification.

Run `lake build` and `lake env lean -j1 Checks.lean` here.
