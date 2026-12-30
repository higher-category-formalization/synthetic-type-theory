# SegalParameter pilot

The experiment isolates the constructor equations required for a primitive proof of 5.5. The FreeSegal package now supplies those equations.

The pilot at `35dba33` was integrated in
[formalization/SegalParameter](../../formalization/SegalParameter/).
The implementation and its audit now live together there. To reproduce
the tests, run `lake build` followed by `lake env lean Checks.lean`
from that directory.
