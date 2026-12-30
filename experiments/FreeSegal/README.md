# FreeSegal pilot

The experiment tests both primitive directions of RS 5.5, a dependent declaration and the values, endpoints, substitutions and path laws of §8.

The pilot at `a7e7450` was integrated in
[formalization/FreeSegal](../../formalization/FreeSegal/).
The implementation and its audit now live together there. To reproduce
the tests, run `lake build` followed by `lake env lean Checks.lean`
from that directory.
