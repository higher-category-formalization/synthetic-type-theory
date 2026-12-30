# TaggedFamilies pilot

The experiment keeps constructor information in the proof of determinacy. Forgetting this information gives ordinary split Reedy families and their sections.

The pilot at `1b09931` was integrated in
[formalization/TaggedFamilies](../../formalization/TaggedFamilies/).
The implementation and its audit now live together there. To reproduce
the tests, run `lake build` followed by `lake env lean Checks.lean`
from that directory.
