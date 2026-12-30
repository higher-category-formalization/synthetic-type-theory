# Reindexing the target

1. The pilot specialized the restriction of cubical tests to a composite
   presented up to conversion. It uses `Cocart.restrictTyped` for every
   dimension, including the chosen lifts in dimension one.
2. `lake build FlatParameters.MarkedReindex` passed 1,517 jobs. The
   first projection on the base computes to the exact family occurring
   in `MarkedRows.projectTyped`, giving both ends of the morphism.
3. `Examples.lean` restricts twice, first along a user-supplied map and
   then along the interval projection. `Checks.lean` checked 11,950
   imported declarations against the three standard Lean axioms and
   verified three proof dependency tests.
