# Core comparison experiment

The tests started with lifting maps of zero rows and comparing two
lifts. The object-space calculation for the coherent nerve then gave
a weak equivalence that is natural up to homotopy. This left the
specific map supplied by a resolved flat context undetermined. Testing
its degree-zero composite with the replacement unit settled that
question for every extension of the presheaf counit.

The proofs have moved to [CoreComparison](../../formalization/CoreComparison/README.md).
After building that package, run
`lake env lean -j1 ../../experiments/CoreComparison/Use.lean` from it
for a test with the default replacement.
