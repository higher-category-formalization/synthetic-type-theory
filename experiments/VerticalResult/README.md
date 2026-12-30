# Vertical transport with the marked line rules discharged

The [endpoint calculation](../VerticalTransport/) takes two line rules.
[MarkedRows](../MarkedRows/) proves both from unary locality. Using these
proofs in the transport calculation gives the equality of maps for every
x, with the same four-test witness that selected the transport.

The `byDescent` version uses A6, the two comparison units with their
universal property and the A7 tests on those units to prove the unary
locality premise. [Examples.lean](Examples.lean) checks the resulting
square for the identity map on the decoded family over the candidate
universe. This uses the classifier's four tests. Directed univalence
of that universe is a later step.

The pilot and its decoder client passed before transfer. For a rerun use
`lake build FlatParameters.VerticalResult` then
`lake env lean -j1 ../../experiments/VerticalResult/Examples.lean`
from formalization/FlatParameters.
