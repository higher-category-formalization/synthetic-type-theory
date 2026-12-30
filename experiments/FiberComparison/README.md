# Comparison of fibers across a square

The Lean 4.36.0 pilots were compiled with a single thread before
integration into [FiberComparison](../../formalization/FlatParameters/FlatParameters/FiberComparison/).
Run `lake env lean -j1 -DElab.async=false ../../experiments/FiberComparison/Examples.lean`
from the built FlatParameters package to test [the client](Examples.lean).

## Review

For f from A to B, h from C to D, and equivalences v from A to C
and w from B to D, the square is given by a path h(v x) = w(f x)
at each x. The endpoints have a specified path w y = d. All four
universe levels are independent.

The proof first compares f x = y with h(v x) = d. Applying w to
paths is an equivalence since its fibers contract. Path induction
moves both endpoints. Pairing over A gives the first comparison of
total spaces. The second changes domains along v. In this step the
inverse selects a point over c, reindexes the path component along
the selected identification, and pairs the result. The left inverse
uses the contraction of the fiber of v. The right inverse uses J
with the path component as a dependent argument.

The client also specializes to the comparison induced by tiny
interval transposition. The vertical arrows are the two Axiom 8
maps. The path at each input is the modal naturality proof, reversed
once to match the general orientation. The basepoint path is the
unit comparison. Moving ♭ outside both fibers uses the previously
constructed flat fiber equivalences.
