# Extension isomorphism pilot

Run `lake build` and `lake env lean Checks.lean` here with the pinned toolchain. The current [downstream test](Section4.lean) imports the library, constructs an open family depending on both interval points, and checks both internal isomorphisms with the original order of boundary faces. The second point ranges over the endpoints. The variables occur in an order comparison inside a Figure 3 term. Exchanging them changes the raw syntax.

## Pilot history

The [PointOn pilot](../PointOn/README.md) tested structural proofs with a generic point restricted to a shape. A further trial converted the two target types back to the original family under two shape binders. Its shared type and term comparison is now in `ProductOrder.betaFamily`. The current test exercises `ProductExtension.ofTwoVariables`.

The admissibility of the additional point comparison rule remains open.
