# Experiments on dependent horns

These tests use the [HornLifts package](../../formalization/HornLifts/README.md).
The pilot modules moved into that package after the following checks.
[Examples.lean](Examples.lean) imports the public API.

1. **What does the contractibility test see?** The interval test starts
   with two arrows over the identity and a path in the endpoint fiber.
   The first triangle transports one endpoint. The second triangle has
   its long edge prescribed by the first. The vertices of the pullback
   are actual pairs of triangles (`Input.pairs`). Retaining the higher
   simplices allows the right-fibration criterion to apply. The reverse
   test uses the reflexive path and a degenerate first triangle. This
   recovers every strict outer-horn boundary, including over a degenerate
   original base arrow.
2. **Does the comparison survive varying inputs?** Reindexing a request
   and its cylinder preserves the condition. The comparison with
   `LocalLifts` is defined on all parameter maps, with a separate proof
   of compatibility with substitution. A uniform choice then yields
   global cocartesian edges and closure. Testing each point separately
   remains useful over a fixed base edge. The proof of closure uses the
   uniform choice.
3. **Which maps and families are recovered?** The marked nerve has
   precisely the required maps between natural objects. The same maps
   are detected by preservation of all dependent sections. A
   presentation carrying those sections and giving an equivalence on
   total spaces yields a marked homotopy inverse. Taking the coherent
   nerve of the universal square preserves the pullback. The relative
   inner-horn and completeness conditions descend along that square.
   Recovering row zero transports the chosen cylinders back, including
   the naturality proofs. These comparisons use the geometric models of
   the papers.
4. **Does the functor constructed in Straightening have this meaning?**
   After testing the universal family and its edge transport, we used
   the counit at the input diagram to identify the classifier of the
   actual functor value. Reversing the Cartesian projection gives a
   small family. Its large lift has the required presentation. For
   each change of base the two small projections admit an equivalence
   preserving cocartesian edges. The final example checks this
   statement on the actual functor, without an assumed classifier.
5. **Does the preservation test work in higher dimensions?** In the
   first pilot the transpose of an unrestricted family gave the
   vertical edge condition. The identity on the underlying source
   then gave a monomorphic Kan fibration on mapping spaces. A triangle
   with moving parameter converted the vertex test into a lift of the
   whole family. The covariant version recovers the dependent sections
   in all contexts. The [downstream test](Higher.lean) now uses only
   the first point of a path to lift the path uniquely.
6. **Do coherent diagrams lift?** The ambient category needs to allow
   all maps over the base. Marking only vertical Cartesian edges
   realizes this requirement on the entire mapping space. The
   preservation predicate is closed under units and composition.
   The HTT subcategory theorem then computes the image of the nerve.
   [Diagrams.lean](Diagrams.lean) checks the lift with no hypothesis
   on the shape of the diagram.

Run from `formalization/HornLifts` with the package toolchain.

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/HornLifts/Examples.lean
lake env lean -j1 ../../experiments/HornLifts/Higher.lean
lake env lean -j1 ../../experiments/HornLifts/Diagrams.lean
```
