# Lifts and projection for directed gluing

Import `FlatParameters.MarkedGluing` and open
`RSTT.FlatParameters.Derivation.MarkedRows`. This pilot proves the
coherent local formulation of LICS Lemma 28 and Corollary 30.

For X in U₁, small families F and G on X and a map h from F to G,
`classified` takes the four tests of `Categories.four` on each family,
`GlueLift.Preserves` on h and `GluingHorn.LocalCut.localUnary`. It supplies

* all four tests on Gl over X × I, where
  Gl(x,i) = Σ y:G(x), ((i=0) → Σ z:F(x), h(x,z)=y),
* preservation of local edges by the first projection from Gl to
  the pullback of G.

The tests are simpliciality and the Rezk condition in each fiber,
innerness over squares, and coherent local lifts on all lines.
Preservation quantifies over every edge satisfying `TT.localEdge`.
There is no hypothesis that X itself be a category. Conversion to the
global outer horn condition belongs to [Theorem 26](../GlobalHorn/README.md).
The calculation of transport at the endpoints is separate.

`classifiedByDescent` replaces the comparison locality premise by
the level-one separation rule, the reflection units and the simplex
checks of [ComparisonDescent](../ComparisonDescent/README.md).
`onDecoder` instantiates it with the identity map of the actual decoding
family over `TT.cat`. These premises are explicit in the syntax.

## Pilot review

1. `verticalTyped` derives restriction equivalences for the dependent
   fibers over each section from the equivalences for the total space
   and the base. This uses homotopy fibers, including the identification
   with the section. `productTyped` derives restriction for a product
   indexed by a fixed type from the corresponding equivalence for each
   index. Both inverse laws use function extensionality.
2. On a line (x,k), set Qᵢ = (k(i)=0) and Z = Q₀. At a point (i,j) of
   the triangle take W = (j=0). For a glued section v the mark at vᵢ
   splits into a mark m at vᵢ.1 and a product over q:Qᵢ of
   N(W,Dᵢ,vᵢ.1,vᵢ.2(q),m), with Dᵢ the fiber of hᵢ. The notation
   and the three changes of variables are in
   [MarkedDistribution](../MarkedDistribution/README.md).
   Under a witness of Z, [the chosen lift](../GluingLifts/README.md)
   supplies a compatible local F-edge. Reassembling the total mark
   as its F-mark proves diagonal locality of N by the vertical
   comparison. The dependent cut applies because N is simplicial.
   The agreement path moves from the chosen F-edge back to vᵢ.2(q).
   The retraction through the constant product over Z removes the
   temporary witness. It uses comparison locality and requires no
   function Qᵢ → Z. `diagramTyped` assembles the marks and `edgeTyped`
   converts the diagonal test back to `TT.localEdge`.
3. `lineLiftOfLocal` pairs the lift with its specified initial path and
   its local-edge witness. For an arbitrary local glued edge,
   `linePreservesOfLocal` uses uniqueness with that initial path via
   `LocalSelection.reattach`. Projection carries the chosen edge to a
   local G-edge, so transport gives locality for the arbitrary one.
   [MarkedApplication](../MarkedApplication/README.md) specializes the
   two line rules to all lines in the open context, using the previously
   proved inner and fiberwise conditions.

## Reproduction

The modules were moved to the main package after pilot validation.
Run from `formalization/FlatParameters`.

```sh
lake build FlatParameters.MarkedGluing
lake env lean -j1 ../../experiments/MarkedRows/Examples.lean
lake env lean -j1 ../../experiments/MarkedRows/Checks.lean
```
