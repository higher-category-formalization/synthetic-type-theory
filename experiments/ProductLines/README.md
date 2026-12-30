# Section equivalences with an extra parameter

For T small, D,E : I → T → U₀ and h(i,t) : D(i,t) → E(i,t),
write D′(i) = Π t, D(i,t) and similarly E′. Let h′(i) act pointwise.
[ProductLine.proofTyped](../../formalization/FlatParameters/FlatParameters/LineResult.lean)
gives the following rule in the object syntax.

* On each line at fixed t assume pointwise Rezk and Segal conditions,
  chosen coherent local lifts, innerness on the triangle pulled back
  along its first coordinate and preservation of local edges by h.
* Assume h′(0) and h′(1) are equivalences.
* Then the induced map (Π i, D′(i)) → (Π i, E′(i)) is an equivalence.

The endpoint hypotheses concern maps of entire products. In a cube
induction one has no reason to assume that h(0,t) is invertible for
an ordinary variable t.

## Review

[LineConditions](../../formalization/FlatParameters/FlatParameters/LineConditions.lean)
uses restriction along the horn inclusion for both Segal and
repeated-target innerness, in the first case on constant families.
The restriction for Rezk types uses the walking equivalence.
[SectionProducts](../SectionProducts/) handles the lift and
preservation inputs. The required comparison on the product is
constructed using `Realization.inverseDataTyped`. It is not a premise
of the final rule. [LineBridge](../../formalization/FlatParameters/FlatParameters/LineBridge.lean)
collects these proofs for [ShortAction](../ShortAction/). The raw
conversion checks use β on the actual local-edge predicate.

The [pilot client](Examples.lean) reuses the result under a flat lock.
Its audit traversed 7,561 declarations, checked 18 positive dependencies
and excluded the raw classification codes and the external results.
The induction over cube dimensions and the comparison to maps of
total spaces require additional arguments.

Run from formalization/FlatParameters with `lake build FlatParameters.LineResult`
and `lake env lean -j1 ../../experiments/ProductLines/Examples.lean`.
