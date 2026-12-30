# The flat classifier with globally tested lifts

The target of [CocartClassify](../../formalization/FlatParameters/FlatParameters/CocartClassify.lean)
is the following sum over h : X → U₀ for a flat X : U₁.

* Every fiber is simplicial.
* Every fiber passes the walking-isomorphism test.
* The dependent inner restriction is an equivalence on every triangle.
* For each line u and each start in h(u(0)), choose a dependent edge
  with the specified initial path and the [global square test](../GlobalHorn/).

`Cocart.forFlatBasesTyped` derives an equivalence between ♭(X → Cat)
and ♭ of this sum, using the original raw Cat code.
`Cocart.classifyTyped` compares the flat fiber of forgetting a code
over a given flat h with the flat structure on h. `Cocart.decoder`
provides the four conditions on the decoding family over Cat.

## Review of dependencies

The comparison on lift choices needs the Rezk and inner witnesses.
Using an independent product of four equivalences would lose these
arguments. Instead apply totalization twice, first over the inner
witness, then over the Rezk witness, and preserve the simplicial
witness by the product equivalence. The flat comparison is now
fiberwise over the same family h. The final step totals this flat
comparison over h using the established descent result.

The pilot build, open and closed clients, and transitive proof audit
passed. The comparison on the four conditions does not use any raw
classifier code. The decoder and the two classification theorems do
use `TT.cat` and `TT.catTest`. The audit explicitly requires those
dependencies. It rejects the external Cat∞ construction, external
classification and straightening. Run `lake env lean -j1
../../experiments/GlobalClassifier/Examples.lean` in formalization/FlatParameters.

This is a square formulation of LICS Theorem 33. It uses small
fibers and bases in U₁. Passing between the specified-diagram
criterion and Definition 19 on total spaces, changing universe
levels and interpreting the derivation in the cubical model remain
separate obligations. The result alone does not prove that Cat
is Segal, Rezk or simplicial.
