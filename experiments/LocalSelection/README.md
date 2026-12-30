# What must be compared in Lemma 31

[Client](Examples.lean) for [FlatParameters](../../formalization/FlatParameters/).
Run `lake env lean -j1 ../../experiments/LocalSelection/Examples.lean`
from the latter directory.

For an arbitrary map p from sections S to a type B, let T be a
type of triangles with a map to Σ(f,g:S). p f = p g. The edge test
L(f) asserts that every fiber at (f,g,q) is contractible. The proof
of `localProofTyped` uses contractibility of the space of contractions
when inhabited and the derived dependent function extensionality twice.

For fixed x in B use

* D(x) = Σ(f:S). (p f = x) × L(f),
* E(x) = Σ(f:S). p f = x,
* e the projection D(x) → E(x).

The first experiment erased the label by applying e to a path. The
reverse direction needs to reattach the label at the other endpoint.
Path induction in E(x), proof irrelevance of L(f), and the two
repacking paths do this. Thus uniqueness at every input is equivalent
as a logical condition to comparing e(u) and e(v) in E(x). A path in
S alone would miss the equation on the path at the starting vertex.

The second experiment substitutes the actual curried dependent
triangle, its two restrictions and the path induced by order
uniqueness. The resulting proof works in the open context A : I → U₀.
Finally mixed-level extensionality gives uniqueness of the dependent
function choosing lifts over **all** lines, conditional on a single
dependent comparison. The converse about uniqueness at each input
is only claimed for the first test. A unique choice function would
not give an extension of arbitrary prescribed local values.

The remaining geometric problem in 31 is to produce these paths
from iso-innerness. No composition hypothesis is present. The result
does not establish existence of a coherent choice or promotion in 26.
