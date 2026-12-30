# Lifts on ordinary nerves

Import `LiftsComparison` and open `RSTT.Simplicial.Families.LiftComparison`.
The package joins [Lifts](../Lifts) and [NerveYoneda](../NerveYoneda).

## Stage 1 · From a display inverse to an ordinary lifting rule

`criterion` proves that a functor P has discrete opfibration data exactly
when its nerve has an inverse to the dependent extension display along the
initial face of the actual Foundation interval. The constructions
`onNerve` and `fromNerve` use (A.29) as the intermediate map, with both
round trips checked. `wall` gives its rectangle lifting test.

The forward direction uses parameterized lifts in the total and base
universes. Just two instances suffice for the universal input and the
uniqueness check. `starts` obtains lifts for arbitrary parameters from the
resulting inverse. The reverse direction specializes to points. This is a
strict result on nerves. The characterization of general left fibrations
also uses the Reedy hypotheses of Appendix A.27.

## Stage 2 · Computing transport at all parameters

`Elements.witness` applies the strict comparison to the display of
elements of a Set-valued functor. `Elements.segal` obtains its strict
Segal inverse. `Elements.transport` identifies the endpoint in Lifts
with the independent construction in NerveYoneda. `Elements.value`
computes it on each simplex by the functor action on the first
vertical arrow. `Elements.commute` derives the naturality equation for
a map of displays directly from preservation of the lift. No ordinary
naturality witness is required as input.

This tests the same operation for all parameters, including parameters
that vary vertically. The next step is to compare the representable
display of elements with the target projection on based arrows.

## Stage 3 · From based arrows to ordinary Yoneda

`Representable.compare` is an isomorphism of displays over the nerve.
It compares the source fiber of the internal power with the display
of elements for the ordinary Hom functor. In one direction the universal
cone gives the arrow. In the other, transport starts at the identity.
The two composites are determined at the identity by the geometric
section lemmas on the respective displays. `Representable.arrows` and
`Representable.elements` apply this comparison in any parameter W to
the fixed-boundary extension on the actual interval. `first_vertex`
identifies its first vertical arrow with the element of the coslice.

`OrdinaryYoneda.encode` and `decode` compare natural transformations
with sections over this based arrow object. The comparison identifies
evaluation and the inverse separately. In `evaluation_inverse` and
`inverse_evaluation` the ordinary laws follow by applying the inverse
laws over the based arrow object. The proof uses the geometric
contraction on the category of elements and explicit computations of
ordinary evaluation and action. It does not assume either ordinary
Yoneda inverse law.

The result connects two concrete source objects and two pairs of
operations. It is limited to the strict presheaf calculation for
Set-valued functors on ordinary nerves. The separate task of interpreting
a full derivation in the dependent type theory remains open.

Run `lake build` and `lake env lean Checks.lean`. The namespace audit allows
only `propext` and `Quot.sound`.
