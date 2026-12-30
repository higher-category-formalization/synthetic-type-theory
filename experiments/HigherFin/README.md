# Higher coefficients on finite pointed sets

Run `lake build` and `lake env lean Checks.lean` from this directory. The
Lean namespace is `RSTT.ClassifyingDiagram.Higher`. This application uses
[FinYoneda](../FinYoneda/README.md), [RezkComparison](../RezkComparison/README.md)
and the integrated [relative theorem](../../formalization/RelativeYoneda/README.md).
It stays here while the classifying diagram and completeness comparisons
are experimental.

## Coefficients

Let F be a set-valued family represented in the sense of `Names` and
let K be a Kan complex. Take the product of the classifying diagram of
the category of elements with the coherent nerve of K, then forget the
second factor and the marking. This is a Reedy left fibration.
`kan_left` uses the groupoidal case of the completeness comparison and
the initial-vertex test. Base change and composition give `leftCoefficient`.

`identify` identifies the strict fiber over c with

    const (F.el c) × (coherentNerve.obj K)₀

as a simplicial set. Here the subscript denotes the **object space**,
which retains the vertical simplicial direction. The comparison with
the zero row used in `kan_left` concerns the other direction.
`transfer` proves lifting against every monomorphism for the actual
covariant Yoneda evaluation followed by this isomorphism. The instances
`skeleton` and `allPointed` use the entire underlying set, including
the basepoint, on the skeleton and on all finite pointed sets respectively.

## A visible loop

For a small groupoid G the object space above for K = nerve G is
isomorphic to nerve G. In `chains` a string of arrows uniquely extends
to the vertical grid by taking inverses. Restriction of grids is natural
in every vertical simplex, giving `zeroIso`. Consequently `groups` gives
a trivial Kan fibration with target exactly the product with nerve G.

At each skeletal object the basepoint selects a retract of the fiber
isomorphic to the nerve of the one-object groupoid of permutations of
two letters. A section of evaluation gives a retract in the vertical
mapping space as well. The transposition and the identity remain distinct
after passing to the homotopy category, by functoriality of the retraction
and the nerve comparison. `loop` and `mappingLoop` prove the existence of
a nonidentity endomorphism in these two homotopy categories.

The loop comes from the added coefficient. Its group is fixed across
the base. The earlier underlying-set family still has discrete fibers.
This example tests transfer with higher fibers and leaves the study of
varying group actions and operadic cocartesian transport open.
