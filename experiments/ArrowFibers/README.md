# The action on a pair of short edges

Let I be any small type, l and r two points, A and B small families
on I, and α a dependent map from A to B. Let P and Q be arbitrary
families on their section types, and let h transform P(v) into
Q(αv). Suppose the induced map on the total spaces of P and Q is
invertible, and so is α(r). Then the following map is invertible.

    ((v,(g,e)),p) ↦ ((αv,(α(r) ∘ g,ap α(r) e)),h v p)

Here g runs through I → A(r), e through v(r) = g(l), and p through
P(v). [ArrowLines](../../formalization/FlatParameters/FlatParameters/ArrowLines.lean)
checks this literal function. In particular e can be a nontrivial path,
and the argument requires no proof that P or Q is propositional.

## Review

1. In `Arrow.apTyped`, invertibility of α(r) implies that of its path
   action. Use contraction of the fibers in the identity system
   argument. The resulting encoding has reversed orientation.
   Reverse the input path and compare the encoding to ap by J.
2. `Arrow.outTyped` combines this action with postcomposition on
   arrows. `Arrow.combinedTyped` uses a dependent sum of equivalences
   followed by a change of base along an equivalence.
3. `Arrow.flipTyped` swaps the two displayed values over v. Both
   inverse laws follow by pair elimination. `Arrow.decoratedTyped`
   uses this swap to put the label next to v before applying the
   preceding change of base, and swaps the two values back afterward.

The pilot checked the computed map and tracked 3,073 declarations,
including proof bodies. It used neither gluing nor the universe codes.
For Lemma 34 one still has to specialize P and Q to locality and
compare the actions on marked triangles and short pairs.

After `lake build FlatParameters.ArrowLines` in formalization/FlatParameters
run `lake env lean -j1 ../../experiments/ArrowFibers/Examples.lean`.
