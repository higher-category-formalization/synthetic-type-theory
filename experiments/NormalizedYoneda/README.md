# Normalization of Yoneda evaluation

This pilot uses the same HCFP revisions as NaturalYoneda. The notation is
contravariant. Replacing A by its opposite recovers the covariant form.

## Stage 1. A recognition criterion

The map tested is a map into the **strict** value fiber of G at x.
A point in the source row and a lift of the entire right mapping prism
give its transport data. A path in the fiber at the source suffices to
identify the initial value with the image of the literal identity.
The proof prefixes that path to the transport using the inner horn in a
degenerate base triangle. Uniqueness of the two lifts gives a homotopy to
the GrothPoint action computed from the strict identity. This verifies a
condition on a specified comparison. It does not pick that comparison.

## Review

Choosing unrelated paths for each pair of objects cannot supply coherent
naturality. An arbitrary witness of NaturalYoneda.naturalEvaluation can
have a nontrivial central twist. The next stage reads a single section on
the entire twisted arrow object as an edge of diagrams and uses that edge
to change the source coherently.

## Stage 2. Change the comparison on the whole twisted arrow category

Given a diagram `J : K → C`, let `T` be the pullback of the right twisted
arrow fibration of `C` along `J × id`. The universal map into `T` comes
from `Tw(J)` over `K × Cᵒᵖ`. The theorem `adjust` extends every map
from `Tw(K)` to `T` over this base to an endomorphism of `T`, up to
homotopy over the base. It uses the HCFP comparison of transformations
with the end. A natural endomorphism read from the section acts on the
source of all arrows at once. The comparison on the universal map is
proved by filling two lifts with common endpoint. The theorem `extend`
then works for any family equivalent to `T` over the product.

Take `K` to be the universe lift of `A` and `J` to be the printed
Yoneda embedding. For the target take the pullback of the opposite
of the pointed spaces projection by evaluation in the right
orientation. The comparison before correction uses HCFP's hom
classifier and presheaf restriction theorem, with explicit changes of
orientation and universe. It can be chosen without specifying either
vertex. The element on `Tw(A)` comes from the cone of HCFP's classifier.
Computing its mixed map on a degenerate edge is the step that links
this cone to the literal identity in the enriched model.

## Review

Existence of a coherent correction still leaves the issue of invertibility.
The extension argument allows arbitrary sections. A zero endomorphism
in a pointed example need not be invertible. The last stage has to use
the actual identity section, both to compute the map on right mapping
spaces and to show the corrected family map is an equivalence.

## Stage 3. Identify the evaluation and detect the equivalence

Write `m : T → D` for any comparison sending the identity to the
marked point, up to a path in the value fiber. For a fixed vertex x let
`U` be the fixed-source arrow object of the representable Jx. A row test
is a map `b : U → Tₓ` obtained by lifting the tautological prism at the
identity. These tests exist. The composite `b ≫ mₓ` lifts the same prism
as evaluation at the literal identity, after prefixing the normalizing
path. Hence the induced map on the entire right mapping space is
homotopic to the strict evaluation. This proves `atIdentity` and gives
the first weak equivalence used by `row_weak`.

To prove that `mₓ` itself is a weak equivalence, it remains to detect
the size of the row seen by `b`. For this proof only, choose an arbitrary
equivalence `m₀` before correction. Take the marked point back along its
inverse, obtaining an endomorphism in the twisted family. A repeated
source degeneracy gives a path from the identity to it in the opposite
orientation while the first coordinate stays fixed. The second
coordinate supplies a point k of U over Jx. Uniqueness of transport
compares the value of b at k with the chosen endomorphism. Lifting the
tautological prism now at k gives an endomorphism w of U. The composite
`w ≫ b ≫ (m₀)ₓ` evaluates at the literal identity, again up to homotopy,
so `w ≫ b` is a weak equivalence on every vertex fiber. Two-out-of-six
applied to `w ≫ b` and `b ≫ mₓ` proves that b and then `mₓ` are weak
equivalences on those fibers. The detection theorem for right fibrations
gives a homotopy inverse over the entire product.

## Review

The normalized family map precedes all row tests and is natural in both
arguments in the sense of straightening. Its comparison with explicit
evaluation holds for every row test and is a simplicial homotopy of maps
in the strict fiber. This leaves the pointwise testing homotopies free to
vary with the tests. No choice of a coherent *family of such testing
homotopies*, uniqueness of a normalization, or strict equality of all
comparison maps is asserted. The proof concerns HCFP's printed embedding.
It uses the previously transferred evaluation theorem for the weak
equivalence on right mapping spaces and HCFP's theorems for transport,
the end and the underlying unnormalized classification.

## A family of transformations

[Examples](Examples.lean) chooses the comparison once, before the
change of base. It chooses one row at x before introducing the
presheaf G. For any simplicial parameter K it precomposes the comparison
homotopy by the K-family, then projects from the strict fiber. The
endpoint formula `GrothPoint.family` identifies the other end with the
terminal value of the prism based at the actual identity of x.

Run from [NormalizedYoneda](../../formalization/NormalizedYoneda/).

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/NormalizedYoneda/Examples.lean
```
