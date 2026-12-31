# Locality of fixed-endpoint hom types

## Review 1. Mixed universe extension

For a small domain and a large family, first contract the space of
based homotopies with the existing mixed dependent function extensionality.
Then recognize paths using the actual map that sends reflexivity to
pointwise reflexivity. The mixed homotopy induction principle gives
extension of paths along a restriction equivalence with explicit boundary
computations. The small-domain small-codomain branch reuses Relative.
These stages passed the pilot independently.

## Review 2. Small codes on the horn

The mixed proof takes small codes with a decoding retraction for the
identity types of the ambient type. Only the extension over the
truncated disjunction uses these small codes. The checker verifies the
corner condition after applying the encoding function, and the original
endpoint paths after applying the decoder. This avoids invoking any
mixed-level disjunction eliminator. For small ambient types the codes
can be the identity types themselves.

## Review 3. Endpoint comparison

For a line q of arrows with fixed source and target, compare its first
and last rows to the diagonal. Each comparison is an extension from
the horn. The value at the corner is the difference of a path with
itself. Path induction identifies this difference with reflexivity.
The diagonal retains the original source path of the first row and
target path of the last row. Comparing the endpoint witnesses and
applying dependent pair elimination gives q(0) = q(1) in the full hom
type. The saved explicit nondependent application in HomTriangles
passed, as did HomCrossing and HomSquare. The integrated target
`FlatParameters.HomSquare` passed a Lake build.

## Review 4. Actual interval and joint endpoints

HomEnds specializes the square calculation in an arbitrary open
context. In HomNullity, use j ↦ q(j ∧ i) and both meet laws to obtain
q(0) = q(i). Function extensionality and evaluation at zero give an
inverse to the constant map. HomLocality transfers the endpoint
comparison along the equivalence with a single path of endpoint
pairs. The new modules passed the pilot and the integrated build.

The theorem for U₀ only takes the Segal witness and typed endpoint
data. For U₁ it also takes the path codes of Review 2. The Cat
application in Examples checks the exact endpoint fiber used in the
diagram comparison with explicit hypotheses for both Segal and
small path codes. No detection principle is used for locality.

Run from `formalization/FlatParameters`.

```sh
lake build FlatParameters.HomLocality FlatParameters.Diagram38Separate
lake env lean ../../experiments/HomLocality/Examples.lean
```
