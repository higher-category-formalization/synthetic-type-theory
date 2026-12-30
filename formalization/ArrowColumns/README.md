# Fixed-source paths as the HCFP arrow object

Run `lake build` and `lake env lean Checks.lean` here. This package uses
the dependency pins of `formalization/ReedyModel`. It works over arbitrary
bisimplicial sets in the repository's `Transfer.Double` presentation.

## Interface

`ArrowColumns.Presentation a f i` specifies a representing object A for
paths in X with fixed source a. For each parameter object W in the same
universe, a map W → A corresponds to a map W × Line → X whose source is a.
The data include naturality in W, agreement of target evaluation with f,
and the assertion that i represents the constant path at a. The line and
its two endpoints are exactly `Pasting.Line`, `Pasting.start` and
`Pasting.finish` from the interpretation of the synthetic spine.

For such a presentation P the three outputs are

- `P.iso`, an isomorphism from `obj A` to the HCFP
  `YonedaArrowComparison.arrows (obj X) (vertex a)`.
- `P.over_base`, the equality of its composite with HCFP target
  evaluation and `Transfer.Reedy.map f`.
- `P.identity`, the equality of the image of `point i` with HCFP's
  `constantArrowPoint`.

The input `point a` uses the unique map from HCFP's vertex object to
the interpreted terminal double followed by the image of a. Applying
`vertexMapEquiv` gives `vertex a`.

## Verification and scope

A lifted rectangular representable tests bidegree (m,n) without changing
the universe of generalized inputs. `cylinder` identifies paths on it
with maps Δ[1] × Δ[m] into the nth horizontal column. In the inverse
direction the vertical index acts by restriction. The proof checks that
the endpoints become the two ordinary simplicial endpoints and that the
fixed-source equations are equivalent. Horizontal maps precompose the
test simplex and vertical maps act on the pointed column. Both actions
are used to assemble the bisimplicial isomorphism.

The comparison requires neither Segal conditions nor fibrancy. Its
input is a representability statement for generalized paths. The
application to a chosen semantic construction must supply that statement.
The HCFP comparison to join representables and any assertion of a
Yoneda equivalence are separate steps. The checks audit declaration
axioms and selected proof bodies, including the HCFP cylinder and target
lemmas and the naturality, target and unit inputs.
