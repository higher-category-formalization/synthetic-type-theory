# The direct argument for Corollary 38

The goal is Hom(A,B) ≃ ♭(A → B) for flat names of categories.
[NamedArrows](../NamedArrows/) supplies the comparison with a box on
both sides. [Directed38](../Directed38/) shows how to remove the source
box using A5 if the hom type is interval-null. Its Segal route would
put Lemma 41 before Corollary 38. The following argument uses the
parameterized cylinder equivalence already proved in §5.1.

## Testing on a single base

Let r be [the map](../../formalization/FlatParameters/FlatParameters/Edge38.lean)
from Catᴵ to the type of triples (S,T,f) of two small types and a
function S → T. It decodes the endpoints and transports along the
given edge using the universal lifts. For a map r : E → D put

    P = Σ y : D, fiber r y × fiber r y
    g = fst : P → D.

The [pair test](../../formalization/FlatParameters/FlatParameters/Edge38Pairs.lean)
uses the two tautological sections of the pointwise fibers over g.
If ♭(fiber (post r) g) is a proposition, so is the boxed type of these
sections, by the equivalence between sections and a fiber of
postcomposition. Both sections are flat in this construction. Apply
the counit to their equality, then evaluate at (y,u,v). The resulting
path u = v includes the identifications in the fiber. Thus r is an
embedding. This argument needs no reflection of arbitrary identity
types through a flat counit.

## Applying the test

For any flat parameter X in U₁ the [cylinder calculation](../Edge38Line/)
compares postcomposition by r with the composition of uncurrying,
the cylinder readout and forgetting the labels. The two names and
the proof of preservation are jointly propositional.
[Edge38.classified](../../formalization/FlatParameters/FlatParameters/Edge38Mono.lean)
uses the two commuting triangles to compare the boxed fibers. At
X = P and g = fst this proves exactly the premise of the pair test.

## Fixed endpoints

[Fiber38](../Fiber38/) keeps both endpoint paths when it restricts
the embedding to Hom. [Preserved38](../Preserved38/) proves that the
function images of a line in Hom agree at its ends. The argument uses
the preservation witness on the universal cylinder restricted to that
line, together with the Segal and Rezk tests on the decoded fibers.
Reflect the equality through the embedding and use the interval meet
to compare each point to the initial point. A5 now applies.
[Corollary38](../../formalization/FlatParameters/FlatParameters/Corollary38.lean)
composes the inverse of the counit with the existing equivalence.

[Examples.lean](Examples.lean) checks the literal type with the joint
endpoint fiber and audits the proof and type dependencies. It excludes
the conditional Segal route, the triangle argument and external models.

Run from formalization/FlatParameters

    lake build FlatParameters.Corollary38 FlatParameters.Directed38 FlatParameters.Glue39
    lake env lean ../../experiments/Edge38/Examples.lean
