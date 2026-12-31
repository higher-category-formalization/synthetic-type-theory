# Reading a classified cylinder pointwise

For X in U₁, the cylinder is X × I. Evaluating the first projection of
`Diagram38.map` on a cylinder d at z gives an arrow record. The
[recovery proof](../../formalization/FlatParameters/FlatParameters/Edge38Recover.lean) computes both
endpoint types and the chosen transport from the single edge
j ↦ d(z,j). The comparison uses the actual coherent lifts of the
decoder, via [Edge38.read](../../formalization/FlatParameters/FlatParameters/Edge38.lean).

[Uncurrying](../../formalization/FlatParameters/FlatParameters/Edge38Uncurry.lean) is an internal
equivalence from X → Catᴵ to (X × I) → Cat. One round trip uses the
path from the pair of projections to the original pair. The other
uses typed function eta. Extensionality upgrades both comparisons.
The [forward equality](../../formalization/FlatParameters/FlatParameters/Edge38Forward.lean) uses the
same eta path to identify the projected classifier after uncurrying
with postcomposition by `Edge38.read`. It makes no claim that
uncurrying cancels by judgmental eta.

The proof of the comparison is independent of an embedding or
equivalence proof for edge reading. [Examples.lean](Examples.lean)
checks the general result and specializes to the constant cylinders
parameterized by Cat itself.

Run from formalization/FlatParameters

    lake build FlatParameters.Edge38Forward
    lake env lean ../../experiments/Edge38Line/Examples.lean
