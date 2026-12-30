# Restricting classification to prescribed endpoints

## Review 1. Directed interval

The pilot constructs the proof of invertibility for ♭(map X ∘ project Cat)
from invertibility of ♭(map X). The order matters because motion in the
interval is part of the given classifier. The first factor uses the
explicit projection to the interval with inverse evaluation at the center.
A flat elimination proves the pointwise equation with the composite of
the flat maps, followed by function extensionality and transport.

## Review 2. Pair of constants

Evaluation of an arrow gives two codes. Applying the constant diagram
functor to each code gives a pair of X-indexed names. The action on pairs
was verified by reduction of the product equivalence on free variables
and substitution of the actual equivalence. Projection to the interval
and restriction to each horizontal axis compute both endpoint names.
These computations give the commutative triangle used on fibers.

## Review 3. Homotopy fibers

The source is the fiber over (A, B) of evaluation at the two endpoints.
Postcomposition with the pair of constants gives the fiber over the two
constant diagrams. The specified flat equivalence then identifies this
fiber under ♭ with the fiber under ♭ of the classifier's marked target.
Both fibers retain their path components. The hypothesis on ♭(map X)
is explicit. No locality of Hom, removal of ♭, or interpretation in an
external category is used here.

Each module passed the open-syntax pilot before promotion to
`FlatParameters`. Run `lake env lean -j1 ../../experiments/Diagram38Projection/Examples.lean`
from that package after building `FlatParameters.Diagram38Hom`.
