# Automatic preservation on the singleton

Import `FlatParameters.SingletonMap` and open
`RSTT.FlatParameters.Derivation`. The theorems are internal terms and typing
derivations in the ordinary open context Γ.

1. For constant fibers, `SingletonMap.Fiber.ready` compares the image of a
   marked section with a chosen target lift. Stationarity of both sections,
   the target lift's start path and function extensionality supply the path
   along which to transport the marking.
2. `Lines.typed` transports this result from the constant initial line to
   any line v with paths v(0) = v(j) for every j. `stationaryTyped` uses
   mixed-universe extensionality, the two inner and pointwise Rezk tests,
   and a coherent choice on the target. The source requires no lift choice.
   `automatic` accepts a contraction of the base and the two four-test tuples.
3. `SingletonMap.interval` applies this to X = Σ(A : U₀), I = A.
   `named` obtains the four tests from actual names using their decoding
   paths. `present` takes two such names and an arbitrary family map h and
   produces a term of `Diagram38.target X` whose first projection computes
   to `Diagram38.R X a b h`. The eta paths needed to recover the names of the
   record projections are explicit. No flat lock or unary cut law occurs
   in this result.

[Examples](Examples.lean) use the comparison in lift selection and in the
reverse construction of a named gluing. Those downstream steps also use
the unary cut law, with a flat lock for the latter.

The pilot modules moved to
[FlatParameters](../../formalization/FlatParameters/FlatParameters).
Recheck from the repository root with

```sh
cd formalization/FlatParameters
lake build FlatParameters.SingletonMap
lake env lean -j1 ../../experiments/SingletonPreservation/Checks.lean
lake env lean -j1 ../../experiments/SingletonPreservation/Examples.lean
```
