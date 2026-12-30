# Dependent sections and function extensionality

These experiments address a missing argument in the section comparison
for LICS Lemma 10. All proofs are raw object terms checked in
[FlatParameters](../../formalization/FlatParameters/). From that package run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/DependentSections/Examples.lean
lake env lean -j1 ../../experiments/Eliminators/Counterexample.lean
```

1. The first test used an explicit two-stage split for the fiber of
   the total projection. Fix the source point and eliminate its path
   to the target. The required path at reflexivity comes from the
   given contraction of the displayed type. No choice of representatives
   for arbitrary fibers is assumed.
2. The next test transferred invertibility of postcomposition by the
   identity along the **canonical** map of Axiom 1. Even at identity
   the result of postcomposition is a lambda abstraction. Its pointwise
   path to the original function uses the typed Πη rule. A deformation
   of the identity is invertible by induction on paths.
3. For a pointwise contractible family P on A, apply this to the
   projection Σ P → A and take the fiber over the identity of A.
   A point in the fiber gives a section by evaluation and transport.
   Applying this to the graph of a section returns its η-expansion.
   This proves weak function extensionality. Apply it to the family
   of based path spaces to obtain a path between functions from a
   pointwise homotopy.
4. Direct execution with a variable universe index exhausted the
   reduction budget. The final checker instead constructs derivations
   simultaneously at **all** offsets of the universe hierarchy. It
   raises J's index too. The [tests](Examples.lean) cover the open
   interface and rejection of fixed-level constants, inaccessible
   parameters, ill-typed η and mixed-level univalence.

The checker uses Lean kernel reduction. It is partial and fuel bounded.
The use of typed Πη in the object theory is explicit. The earlier
counterexample to untyped η remains a regression test.

## Review of the second experiment

Producing a path of functions did not yet prove that the specified
evaluation map is invertible. The second experiment instead classifies
paths by a family with contractible total space. In applying this to
homotopies, assembling the fields of an arbitrary pair pointwise
η-expands the first component. The type of the second field varies
along this path. Transporting before assembly and applying typed η
at the reflexive case gives the needed comparison.
[Happly](../../formalization/FlatParameters/FlatParameters/Happly.lean)
checks the specified map and its computation. The final client checks
the latter after simultaneous substitution of all four parameters.
