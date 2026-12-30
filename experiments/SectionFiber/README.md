# From dependent sections to the tiny comparison

The [clients](Examples.lean) work in an arbitrary environment. From
[FlatParameters](../../formalization/FlatParameters/) run

```sh
lake build
lake env lean -j1 Checks.lean
lake env lean -j1 ../../experiments/SectionFiber/Examples.lean
```

## Review of the proof

1. For f from A to B and g from X to B the ordinary sections
   Π x, fiber f (g x) map to pairs (s, homotopy from f ∘ s to g).
   Gathering and reassembling fields uses dependent function
   extensionality, splitting and typed η. The reassembly needs
   transport in the second field over the first η path.
2. The fiber of postcomposition over g maps to the same type by
   applying the chosen path-to-homotopy map. Its proof of
   invertibility uses [path recognition](../DependentSections/).
   Combining these two equivalences gives `Transpose.atParametersTyped`.
   Checking one fully expanded script consumed excessive memory.
   Factoring through an arbitrary map into a function space lets the
   kernel verify the comparison before specializing to postcomposition.
3. Apply this on both sides of the
   [tiny square](../FiberComparison/). `Transpose.liftedTyped`
   compares sections of the two pullbacks for any map into an interval
   power. For a displayed family, evaluate the projection fiber using
   transport and its inverse. `Transpose.intervalSections` now has
   exactly the name h followed by each interval map on its right.
4. Iterate on curried powers with zero-cubes identified with elements.
   `comparisonTermTyped` specializes a single open derivation over
   four flat parameters. `sub_comparison` is an equation on the entire
   proof under arbitrary simultaneous substitution.
5. A predicate on the interval power of a universe can take values
   one level below its parameter. The projection, weak funext and
   function extensionality scripts separate the two levels, including
   the motive of J for transport. `Mixed.termTyped` and `Mixed.sub_term`
   treat positive dimensions with the innermost transpose at these
   levels. The client sets Y to the actual universe of small types.
   The resulting predicate takes values one level higher. No resizing
   principle is invoked.

All dimensions here are indexed externally by natural numbers.
These are object-theoretic terms for each n. Propositionality of
the transposed predicate is a [separate argument](../PropositionTest/).
The classification of names by sections of these families and the
category laws for the resulting universe require further proofs.
