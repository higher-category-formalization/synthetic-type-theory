# The space of objects and the equivalence core

For a complete Segal space `X`, [Comparison](CoreComparison/Comparison.lean)
constructs a map

```text
X₀ ⟶ equivalenceCore (rowZero.obj X).
```

Here `X₀` is the vertical simplicial set at horizontal degree zero.
The other zero, in `rowZero`, picks out the horizontal quasicategory.
In `RSTT.FlatComparison`, `comparison_weak` proves that this map is a
geometric weak equivalence. For each map of complete Segal spaces,
`natural` supplies a simplicial homotopy between the two composites.
No higher compatibilities for this choice of homotopies are claimed.

1. [Lift](CoreComparison/Lift.lean) uses matching maps of complete
   Segal spaces to extend a map of zero rows. [Paths](CoreComparison/Paths.lean)
   supplies homotopies for lifts agreeing on that row.
2. The lift to the coherent nerve of the zero row is a weak equivalence
   at each horizontal degree. Lifting the inverse row isomorphism and
   applying uniqueness to each composite proves this directly.
3. [Nerve](CoreComparison/Nerve.lean) compares the object space of this
   nerve with the one built from the equivalence core. The latter is
   Kan, so the object projection gives the required weak equivalence.
4. [Counit](CoreComparison/Counit.lean) takes a map from a groupoidal
   complete Segal space which is a weak equivalence on objects. Its
   actual zero row factors through the target core by a weak equivalence.
5. [Resolved](CoreComparison/Resolved.lean) applies this test to
   [ReedyModal](../ReedyModal/README.md). Given an absolute fibrant
   flat replacement, `ResolvedCore.exists_counit` produces the counit
   and the factorization. By `ResolvedCore.induced` **every** extension
   of the presheaf counit along this replacement has the same property.
   The triangle with the core inclusion commutes as an equality of maps.

## Reproduction and attribution

Run `lake build` and `lake env lean -j1 Checks.lean` here.
The audit checks the entire namespace, including private declarations.
The matching and extension arguments in Lift and Paths adapt parts of
HCFP's [RealizedRowZeroCounit](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/CompleteSegalSpaces/RealizedRowZeroCounit.lean)
and [RowZeroLocalEquivalence](https://github.com/higher-category-formalization/lean-formalizations/blob/add9228c0df77a23adcc9653d123929c556bdde1/LeanFormalizations/CompleteSegalSpaces/RowZeroLocalEquivalence.lean).
See the [upstream MIT license](LICENSE-lean-formalizations).
