# Mapping spaces of representable left fibrations

Run `lake build` and `lake env lean Checks.lean`. Import
`RepresentableYoneda` and open `RSTT.Simplicial.Split.Representable`.
All arrows here belong to HCFP's actual slice mapping spaces. With
`r a` denoting the join projection from the undercategory at a,
the convention is

    maps a b = Map_X(r a, r b)
    edges a b = orderedMappingSpace X b a

## Stage 2 review

1. `compare` identifies the evaluation fiber with the ordered matching
   fiber as simplicial sets, with the edge coordinate `compare_edge`.
   `Representable.trivial a b hx` proves all-mono lifting for the composite
   evaluation when X is a complete Segal space. The comparison itself is
   independent of fibrancy.
2. `seq` composes families over the same parameter. The forward §9.2
   square `natural` commutes strictly for maps over X, even before imposing
   left fibrancy. `inverseSquare` compares any two chosen sections over the
   same evaluation by a coherent homotopy. It only needs left fibrancy of
   the target coefficient. `inverse` preserves the chosen identities exactly.
3. `precomposition` compares composition of lifts with the lift of the
   composite, over its evaluated edge. `compose_triangle` verifies that
   the selected composite really occurs as the middle face of an X-triangle
   for arbitrary vertical parameters. Its proof repeats the source and applies
   a family of transformations to this degeneracy. No equation of chosen
   simplicial composites or global coherent system of lifts is assumed.
4. `Left X` has all Reedy left fibrations as objects and components of the
   HCFP vertical slice mapping spaces as homs. `Obj hx` uses vertices and
   components of ordered mapping spaces. It inherits composition through
   evaluation. `component_comp`, `component_id` and `identity_edge`
   identify these operations geometrically. `embedding` is a contravariant
   functor to `Left X`, and `fullyFaithful` supplies its inverse on homs.
   This construction models the homotopy category. A functor comparing it
   to the independently defined homotopy category of the zero row remains
   to be built.
5. `rowIso`, `row_proj` and `row_unit` identify the zero row of the
   representable with the join object, projection and identity used in
   HCFP's quasicategorical `representableLeftMapEvaluation`. Identifying
   the two enriched section spaces needs a further comparison.

The proof uses the synthetic Yoneda weak equivalence, separately from
the geometric mapping-space comparison. Straightening, a coherent
∞-functor into a functor ∞-category and its comparison with the printed
HCFP embedding are outside this result.
