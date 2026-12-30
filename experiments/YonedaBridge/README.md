# Comparing two realizations of covariant Yoneda

This experiment compares mapping spaces for a fixed pair of objects. Let
`X` be a complete Segal space and let `Q = rowZero.obj X`. For vertices
`a, b`, write `r_a` for HCFP's join presentation of the representable
left fibration. The order matters. A map from `r_a` to `r_b` evaluates
to an arrow from **b to a**.

The general comparison in `YonedaBridge.Axes` now lives in
[RezkAxes](../../formalization/RezkAxes/README.md). The local
`YonedaAxes` library builds that source directly. The experiment
keeps the same import path and package dependencies.

## The common fiber

`Pair.M a b` is the bisimplicial pullback of `r_b → X` along `a`.
The point map used here is the projection of the specified identity in
`r_a`. It gives both of the required endpoints strictly.
Already for a Segal space, this pullback is a Reedy left fibration over a
point. Its two axes give a span of comparisons with a common target.

```text
orderedMappingSpace X b a  ───► diag M ◄───  leftMappingSpace Q b a
                ▲                                      ▲
                │                                      │
      vertical maps over X                  sections over Q
         from r_a to r_b                  from Q_(a/) to Q_(b/)
```

* `Pair.verticalFiber` and `Representable.compare` identify the zero
  column with the ordered mapping space. `Pair.leftFiber` identifies
  the zero row with the actual left mapping simplicial set.
* The maps into the diagonal are geometric weak equivalences. In one
  direction the augmentation from the constant object is a levelwise
  weak equivalence by first-vertex lifting. In the other direction the
  same argument applies to the transpose using Reedy fibrancy.
  `Axes.vertical_natural` and `Axes.horizontal_natural` hold for arbitrary
  bisimplicial maps.
* For a complete Segal space both evaluations have lifting against all
  monomorphisms. The first uses the transferred synthetic theorem via
  `Representable.trivial`. The second uses HCFP's independent theorem
  for representable left fibrations over a quasicategory. `Pair.evaluates`
  identifies the two evaluations after Kan localization.
* For every actual map of representables over `X`, `Pair.pointwise`
  checks that the two composites to the diagonal agree strictly for
  the induced points. The horizontal point is obtained by literally
  restricting the given map to row zero. `Pair.restricts` deduces
  compatibility of the section comparison with that restriction.
  `Pair.strictMap_point` and `Pair.restrict_all` show this covers every
  vertex of the vertical mapping simplicial set.

## The printed embedding

For the covariant convention the input of HCFP's
`printedYonedaEmbedding` is `Q.op`. Its presheaves are indexed by
`(Q.op).op`. The embedding also raises the universe. Write `O` for
opposite followed by this universe lift. HCFP uses **right** mapping
spaces. `align` is an isomorphism of simplicial sets

```text
O (leftMappingSpace Q b a) ≅ rightMappingSpace (ULift (Q.op)) aᵒᵖ bᵒᵖ .
```

This uses duality, preservation of pullbacks by universe lift, comparison
of the lifted overcategory projections and the two presentations of
right mapping spaces. The opposite on the simplices is essential.

`Pair.input` combines this isomorphism with the two maps into the
diagonal. `Pair.output` identifies the two collections of transformations
by evaluation. On the HCFP side it uses the comparison to sections of
the strict representable, evaluation at its identity, and the original
comparison through the enriched cylinder. `Pair.atIdentity` gives the
formula. The resulting square in the Kan homotopy category is
`Pair.embedding`.

```text
O (orderedMappingSpace X b a)  ── input ─►  Map(ULift (Q.op), aᵒᵖ, bᵒᵖ)
             │                                        │
   inverse evaluation                     rightMappingSpaceMap
             │                           (printedYonedaEmbedding Q.op)
             ▼                                        ▼
O (vertical maps r_a → r_b)   ── output ─►  Map(presheaves, y(aᵒᵖ), y(bᵒᵖ))
```

The right arrow is the **actual induced map**. `Pair.anySection`
permits every strict section of evaluation on the left, and
`Pair.normalized` applies it to the previously constructed section
that preserves the chosen identity. The compatibility uses HCFP's
`printedYonedaRightMappingToSections_value_comparison`. Invertibility
of the enriched value comparison uses HCFP's proof of full faithfulness.

## Direct variance via the strict representables

`Pair.strictEmbedding` gives another square, now applying only
`SSet.uliftFunctor` to the CSS side. `Strict.original` identifies the
lifted left mapping space with the actual fiber of HCFP's larger strict
point undercategory. The two occurrences of opposite cancel by the
double-opposite isomorphism. The strict point undercategory lives over
the lifted double opposite of the original zero row. This base is
canonically isomorphic to the lifted zero row.

```text
lifted CSS edges ─── largeFiber ───► strict fiber ── source ─► Map(aᵒᵖ, bᵒᵖ)
        │                                ▲                         │
   any section                  strict evaluation            printed map
        ▼                                │                         ▼
lifted CSS maps ── largeSections ──► strict sections ─ target ► Map(y aᵒᵖ, y bᵒᵖ)
```

* The left square uses the transferred evaluation, the geometric fiber
  comparison and the inverse of strict identity evaluation.
* `Strict.square` compares strict sections with the printed induced map.
  Here the comparison out of strict sections uses the actual map from
  the strict representable to the pullback of the classifier and HCFP's
  comparison from presheaf maps to classifier sections. Commutativity
  uses the strict equality of the two ways to evaluate a section,
  `printedYonedaStrictSectionEvaluation_comparison`.
* In particular, the comparison **out of strict sections** does not use a
  chosen inverse to synthetic evaluation. The identification **into strict
  sections** still passes through evaluation.

## Scope

The comparison of outputs is constructed through identity evaluation.
The zero-row calculation provides an independent check on strict maps of
representables. Naturality of the axes alone does not identify arbitrary
parameterized families under straightening. An independent comparison
on all such families, coherent variation in both endpoints, and a
natural equivalence between two separately constructed infinity-functors
remain open here. The printed embedding already exists in HCFP. Nothing
in this experiment requires a new internal universe rule.

Run `lake build` and `lake env lean -j2 Checks.lean` from this directory.
The checks inspect package declarations for axioms beyond `propext`,
`Classical.choice` and `Quot.sound`. They also trace proof bodies to
the transferred Yoneda theorem and the HCFP comparison statements.
