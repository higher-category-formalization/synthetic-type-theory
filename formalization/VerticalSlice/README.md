# Vertical section spaces and evaluation

This experiment transports a weak equivalence of split section objects
to the actual vertical slice mapping space of HCFP. All diagrams live in
one arbitrary Lean universe. The namespace is
`RSTT.Simplicial.Split.VerticalSlice`.

## Data supplied by the model

Take diagrams `p : E → X`, `f : A → X`, a point `i : 1 → A`, and an
object `S` representing sections of `p` over `f`. The comparison takes
three pieces of data.

* For every double diagram `W`, maps `W → S` correspond bijectively to
  sections of `p` over `W × A → A → X`. This correspondence respects
  reindexing along every `U → W`.
* Evaluation `ev : S → Sec.context p (f ∘ i)` has the prescribed value on
  each such family, as an equality of maps into `E` over the point.
* `Levelwise ev` supplies a weak equivalence in each horizontal degree.
  The final step only uses degree zero.

No particular split construction of `S` is assumed. The comparison
itself requires neither fibrancy of `p` nor a Segal hypothesis on `X`.
These can matter when proving the input weak equivalence.

## The comparison

1. `Parameter` relates HCFP evaluation at a point to restricting the
   family on `A × verticalParameter K` for every simplicial set `K`.
   Naturality in `K` uses HCFP's `ReedySliceRestriction.family_precomp`.
2. `Represent` switches the two product conventions and combines
   `verticalParameterHomEquiv`, the given family correspondence, and
   `verticalSliceMappingSpaceHomEquiv`. Naturality yields the isomorphism
   `sections` from horizontal degree zero of `S` to
   `verticalSliceMappingSpace (map p) (map f)`.
3. `Evaluation` identifies the degree-zero value object with the strict
   pullback along `verticalPoint (vertex i ≫ map f)`. The chosen HCFP
   vertex is the composite of the unique map from `vertexObject` to
   the split terminal diagram with `map i`. The equality `square`
   identifies the two evaluations before localization. Consequently
   `transfer` proves invertibility of HCFP's `verticalSlicePointEvaluation`
   in the Kan homotopy category.
4. `Transport` proves that HCFP restriction along a source isomorphism
   acts invertibly on vertical sections. The inverse on simplicial
   families precomposes with the inverse source map. The theorem
   `transfer_iso` transports the result to any isomorphic source
   respecting the map to `X` and the chosen point. It makes the change
   of strict fiber explicit.

This step does not construct the source isomorphism for a particular
representable. For a fixed-source arrow object one still has to match
its projection and constant arrow. Comparison with the join presentation
then has the independent hypotheses of HCFP's
`YonedaArrowComparison.isIso_covariantYonedaEvaluation_iff_arrowEvaluation`.

## Verification

Run `lake build` and `lake env lean -j2 Checks.lean` from this directory.
The package uses the repository's `ReedyModel` and the same pinned
HCFP and Mathlib dependencies. The audit checks every local declaration
for axioms outside `propext`, `Classical.choice` and `Quot.sound`. It
also checks that the final theorem uses both HCFP family equivalences,
the evaluation map, and HCFP's restriction compatibility.
