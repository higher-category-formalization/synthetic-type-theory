# Covariant Yoneda through the classifier of spaces

Run `lake build` and `lake env lean -j1 Checks.lean` here. Import
`CoherentYoneda` and open `RSTT.YonedaBridge`. The classifier and its
comparison with HCFP are in [SpaceBridge](../SpaceBridge/).

Let X be a complete Segal space, Q its zero row, U the lift from level u
to u+1, and S the HCFP quasicategory of spaces at level u+1.
The public functor `covariant X` has the following type, keeping the
double opposite in the index.

```text
U(Qᵒᵖ) ⟶ Fun(U(Qᵒᵖᵒᵖ), S)
```

Use `Slice.base` for the change between the lifted indices. For
`hx : IsCompleteSegalSpaceSpec X`, use `covariantFullyFaithful hx`.
For an object a, `Pair.allTests a hx` gives a single map from the lifted
row of the representable projection to the pullback of the pointed
projection classified by the value at a. After **every** base change,
its total-space map is a geometric weak equivalence.

## Stage 2 · one family over both variables

* [Diagram](CoherentYoneda/Diagram.lean) takes any small-space-valued
  diagram H. It classifies its entire coherent nerve pullback as a small
  Reedy left fibration. The family pulled back along `Diagram.code H`
  is isomorphic to the designated family of H. The classification
  comparison for the decoder gives `Diagram.compare H`, an equivalence
  of diagrams. Apply this once to HCFP's two-variable
  `mappingSpaceDiagram` to obtain `names` and `homFamily`.
* [Representing](CoherentYoneda/Representing.lean) matches the map from
  the strict undercategory with the actual comparison on each vertex
  fiber. Left fibrations give the assertion after arbitrary pullbacks.
  [RowSlice](CoherentYoneda/RowSlice.lean) identifies the projection of
  the lifted row with the strict projection, including variance.
* [Parameters](CoherentYoneda/Parameters.lean) restricts a single map
  over X with parameter Z to both axes. The two evaluations commute
  with the comparison through the diagonal, as equalities of maps.
  [LiftFamily](CoherentYoneda/LiftFamily.lean) extends any horizontal
  family when Z is Reedy fibrant. Take Z to be the coherent nerve of
  the whole Kan complex of strict sections. Its tautological family
  extends without choosing an inverse of evaluation. The vertical
  restriction is a geometric weak equivalence by the two evaluation
  theorems and the comparison of axes.

**Review.** The code for Hom varies coherently in both variables.
Identification with a given undercategory fixes the source and keeps
the entire target variable. The extension of transformations uses one
fixed pair and allows a bisimplicial parameter. These are three
different quantifiers. No separate global identification of the
two-variable family with a twisted-arrow projection is assumed.

## Stage 3 · maps induced by the functor

* `embedding A` curries the decoded family. `natural A` compares it to
  HCFP's `printedYonedaEmbedding A` by `AreHomotopic`, witnessed by
  a diagram parameterized by the walking isomorphism. Specialize at
  A = Qᵒᵖ. `faithful` transports HCFP's full faithfulness and `onHom`
  gives a simplicial homotopy inverse on each right mapping space.
* [Interval](CoherentYoneda/Interval.lean) and
  [Induced](CoherentYoneda/Induced.lean) compare actual induced maps
  through evaluation at the two ends of one diagram. `Interval.triangle`
  works without assuming full faithfulness.
* `Pair.transfer` identifies the inverse of the transferred §9
  evaluation with this induced map in the Kan homotopy category.
  `Pair.direct` allows any strict section of evaluation.
  `Pair.compatible` uses the family constructed by
  `Pair.existsComparison` to pass from vertical maps to horizontal
  sections. The four maps in `viaFamily` come from restriction and
  change of parameters. Its invertibility uses the transferred theorem.
  The final comparison into HCFP's presheaf mapping space still uses
  HCFP's evaluation equivalence.
* [Application](CoherentYoneda/Application.lean) specializes the
  functor and representability to the classifier of all small spaces.
  `Spaces.representable A` accepts a small Kan complex directly.

**Review.** Full faithfulness uses the existing HCFP theorem. The
independent calculation with §9 identifies what this functor does on
mapping spaces. The dependency audit checks both roles, including
exclusions on the definitions of the embedding and the parameterized
comparison. It follows RSTT declarations up to library boundaries.

The six files under `CoherentYoneda/Pair` promote the fixed-pair
arguments from [the earlier experiment](../../experiments/YonedaBridge/).
Their module paths change to avoid collisions with `YonedaBridge.Axes`
in RezkAxes. Use this package alone for the complete comparison.
