# Yoneda evaluation with variable coefficients

For a small quasicategory `A`, a vertex `x` and a presheaf `F` of small
spaces, `RSTT.BiEvaluation.weak` gives a geometric weak equivalence from
the right mapping space out of the printed representable at `x` into
`F` to the strict fiber over `F(x)`. The map first restricts to the
strict slice and then evaluates at its identity.

The [comparison](NaturalYoneda/Comparison.lean) checks that the separate
implementations compute the same map of simplicial sets.

* `evaluate_eq_point` expresses the source vertex as a diagram and
  evaluates directly at the image of the identity in the classifier
  pullback. `point_weak` transfers the weak equivalence to this map.
* `unit_eq_point` identifies the unit calculation with that point
  evaluation. `coefficient_eq_point` uses the isomorphism from sections
  over a point to the strict fiber and the projection equation.

## Results and scope

| Module | What is checked |
| --- | --- |
| [BiEvaluation](NaturalYoneda/BiEvaluation.lean) | [Evaluation and the representable specialization](BiEvaluation.md) using the interpreted §8 action and the transferred §9 theorem. |
| [GrothPoint](NaturalYoneda/GrothPoint.lean) | [Evaluation at a point](GrothPoint.md) of an arbitrary source diagram, with an endpoint formula for simplicial families. |
| [GrothUnit](NaturalYoneda/GrothUnit.lean) | Comparison with the interpreted action on the identity of the strict slice, by a homotopy in the target fiber. |
| [GrothCoefficient](NaturalYoneda/GrothCoefficient.lean) | Given a parameterized triangle, acting on the evaluated first edge agrees up to homotopy with evaluating the long edge. |
| [GrothRepresentable](NaturalYoneda/GrothRepresentable.lean) | The tautological input recovers the printed section map. Postcomposition and evaluation of a triangle are compared over the strict slice. |
| [InternalCoefficient](NaturalYoneda/InternalCoefficient.lean) | [RS 9.2 for a composite](InternalCoefficient.md) in the open syntax. The evaluation square is judgmental. The inverse square uses a path and explicit weak function extensionality. |

## Corepresentation

For a small quasicategory and a fixed index, the comparison extends
over the entire presheaf category.

* [Recognition](NaturalYoneda/Recognition.lean) transports a chosen element
  along the tautological family of fixed-source arrows. Independent choices
  of lifts agree up to homotopy on each right mapping space.
* [Corepresentable](NaturalYoneda/Corepresentable.lean) uses the literal
  identity and identifies the components of the universal comparison with
  the evaluated action. The theorem `RSTT.Corepresentation.corepresentable`
  yields HTT 5.1.5.2 as a zigzag of left fibrations. This consequence of
  proof transfer is a theorem in the external simplicial geometry.

## Both variables

[BothVariables](NaturalYoneda/BothVariables.lean) gives a comparison on the
whole product. For a small quasicategory `A`, `RSTT.NaturalYoneda.naturalEvaluation`
gives one map over `Aᵒᵖ × P(A)` from the twisted arrows of the presheaf
category restricted along the classified Yoneda functor to the family of
pointed values. It is a geometric weak equivalence after pullback along
every diagram. Both families are in the original universe of the
presheaf category.

This comparison uses HCFP's `areHomotopic_presheafYonedaRestriction`.
The dependency check requires this external input. It supplies simultaneous
naturality independent of the fixed-index proof above. Identifying the
pointwise components of this specific comparison with those normalized
at the literal identity remains a separate problem. For instance,
consider ordinary presheaves on the one-object group of order two.
Acting by the nonidentity central element is a natural automorphism
of evaluation compatible with both variables. On the representable
it sends the identity to the other element. Thus an existence result
for a natural equivalence cannot by itself normalize its components.

## Density and free cocompletion

Use `J := RSTT.TwistedTransfer.yoneda A` for the transpose of the
classified twisted-arrow diagram of a small quasicategory `A`.

* [Density](NaturalYoneda/Density.lean) gives `RSTT.Density.classified`.
  For each `F : P(A)`, the actual comma cone over pairs `(a, J a → F)` is
  a colimit. The intermediate theorem `Density.of_equivalent` handles
  every fully faithful embedding naturally equivalent to the printed
  Yoneda embedding. The proof passes through its essential image,
  evaluates at each original index and uses the comparison over the
  entire presheaf category from stage 1. [Slices](NaturalYoneda/Slices.lean)
  isolates the geometric lemmas accessed through `import all` from
  HCFP at the revision in [lakefile.toml](lakefile.toml).
* [FreeCocompletion](NaturalYoneda/FreeCocompletion.lean) proves
  `RSTT.FreeCocompletion.classified`. Given a quasicategory `C` with
  small colimits, precomposition by `J` gives a categorical equivalence
  from the full quasicategory of small-colimit-preserving functors
  `P(A) → C` to `Fun(A,C)`. This is an equivalence of quasicategories,
  including the effect on transformations. The target universe and
  the chosen meaning of small are specified by
  `PresheafUniversalProperty.AdmitsSmallColimits`.

Both results are external Lean theorems. The density argument needs
neither the two-variable comparison above nor HCFP's density, printed
corepresentability or printed full-faithfulness results. Its general slice
geometry uses HCFP's dual overcategory tests. For free cocompletion the
forward implication from colimit preservation to pointwise left Kan
extension uses `Density.printed`. HCFP supplies existence of extensions,
the converse implication and the general restriction criterion. The
former two inputs bring their own full-faithfulness and corepresentability
proofs. The dependency audit distinguishes those inputs and excludes the
ready-made density and universal property conclusions throughout stage 3.

## Using the product comparison

Inside an ordinary Lean proof, `A` is a small quasicategory. A test family
`t` may be any simplicial map to the product of the lifted opposite and the
presheaf category. The following lines choose one comparison first and
then test it on that family.

```lean
obtain ⟨m, hm⟩ := RSTT.NaturalYoneda.naturalEvaluation A
have weak := hm t
```

The morphism `m` belongs to the slice category over that product.
The witness `weak` concerns the underlying map obtained by pulling back
`m` along `t`. Reusing `m` across all tests keeps their coherence.

## Verification

Run from this directory with the pinned toolchain and the same HCFP
versions as [TwistedHCFP](../../formalization/TwistedHCFP/lakefile.toml).

```sh
lake build
lake env lean Checks.lean
```

[Checks.lean](Checks.lean) audits all package declarations for axiom
dependencies. It follows the proof of `BiEvaluation.weak` through the
two transferred results and checks the exclusion list inherited from
TwistedHCFP, including HCFP's ready-made fully faithful Yoneda theorem.
HCFP supplies the actual diagrams, sections and maps used here.

On Windows, if `lake env lean` loses the package search path, the
[PowerShell check in TwistedHCFP](../TwistedHCFP/README.md#build-and-audit)
works from this directory as well.
