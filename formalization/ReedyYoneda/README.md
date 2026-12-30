# Covariant Yoneda by proof transfer

Use `import ReedyYoneda`. The public API accepts the HCFP definitions
at the versions in the Lake manifest. All diagrams can live in Type u.

```lean
import ReedyYoneda
open CategoryTheory LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.Quasicategories
open RSTT.Simplicial.Split.External

example {E X : BisimplicialSet} {p : E ⟶ X}
    (hx : IsCompleteSegalSpaceSpec X)
    (hp : IsReedyLeftFibration p) (a : Vertex X) :
    IsIso (toKanHomotopyCategory.map (covariantYonedaEvaluation p a)) :=
  Native.yoneda hx hp a
```

`Native.yonedaWeak` gives the geometric weak equivalence of that map
of simplicial sets. `Native.arrow` and `Native.arrowWeak` give the same
conclusions for `YonedaArrowComparison.arrowEvaluation` for any Reedy
fibrant X. No preselected semantic witness of covariance, external
inverse or comparison certificate is an argument.

## Stage review

1. YonedaGeometry reads the application to the identity at every
   parameter and proves that this particular map is a levelwise weak
   equivalence. Its proof uses the direct internal argument.
2. ArrowColumns identifies the fixed-source context with HCFP's column
   model, preserving its target and constant arrow. VerticalSlice
   compares section parameters with the vertical mapping space and
   transports point evaluation through this isomorphism.
3. The HCFP join-to-arrow comparison supplies the last step, using the
   complete Segal space hypothesis. The codomain is the same strict
   vertex fiber. The result is invertibility after Kan localization.
   It makes no assertion of a strict inverse of simplicial maps.

The presentation lemma in `Native` uses functor extensionality twice.
This lets the public theorem quantify over HCFP bisimplicial sets without
an extra chosen presentation. Run `lake build` and `lake env lean Checks.lean`
for the build and dependency audit.
