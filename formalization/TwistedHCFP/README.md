# Yoneda from the twisted-arrow family

Use `import TwistedHCFP`. The declarations are in `RSTT.TwistedTransfer`.
A proof of full faithfulness needs only the quasicategory instance.

```lean
import TwistedHCFP

open HigherToposTheory RSTT.TwistedTransfer

example (A : SSet) [A.Quasicategory] :
    SimplicialMap.IsFullyFaithful (yoneda A) :=
  fullyFaithful A
```

For the covariant convention take A = Qᵒᵖ, where Q is the zero row of a
complete Segal space X. The universe lift and double opposite are explicit
in the type of `covariant X`. The functor has domain the lift of Qᵒᵖ. It
sends a to the diagram of maps out of a.

## Where to enter the proof

* [Classification](TwistedHCFP/Classification.lean) uses HCFP's classification
  of the twisted projection. [Geometry](TwistedHCFP/Geometry.lean) identifies
  the row of the horizontal subdivision, its classified family and its
  restriction at a vertex. Each comparison `Rel` gives a map over the
  specified base which is a weak equivalence after arbitrary pullback.
* [Total](TwistedHCFP/Total.lean) pulls the interpreted Σ projection
  back along the encoding of an external diagram. `Total.unstraighten`
  identifies it with the corresponding pullback of pointed spaces
  by an isomorphism over the index.
* [Laws](TwistedHCFP/Laws.lean) tests HCFP's map on arbitrary inputs
  and parameters for any left fibration. Parameter substitution is strict.
  Base change, the identity and composition along a specified triangle
  give homotopies in the original target section space.
* [Embedding](TwistedHCFP/Embedding.lean) curries the decoded classifying
  diagram. `natural` compares the whole functor to the printed embedding
  before fixing either endpoint. `onHom` supplies a simplicial homotopy
  inverse for the induced map.
* [Recovery](TwistedHCFP/Recovery.lean) proves full faithfulness for the
  printed embedding. The comparison with sections uses the §8 action on
  the universal family. The identity evaluation uses the interpreted §9
  theorem. The enriched endpoint calculation identifies their composite
  with the action of the actual embedding on maps.
* [Triangle](TwistedHCFP/Triangle.lean) and [Family](TwistedHCFP/Family.lean)
  compare the induced map to the inverse of evaluation in the Kan
  homotopy category. `Family.realized` uses a parameterized family of
  actual maps. Its uniqueness clause ranges over the specified realizations
  of the probe. It makes no uniqueness claim about arbitrary isomorphisms.
* [Examples](TwistedHCFP/Examples.lean) covers the internal Rezk hypothesis,
  the classifier, finite pointed sets, Kan complexes and HCFP spaces.
  [Higher](TwistedHCFP/Higher.lean) tests the actual induced map on an
  arbitrary Kan mapping space and on the loop group of a chosen arrow.

## Build and audit

Run `lake build` followed by `lake env lean -j1 Checks.lean`. The manifest
pins higher-topos-theory at `43d9eb0` and lean-formalizations at `47b7eaf`
for the twisted-arrow classification. Their checkouts live under
`../../.lake/groth`. This downstream package keeps the explicit Git
requirements after the local packages. The standalone manifests of its
local dependencies still work with the earlier HCFP pair. Changing the
root package can therefore trigger a rebuild of those dependencies.

On Windows a long process environment can leave `lake env lean` without
the package search path. If the first import then fails after a successful
build, this PowerShell alternative passes only the Lean search path
reported by Lake and restores the previous value afterwards.

```powershell
$previous = $env:LEAN_PATH
try {
  $env:LEAN_PATH = (lake env | Where-Object { $_ -clike 'LEAN_PATH=*' }).Substring(10)
  lean -j1 Checks.lean
} finally {
  $env:LEAN_PATH = $previous
}
```

[Checks](Checks.lean) audits the axioms of all declarations of this
package. Additional checks follow the types and bodies of dependencies,
including opaque proofs and private helpers in HCFP and
lean-formalizations. The traversal stops at Lean, Std, Mathlib and other
infrastructure listed in the script. The exclusions are named declarations
including the prior external proof of full faithfulness and external
evaluation theorems. They test a specific proof dependency claim. The proof
uses the external geometric classification, straightening and mapping
space constructions throughout.
