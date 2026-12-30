# The variance of the ∞-categorical Grothendieck construction

The input conversion was first checked here against the newer HCFP pin.
The integrated [OppositeCode package](../../formalization/OppositeCode/README.md)
now contains the source and the axiom audit. Its build keeps the older
[core package](../../formalization/Cocartesian/README.md) independent.

```lean
import OppositeCode
open CategoryTheory SSet HigherToposTheory
open RSTT.Grothendieck.Diagram

universe u

example {B : SSet.{u+1}} (F : B ⟶ catInfinity.{u}) :
    IsCocartesianFibration (grothendieck F) ∧
      IsCartesianClassifiedBy (opFunctor.map (grothendieck F)) (code F) :=
  ⟨isCocartesian F, classifier F⟩
```

The extra step is the objectwise opposite functor. Reversing only the
indexing category gives the wrong variance for fibers with noninvertible
arrows. The opposite operation is involutive up to homotopy. Strict
equality of functors after taking opposites twice is not assumed.
