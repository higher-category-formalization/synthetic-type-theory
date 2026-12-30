import FlatParameters.GlueLiftIdentity
namespace RSTT.FlatParameters.GlueLiftExamples
open TT Derivation Derivation.GlueLift
open RelativeGluing (Map Tests)
set_option maxRecDepth 32000
set_option maxHeartbeats 3700000

variable {Γ : Env} {x f g h v u w t : Expr}

example (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 1)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.four x f)) (hw : Judges Γ w (Categories.four x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ z, Judges Γ z (Selected x f g h) :=
  openSelection hc hx hf hg hh hu hw ht

example {j r : Expr} (hc : Judges Γ v (GluingHorn.LocalCut.localUnary 0))
    (hx : Judges Γ x (.univ 0)) (hf : Judges Γ f (x.fn (.univ 0)))
    (hg : Judges Γ g (x.fn (.univ 0))) (hh : Judges Γ h (Map x f g))
    (hu : Judges Γ u (Categories.pointSimp x f)) (hw : Judges Γ w (Tests x g))
    (hj : Judges Γ j (Categories.coherent x f)) (hr : Judges Γ r (Categories.coherent x g))
    (ht : Judges Γ t (Preserves x f g h)) :
    ∃ z, Judges Γ z (Selected x f g h) :=
  withTriangle linesSmall hc hx hf hg hh hu hw hj hr ht

example (sep : Detection.SeparatesAt 1 (fun Δ x => ∃ t, Judges Δ t x))
    (a : Probes.Comparison.Units Γ) (b : Probes.Descent.checks a) :
    ∃ z, Judges Γ z (Selected TT.cat TT.objects TT.objects GlueLift.identity) :=
  decoderSelection sep a b

end RSTT.FlatParameters.GlueLiftExamples
