import FlatParameters.VerticalResult

namespace RSTT.FlatParameters.Derivation.VerticalClient
open TT VerticalTransport
open RelativeGluing (Product Map Glue)
set_option maxRecDepth 36000
set_option maxHeartbeats 8000000

#print axioms VerticalTransport.action
#print axioms VerticalTransport.byDescent

example {Γ : Env} (sep : Detection.SeparatesAt 1 (fun Δ a => ∃ k, Judges Δ k a))
    (c : Probes.Comparison.Units Γ) (b : Probes.Descent.checks c) :
    let h := GlueLift.identity
    let d := Glue TT.cat TT.objects TT.objects h
    ∃ r k, Judges Γ r (Categories.four (Product TT.cat) d) ∧
      Judges Γ k (commuting TT.cat TT.objects TT.objects h (liftsOf r)) :=
  byDescent sep c b (Categories.categoryTyped Γ) (Categories.objectsTyped Γ)
    (Categories.objectsTyped Γ) (GlueLift.identityTyped Γ) (Categories.decoder Γ)
    (Categories.decoder Γ) (GlueLift.keepsIdentity Γ)

end RSTT.FlatParameters.Derivation.VerticalClient
