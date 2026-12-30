import FlatParameters.LineCollected
import FlatParameters.LineTag

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open ProductLine (low lowTyped)
open Promotion.DiagramTest (P pTyped)
open RelativeGluing (specialize rezkCode)
open GluingHorn (segalCode)
open GlueLift (chosenLine compares)
def data := tag I P rezkCode segalCode chosenLine low
theorem dataTyped (Γ : Env) : Judges Γ (data 0) (goal I 0) :=
  closed (TT.checked 160 (by decide +kernel)) Γ
end RSTT.FlatParameters.Derivation.LineInduction
