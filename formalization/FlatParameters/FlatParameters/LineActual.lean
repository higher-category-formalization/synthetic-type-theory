import FlatParameters.LineSetup
import FlatParameters.LineConditions

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (rezkCode)
open GluingHorn (segalCode)
open GlueLift (chosenLine compares)
open Promotion.DiagramTest (P)

def comparison := Realization.lambda (Realization.compare Realization.inverseData)
def comparisonType := compareRule I rezkCode segalCode compares
def shortType := shortRule I lo hi P rezkCode segalCode chosenLine low
theorem comparisonTyped (Γ : Env) : Judges Γ comparison (comparisonType 0) := by
  have k := Realization.obligation (Realization.inverseDataTyped Γ)
  refine k.conv (i:=1) (closed (TT.checked 165 (by decide +kernel)) Γ) (.symm ?_)
  apply Conv.bind (.refl _)
  exact .bind (.bind (.refl _) .beta) (.bind (.bind (.refl _) .beta) .beta)

theorem shortBeta : Conv (shortType 0) (ShortAction.conclusion 0) := by
  iterate 3 apply Conv.bind (.refl _)
  apply Conv.bind
  · apply Conv.bind (.refl _)
    exact .bind (.trans (.two .beta (.refl _)) .beta) (.trans (.two .beta (.refl _)) .beta)
  apply Conv.bind _ (.refl _)
  iterate 2
    apply Conv.bind
    · exact .bind (.bind (.refl _) .beta) (.bind (.bind (.refl _) .beta) .beta)
  iterate 2 apply Conv.bind (.refl _)
  exact .bind .beta .beta

theorem shortTyped (Γ : Env) : Judges Γ ShortAction.proof (shortType 0) :=
  (ShortAction.proofTyped Γ).conv (i:=1) (closed (TT.checked 180 (by decide +kernel)) Γ) shortBeta.symm

end RSTT.FlatParameters.Derivation.ProductLine
