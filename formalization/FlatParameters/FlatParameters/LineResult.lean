import FlatParameters.LineStep
import FlatParameters.LineActual

namespace RSTT.FlatParameters.Derivation.ProductLine
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open GluingHorn (segalCode)
open RelativeGluing (rezkCode specialize)
open GlueLift (chosenLine compares)
open Promotion.DiagramTest (P pTyped)

theorem lowTyped (Γ : Env) : Judges Γ (low 0) (GlueLift.pred I 0) :=
  closed (TT.checked 105 (by decide +kernel)) Γ
def passageOp := evaluate (evaluate (evaluate (evaluate
  (.two .app bundleOp (I 0)) Categories.rezk Realization.segalCode)
  Categories.lifts (low 0)) rezkProduct segalProduct) SectionProduct.liftAllOp lowerProduct
def useCodes (v : Expr) := evaluate (evaluate (evaluate (evaluate v (I 0) (lo 0))
  (hi 0) (P 0)) Categories.rezk Realization.segalCode) Categories.lifts (low 0)
def bridgeOp := Expr.two .app (useCodes (bridgeBody 0)) ShortAction.proof
def rule := step I lo hi P rezkCode segalCode chosenLine low
def proof := Expr.two .app (evaluate (evaluate (useCodes (stepBody 0)) passageOp
  LocalSelection.obligation) comparison SectionProduct.sendAllOp) bridgeOp

theorem passageTyped (Γ : Env) :
    Judges Γ passageOp (passage I rezkCode segalCode chosenLine low 0) := by
  have k := ((specialize bundleReady Γ).app (.basic .interval)).app (Categories.rezkTyped Γ)
  have t := ((k.app (Realization.codeTyped Γ)).app (Categories.liftsTyped Γ)).app (lowTyped Γ)
  exact (((t.app (rezkTyped Γ)).app (segalTyped Γ)).app (SectionProduct.liftAllTyped Γ)).app
    (lowerTyped Γ)

theorem bridgeTyped (Γ : Env) :
    Judges Γ bridgeOp (bridge I lo hi P rezkCode segalCode chosenLine low 0) := by
  have k := ((specialize bridgeBodyChecked Γ).app (.basic .interval)).app (.basic .lo)
  have t := ((k.app (.basic .hi)).app (pTyped Γ)).app (Categories.rezkTyped Γ)
  have m := ((t.app (Realization.codeTyped Γ)).app (Categories.liftsTyped Γ)).app (lowTyped Γ)
  exact m.app (shortTyped Γ)

theorem proofTyped (Γ : Env) : Judges Γ proof (rule 0) := by
  have k := ((specialize stepBodyChecked Γ).app (.basic .interval)).app (.basic .lo)
  have t := ((k.app (.basic .hi)).app (pTyped Γ)).app (Categories.rezkTyped Γ)
  have m := ((t.app (Realization.codeTyped Γ)).app (Categories.liftsTyped Γ)).app (lowTyped Γ)
  have n := (m.app (passageTyped Γ)).app (LocalSelection.obligationTyped Γ)
  exact ((n.app (comparisonTyped Γ)).app (SectionProduct.sendAllTyped Γ)).app (bridgeTyped Γ)

end RSTT.FlatParameters.Derivation.ProductLine
