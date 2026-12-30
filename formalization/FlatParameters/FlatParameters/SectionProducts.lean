import FlatParameters.SectionClosure

namespace RSTT.FlatParameters.Derivation.SectionProduct
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open Promotion.DiagramTest (P pTyped)
open GlueLift (unpack chosenLine compares)

theorem enc (Γ : Env) : Judges Γ (unpack 0) (encodeLift I lo P chosenLine 0) := by
  have t : Judges Γ (encodeLift I lo P chosenLine 0) (.univ 1) :=
    closed (TT.checked 140 (by decide +kernel)) Γ
  exact (GlueLift.decodeTyped Γ).conv t ((conversion _ _ 70).get (by decide +kernel)).down

def applyTo (r k : Expr) :=
  evaluate (evaluate (evaluate (evaluate r (I 0) (lo 0)) (P 0) Categories.lifts)
      LocalSelection.obligation (unpack 0)) k lineOp
def liftAllOp := applyTo raiseOp (unpack 0)
def sendAllOp := applyTo passOp (LocalSelection.raw Selection.sufficient)
theorem liftAllTyped (Γ : Env) : Judges Γ liftAllOp (lifts I chosenLine 0) := by
  have a := ((RelativeGluing.specialize raiseReady Γ).app (.basic .interval)).app (.basic .lo)
  have b := ((a.app (pTyped Γ)).app (Categories.liftsTyped Γ)).app (LocalSelection.obligationTyped Γ)
  exact ((b.app (GlueLift.decodeTyped Γ)).app (enc Γ)).app (lineTyped Γ)
theorem sendAllTyped (Γ : Env) : Judges Γ sendAllOp (sends I P chosenLine compares 0) := by
  have a := ((RelativeGluing.specialize passReady Γ).app (.basic .interval)).app (.basic .lo)
  have b := ((a.app (pTyped Γ)).app (Categories.liftsTyped Γ)).app (LocalSelection.obligationTyped Γ)
  exact ((b.app (GlueLift.decodeTyped Γ)).app (GlueLift.identifyTyped Γ)).app (lineTyped Γ)

end RSTT.FlatParameters.Derivation.SectionProduct
