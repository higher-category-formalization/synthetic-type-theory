import FlatParameters.LineOpenData
import FlatParameters.LineDataCodes

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open ProductLine (low lowTyped useCodes bridgeOp bridgeTyped)
open Promotion.DiagramTest (P pTyped)
open RelativeGluing (specialize rezkCode)
open GluingHorn (segalCode)
open GlueLift (chosenLine compares)

def endpointOp := Expr.two .app (useCodes (oneBody 0)) bridgeOp
theorem oneTyped (Γ : Env) : Judges Γ endpointOp (one I lo hi data 0) := by
  have k := ((specialize oneBodyChecked Γ).app (.basic .interval)).app (.basic .lo)
  have t := ((k.app (.basic .hi)).app (pTyped Γ)).app (Categories.rezkTyped Γ)
  have m := ((t.app (Realization.codeTyped Γ)).app (Categories.liftsTyped Γ)).app (lowTyped Γ)
  exact m.app (bridgeTyped Γ)

def endOp (n : Nat) := Expr.two .app (evaluate (evaluate (endBody n 0) (I 0) (lo 0)) (hi 0)
  (data 0)) endpointOp
def atEnd (n : Nat) := GlueLift.arrows n (detection (data 0) (.var 3) (.var 2) (.var 1) (.var 0))
theorem endTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (endOp n) (atEnd n) := by
  have t : Every .empty (endBody n 0) (endArgs n 0) := by
    have z : n = 0 ∨ n = 1 := by omega
    rcases z with rfl | rfl
    · exact endBodyTyped0
    · exact endBodyTyped1
  have m := ((specialize t Γ).app (.basic .interval)).app (.basic .lo)
  exact ((m.app (.basic .hi)).app (dataTyped Γ)).app (oneTyped Γ)

end RSTT.FlatParameters.Derivation.LineInduction
