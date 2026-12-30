import FlatParameters.LineRestriction
import FlatParameters.LineOneSide

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

open Promotion.DiagramTest (pTyped)
open RelativeGluing (specialize)
def input (x a b f : Expr) := (Categories.dataOf x a).fn
  ((Categories.dataOf x b).fn (GlueLift.preservesBody.fn (valid x a b f)))
def cutFamily (n : Nat) := evaluate (useTests (qualify n 0)) Categories.square (cutOp n)
theorem cutFamilyTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) :
    Judges Γ (cutFamily n)
      (part n TT.Form.I RelativeGluing.rezkCode GluingHorn.segalCode GlueLift.chosenLine
        ProductLine.low squareCode 0) := by
  have k : Every .empty (qualify n 0) (partType n 0) := by
    have e : n = 0 ∨ n = 1 := by omega
    rcases e with rfl|rfl
    · exact qualifyTyped0
    · exact qualifyTyped1
  have a := ((specialize k Γ).app (.basic .interval)).app (pTyped Γ)
  have b := ((a.app (Categories.rezkTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.liftsTyped Γ)
  exact ((b.app (ProductLine.lowTyped Γ)).app (Categories.squareTyped Γ)).app (cutTyped Γ n hn)

end LineInduction
end RSTT.FlatParameters.Derivation
