import FlatParameters.LineProductRule
import FlatParameters.LineFlatRule
import FlatParameters.LineEndActual

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace LineInduction
open TotalContraction
open PowerSplit (lines send sub_lines sub_send)
open RelativeGluing (Map sub_Map)
open GlueLift (arrows applyGraph atBase atTarget)

def carriedOp (n : Nat) := Expr.two .app (evaluate (stageBody n 0) (TT.Form.I 0) (data 0)) rule
def carriedType (n : Nat) := arrows n (carried (data 0) (.var 3) (.var 2) (.var 1) (.var 0))
theorem carriedTyped (Γ : Env) (n : Nat) (hn : n ≤ 1) : Judges Γ (carriedOp n) (carriedType n) := by
  have t : Every .empty (stageBody n 0) (stageType n 0) := by
    have z : n = 0 ∨ n = 1 := by omega
    rcases z with rfl | rfl
    · exact stageBodyTyped0
    · exact stageBodyTyped1
  exact (((RelativeGluing.specialize t Γ).app (.basic .interval)).app (dataTyped Γ)).app (ruleTyped Γ)

def valid (x a b f : Expr) := ready (data 0) x a b f
variable {Γ : Env} {x a b f u v : Expr} {n : Nat}
variable (hn : n ≤ 1) (hx : Judges Γ x (.univ n))
  (ha : Judges Γ a (x.fn (.univ 0))) (hb : Judges Γ b (x.fn (.univ 0)))
  (hf : Judges Γ f (Map x a b)) (hu : Judges Γ u (valid x a b f))
include hn hx ha hb hf hu
theorem carryData :
    ∃ t, Judges Γ t (valid x.power (lines x a) (lines x b) (send x a f)) := by
  have t := applyGraph (carriedTyped Γ n hn) hx ha hb hf
  rw [sub_carried,constSub _ (dataTyped .empty),sub,sub,sub,sub,
    atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at t
  exact ⟨_,t.applyFn hu⟩

theorem endpointData : ∃ k, Judges Γ k (endsAt x a b f) := by
  have t := applyGraph (endTyped Γ n hn) hx ha hb hf
  rw [sub_detection,constSub _ (dataTyped .empty),sub,sub,sub,sub,
    atBase,GlueLift.atSource,atTarget,GlueLift.atMap] at t
  exact ⟨_,t.applyFn hu⟩

end LineInduction
end RSTT.FlatParameters.Derivation
