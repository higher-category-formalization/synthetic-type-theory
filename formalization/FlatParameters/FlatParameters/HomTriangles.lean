import FlatParameters.HomTriangleData

/-! Apply the two triangle comparisons to either corner. -/
namespace RSTT.FlatParameters.Derivation.HomLocality
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Square
def closeOp (n : Nat) (upper : Bool) := Expr.two .app (close n upper 0)
  (shift n (Difference.sameBody 0 0))
def compareOp (n : Nat) (upper : Bool) := evaluate (compare n upper 0)
  (Diagonal.op n) (closeOp n upper)
theorem typed (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) (upper : Bool) :
    Judges Γ (compareOp n upper) (result n upper 0) := by
  have k : Judges Γ (close n upper 0) ((Difference.same n 0).fn (given n upper 0)) := by
    rcases hn with rfl | rfl <;> cases upper
    · exact closeChecked0Lower.closed 0 Γ
    · exact closeChecked0Upper.closed 0 Γ
    · exact closeChecked1Lower.closed 0 Γ
    · exact closeChecked1Upper.closed 0 Γ
  have h : Judges Γ (compare n upper 0) ((Diagonal.goal n 0).fn
      ((given n upper 0).fn (result n upper 0))) := by
    rcases hn with rfl | rfl <;> cases upper
    · exact compareChecked0Lower.closed 0 Γ
    · exact compareChecked0Upper.closed 0 Γ
    · exact compareChecked1Lower.closed 0 Γ
    · exact compareChecked1Upper.closed 0 Γ
  have e := Difference.sameChecked.closed n Γ
  have d := Diagonal.typed Γ n hn
  exact (h.applyFn d).applyFn (k.applyFn e)

end Square
end RSTT.FlatParameters.Derivation.HomLocality
