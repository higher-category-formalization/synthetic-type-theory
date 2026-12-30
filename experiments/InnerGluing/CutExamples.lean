import FlatParameters.GluingInnerCut

/-! The hypotheses of the general cut and the specialized square test. -/
open RSTT.TT RSTT.FlatParameters RSTT.FlatParameters.Derivation
open RSTT.FlatParameters.Derivation.GluingHorn

variable {Γ : Env} {u : Expr}

example : Judges Γ cutOp (cutRule 0) := cutTyped Γ

example (hu : Judges Γ u (unary 0)) :
    Judges Γ (cutSquare u) (innerCut 0) := cutSquareTyped hu

/-- The endpoint estimate need only be supplied for the indicated
use of the rule. It is an ordinary hypothesis in an open context. -/
example : Judges (Γ.bind (unary 0)) (cutSquare (.var 0)) (innerCut 0) := by
  have h := Judges.here (Γ:=Γ) (a:=unary 0)
  have ht : Judges .empty (unary 0) (.univ 0) := closed (RSTT.TT.checked 80 rfl) .empty
  rw [Expr.closed_wk _ 0 ht.scope] at h
  exact cutSquareTyped h
