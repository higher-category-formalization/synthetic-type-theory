import FlatParameters.TriangleOrderTransfer

/-! The restriction test transfers to arbitrary triangle-indexed small families. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def restore := evaluate (evaluate (evaluate recoverOp (I 0) (meet 0)) Triangle.shape (triangle 0))
  Triangle.ordering retract
def forFamily (test d : Form) :=
  arr (app test (directed I meet restrictionAt d)) (app test (directed I meet triangle d))
def small := arr TT.simplex (U 0)
def transform (test : Form) := all small (forFamily test)
def restoreType := all typeCode transform
theorem restoreTyped (Γ : Env) : Judges Γ restore (restoreType 0) := by
  have h : Judges Γ recoverOp (recoverType 0) := recoverReady.closed 0 Γ
  have e := (((h.app (.basic .interval)).app (.basic .meet)).app
    (Triangle.shapeTyped Γ)).app (triangleTyped Γ)
  exact (e.app (Triangle.orderingTyped Γ)).app (retractTyped Γ)

def device := Expr.two .app restore (code 0)
theorem deviceTyped (Γ : Env) : Judges Γ device (transform code 0) := by
  have e : Expr.subst 0 (code 0) (transform D 1) = transform code 0 := by decide +kernel
  exact Eq.mp (congrArg (Judges Γ device) e) ((restoreTyped Γ).app (codeTyped Γ))

end RSTT.FlatParameters.Derivation.Promotion.Triangular
