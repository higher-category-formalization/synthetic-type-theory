import FlatParameters.EdgeFrontExtend

/-! The fiber comparison along the first projection of a pullback. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open Promotion.Geometry (edges part record)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def frontBody := lam Front.whole fun left => lam Front.right fun right => lam GluingHorn.qi fun inv =>
  Front.args lam fun a s g k l f =>
    six inv (Front.fixed s g k l f) (Form.fiber g l (app k f))
      (app (Front.towards a s g k l) f) (app (Front.backward a s g k l) f)
      (six left a s g k l f) (six right a s g k l f)
def frontArgs := arr Front.whole (arr Front.right (arr GluingHorn.qi frontRule))
theorem frontChecked : Every .empty (frontBody 0) (frontArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def frontOp := Expr.two .app (evaluate (frontBody 0) Front.wholeOp Front.rightOp) (qinvRule 0).read
theorem frontTyped (Γ : Env) : Judges Γ frontOp (frontRule 0) := by
  have a : Judges Γ (evaluate (frontBody 0) Front.wholeOp Front.rightOp)
      (arr GluingHorn.qi frontRule 0) :=
    ((frontChecked.app Front.wholeReady).app Front.rightReady).closed 0 Γ
  exact a.app (qinv Γ 0)

end RSTT.FlatParameters.Derivation.EdgeComposition
