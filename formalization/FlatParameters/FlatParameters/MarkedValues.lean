import FlatParameters.BasedSegal
import FlatParameters.MarkedIntervals

/-! Pointwise Segal values for the family anchored at the specified
starting point in the actual local-lift context. -/
namespace RSTT.FlatParameters.Realization
open TT Form Derivation
set_option maxRecDepth 26000
set_option maxHeartbeats 4700000

def anchored (a x : Form) := Limits.values Form.I a Form.lo x
def valueFamily (a x : Form) := lam Form.I (anchored a x)
def atValue (a x : Form) := all Form.I fun i => TT.segal (anchored a x i)
def each := evaluate (evaluate Limits.term I (.var 3)) (.basic .lo) (.var 0)
def atEvery := Expr.bind .lam I
  (evaluate (each.wk 0) (.var 0) (.two .app (.var 2) (.var 0)))

theorem eachTyped (Γ : Env) :
    Judges (context Γ) each
      (all Form.I (fun i => arr (TT.segal (app (free 0) i)) (TT.segal (anchored (free 0) (free 3) i))) 4) := by
  have k := (Limits.termTyped (context Γ)).app (.basic .interval)
  exact ((k.app (lineAt Γ)).app (.basic .lo)).app (inputAt Γ)

theorem atEveryTyped (Γ : Env) :
    Judges (context Γ) atEvery (atValue (free 0) (free 3) 4) := by
  have p : Judges (context Γ) (.var 1) ((pointwise.wk 0).wk 0) := Judges.here.wk _
  have i : Judges ((context Γ).bind I) (.var 0) I := .here
  exact .lam (.basic .interval) ((((eachTyped Γ).wk I).app i).app ((p.wk I).app i))

end RSTT.FlatParameters.Realization
