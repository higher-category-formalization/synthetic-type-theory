import FlatParameters.Preserved38Universal
import FlatParameters.Fiber38Null

/-! Compute the source, target and function of the pulled-back
record separately. The function retains the chosen local lift. -/
namespace RSTT.FlatParameters.Derivation.Preserved38
open TT
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 3000
namespace Universal
open Edge38 (edgesTyped readTyped)
open MarkedRows (bodyBeta)
open Fiber38 (actionOp)

def edges (q : Expr) := Expr.bind .lam I (.one .fst (Display.eval q))
def row (q : Expr) := Expr.one .fst (Display.eval q)

theorem startBeta (e : Expr) : Conv (.two .app start e) (Edge38.atEnd e lo) := by
  refine .trans .beta ?_
  rw [Expr.subst,Display.evalBeta]
  exact .trans (.one (Edge38.beta e)) .fst

theorem finishBeta (e : Expr) : Conv (.two .app finish e) (Edge38.atEnd e hi) := by
  refine .trans .beta ?_
  rw [Expr.subst,Expr.subst,Display.evalBeta]
  exact .trans (.one (.one (Edge38.beta e))) (.trans (.one .snd) .fst)

theorem sendBeta (e : Expr) : Conv (.two .app send e) (Edge38.send e) := by
  refine .trans .beta ?_
  rw [Expr.subst,Expr.subst,Display.evalBeta]
  exact .trans (.one (.one (Edge38.beta e))) (.trans (.one .snd) .snd)

theorem sourceConv (q : Expr) :
    Conv (after I start (edges q)) (after I TT.objects (source q)) := by
  apply Conv.bind (.refl _)
  rw [Expr.closed_wk start 0
      (Diagram38.sourceTyped (edgesTyped .empty) (readTyped .empty)).scope,
    Expr.closed_wk TT.objects 0 (Categories.objectsTyped .empty).scope]
  exact .trans (.two (.refl _) (bodyBeta _ _)) (.trans (startBeta (row q))
    (.two (.refl _) (bodyBeta _ _).symm))
theorem targetConv (q : Expr) :
    Conv (after I finish (edges q)) (after I TT.objects (target q)) := by
  apply Conv.bind (.refl _)
  rw [Expr.closed_wk finish 0
      (Diagram38.destTyped (edgesTyped .empty) (readTyped .empty)).scope,
    Expr.closed_wk TT.objects 0 (Categories.objectsTyped .empty).scope]
  exact .trans (.two (.refl _) (bodyBeta _ _)) (.trans (finishBeta (row q))
    (.two (.refl _) (bodyBeta _ _).symm))
theorem lineConv (q : Expr) : Conv (after I send (edges q)) (line q actionOp) := by
  apply Conv.bind (.refl _)
  rw [Expr.closed_wk send 0
      (Diagram38.arrowTyped (edgesTyped .empty) (readTyped .empty)).scope,
    Expr.closed_wk actionOp 0 (Fiber38.actionTyped .empty).scope]
  exact .trans (.two (.refl _) (bodyBeta _ _)) (.trans (sendBeta (row q)) (Fiber38.actionBeta _).symm)

end Universal
end RSTT.FlatParameters.Derivation.Preserved38
