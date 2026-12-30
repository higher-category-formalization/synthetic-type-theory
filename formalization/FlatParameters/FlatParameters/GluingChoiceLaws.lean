import FlatParameters.GluingChoice

/-! Package the two laws as a single elimination rule. These laws handle
a truncated disjunction without a choice of branch. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 22000
set_option maxHeartbeats 3400000

def action (x : Form) :=
  all method fun k => arr (atRight k) (arr (atConst k) x)

def run := lam (arr Seam.logical method) fun sel => lam Seam.logical fun m =>
  lam (atRight (app sel m)) fun b => lam (atConst (app sel m)) fun e =>
  lam (U 1) fun x => lam (action x) fun k => three k (app sel m) b e

def eliminateType := all (U 1) fun x => arr (action x) x

def running (sel : Form) := all Seam.logical fun m =>
  arr (atRight (app sel m)) (arr (atConst (app sel m)) eliminateType)

def execution := all (arr Seam.logical method) running

theorem runChecked : Every .empty (run 0) (execution 0) :=
  validate (by unfold accepts; decide +kernel)

def rightAt (m : Form) := frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all (arr q a) fun g => all (agree p q f g) fun r =>
  all q fun y => eq (selectAt m p q hp hq w u a h f g r) (app g y)

def normalizeAt (m : Form) := frame all fun p q hp hq w u a h =>
  all (arr p a) fun f => all a fun x => all (towards p f x) fun r =>
    eq (selectAt m p q hp hq w u a h f (const q x) (common p q r)) x

def rawRun := all Seam.logical fun m => arr (rightAt m) (arr (normalizeAt m) eliminateType)

theorem runTarget : Every .empty (rawRun 0) (.univ 2) :=
  validate (by unfold accepts; decide +kernel)

theorem runBeta : Conv (running selection 0) (rawRun 0) :=
  ((conversion _ _ 95).get (by decide +kernel)).down

def includeMethod := app run selection
theorem includeChecked : Every .empty (includeMethod 0) (rawRun 0) := by
  have h : Every .empty (includeMethod 0) (running selection 0) := runChecked.app selectionChecked
  exact h.conv runTarget runBeta

def supply := lam rawRun fun e => lam rightType fun b => lam normalizeType fun d =>
  lam Seam.logical fun m => three e m (app b m) (app d m)

def supplyType := arr rawRun (arr rightType (arr normalizeType (arr Seam.logical eliminateType)))

theorem supplyChecked : Every .empty (supply 0) (supplyType 0) :=
  validate (by unfold accepts; decide +kernel)

def before := Expr.two .app (evaluate (supply 0) (includeMethod 0) (.two .app (right 0) recoverOp))
  (evaluate (normalize 0) recoverOp normOp)
def complete := Expr.two .app before Seam.operation

theorem completeTyped (Γ : Env) : Judges Γ complete (eliminateType 0) := by
  have h : Judges Γ (supply 0) (supplyType 0) := supplyChecked.closed 0 Γ
  have i : Judges Γ (includeMethod 0) (rawRun 0) := includeChecked.closed 0 Γ
  have b : Judges Γ (right 0) (arr recoverType rightType 0) := rightChecked.closed 0 Γ
  have d : Judges Γ (normalize 0) (arr recoverType (arr normType normalizeType) 0) :=
    normalizeChecked.closed 0 Γ
  have r : Judges Γ recoverOp (recoverType 0) := recoverTyped.closed 0 Γ
  have s := b.app r
  have t := (d.app r).app (normTyped Γ)
  have z := (((h.app i).app s).app t).app (Seam.operationTyped Γ)
  exact z

end RSTT.FlatParameters.Derivation.GluingHorn
