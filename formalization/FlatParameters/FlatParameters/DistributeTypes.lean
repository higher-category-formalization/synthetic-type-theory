import FlatParameters.GlobalExt
import FlatParameters.RelativeGlueRows

/-! Small type equalities from equivalences, and change of the
fibers of a dependent product or sum over a small type. -/
namespace RSTT.FlatParameters.Derivation.Distribute
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 23000
set_option maxHeartbeats 3400000

def byEquiv := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  arr (isEquiv a b f) (eq a b)
def asType := lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (isEquiv a b f) fun h =>
    let v := pair (Form.sum (arr a b) (isEquiv a b)) f h
    fst (fst (app (binary .ua a b) v))

def promote := all (U 0) fun a => all (arr a (U 1)) fun d =>
  let s := all a (app d)
  all s fun f => all s fun g => arr (Relative.links a f g) (eq f g)
def change (bind : Disjunction.Binder) :=
  all (U 0) fun a => all (arr a (U 0)) fun f => all (arr a (U 0)) fun g =>
    arr (Relative.links a f g) (eq (bind a (app f)) (bind a (app g)))
def changeTerm (bind : Disjunction.Binder) :=
  lam promote fun ext => lam (U 0) fun a => lam (arr a (U 0)) fun f => lam (arr a (U 0)) fun g =>
  lam (Relative.links a f g) fun t =>
    let d := arr a (U 0)
    let q := five ext a (lam a fun _ => U 0) f g t
    induction 1 d f (lam d fun v => lam (eq f v) fun _ =>
      eq (bind a (app f)) (bind a (app v))) (refl (bind a (app f))) g q

theorem byEquivReady : Every .empty (asType 0) (byEquiv 0) :=
  validate (by unfold accepts; decide +kernel)

theorem sumChecked : Every .empty (changeTerm Form.sum 0) (arr promote (change Form.sum) 0) :=
  validate (by unfold accepts; decide +kernel)
theorem piChecked : Every .empty (changeTerm all 0) (arr promote (change all) 0) :=
  validate (by unfold accepts; decide +kernel)

def onSum := Expr.two .app (changeTerm Form.sum 0) GlobalChoice.enlarge
def onPi := Expr.two .app (changeTerm all 0) GlobalChoice.enlarge
theorem sumTyped (Γ : Env) : Judges Γ onSum (change Form.sum 0) := by
  have a : Judges Γ (changeTerm Form.sum 0) (arr promote (change Form.sum) 0) := sumChecked.closed 0 Γ
  exact a.app (GlobalChoice.enlargeTyped Γ)
theorem piTyped (Γ : Env) : Judges Γ onPi (change all 0) := by
  have a : Judges Γ (changeTerm all 0) (arr promote (change all) 0) := piChecked.closed 0 Γ
  exact a.app (GlobalChoice.enlargeTyped Γ)

end RSTT.FlatParameters.Derivation.Distribute
