import FlatParameters.MarkedTransport
import FlatParameters.MarkedSum

/-! Move a power out of a marked dependent row. This step does not
require the exponent or the marking shape to be a proposition. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 34000
set_option maxHeartbeats 9500000

def powers (b : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun w => b (U 0) fun q => b (U 0) fun a => b (arr a (U 0)) fun d =>
  b a fun x => b (arr q (app d x)) fun t => b a fun y => b (arr w (eq y x)) (body w q a d x t y)
def factored (w q a d x t y h r : Form) :=
  all q fun u => follows w a d x (app t u) y h (app r u)
def factoredRule := powers all fun w q a d x t y h => all (arr q (app d y)) fun r =>
  eq (follows w a (functions q a d) x t y h r) (factored w q a d x t y h r)
def factoredBody := lam transportRule fun tr => lam (change all) fun vary =>
  lam (exchange all) fun swap => powers lam fun w q a d x t y h => lam (arr q (app d y)) fun r =>
    let a₁ := fun i => mapPath q a d y r x (app h i) t
    let a₂ := fun i => splitPath q a d y r x (app h i) t
    let e := lam w fun i => two (six tr q a d y r x) (app h i) t
    let l := four vary w (lam w a₁) (lam w a₂) e
    let k := three swap w q (lam w fun i => lam q fun u =>
      vertical a d y (app r u) x (app h i) (app t u))
    chain 1 (U 0) (all w a₁) (all w a₂) (factored w q a d x t y h r) l k
def factoredArgs := arr transportRule (arr (change all) (arr (exchange all) factoredRule))

def lifted (w q a d x t y h : Form) := all q fun u => under w a d x (app t u) y h
def powerRule := powers all fun w q a d x t y h =>
  eq (under w a (functions q a d) x t y h) (lifted w q a d x t y h)
def powerBody := lam factoredRule fun step => lam (change Form.sum) fun vary =>
  lam law fun dist => powers lam fun w q a d x t y h =>
    let l := under w a (functions q a d) x t y h
    let m := Form.sum (arr q (app d y)) (factored w q a d x t y h)
    let r := lifted w q a d x t y h
    let p := four vary (arr q (app d y))
      (lam (arr q (app d y)) (follows w a (functions q a d) x t y h))
      (lam (arr q (app d y)) (factored w q a d x t y h)) (two (six step w q a d x t) y h)
    let e := three dist q (const q (app d y))
      (lam q fun u => lam (app d y) (follows w a d x (app t u) y h))
    chain 1 (U 0) l m r p (back 1 (U 0) r m e)
def powerArgs := arr factoredRule (arr (change Form.sum) (arr law powerRule))

theorem factoredChecked : Every .empty (factoredBody 0) (factoredArgs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem powerChecked : Every .empty (powerBody 0) (powerArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def factoredOp := Expr.two .app (evaluate (factoredBody 0) transportOp onPi) reverseOp
def powerOp := Expr.two .app (evaluate (powerBody 0) factoredOp onSum) lawOp
theorem factoredTyped (Γ : Env) : Judges Γ factoredOp (factoredRule 0) := by
  have h : Judges Γ (.two .app (factoredBody 0) transportOp)
      (arr (change all) (arr (exchange all) factoredRule) 0) :=
    (factoredChecked.app transportReady).closed 0 Γ
  exact (h.app (piTyped Γ)).app (reverseTyped Γ)
theorem powerTyped (Γ : Env) : Judges Γ powerOp (powerRule 0) := by
  have h : Judges Γ (powerBody 0) (powerArgs 0) := powerChecked.closed 0 Γ
  exact ((h.app (factoredTyped Γ)).app (Distribute.sumTyped Γ)).app (lawTyped Γ)

end RSTT.FlatParameters.Derivation.MarkDistribution
