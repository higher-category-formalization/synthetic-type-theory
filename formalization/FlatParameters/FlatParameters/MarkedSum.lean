import FlatParameters.MarkedPair

/-! Decompose the matching data of a dependent pair into matched data
for the base and pointwise transport in its display. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 34000
set_option maxHeartbeats 8500000

def first (w a d x t y : Form) := Form.sum (app d y) (pre w a d x t y)
def last (w a d x t y : Form) := Form.sum (arr w (eq y x)) (under w a d x t y)
def rowRule := inputs all fun w a d x t => all a fun y =>
  eq (first w a d x t y) (last w a d x t y)
def rowBody := lam identify fun idp => lam (change Form.sum) fun vary =>
  lam (exchange Form.sum) fun swap => inputs lam fun w a d x t => lam a fun y =>
    let f := lam (app d y) (pre w a d x t y)
    let g := lam (app d y) (post w a d x t y)
    let p := four vary (app d y) f g (six idp w a d x t y)
    let q := three swap (app d y) (arr w (eq y x))
      (lam (app d y) fun r => lam (arr w (eq y x)) fun h => follows w a d x t y h r)
    chain 1 (U 0) (first w a d x t y) (Form.sum (app d y) (post w a d x t y))
      (last w a d x t y) p q
def rowArgs := arr identify (arr (change Form.sum) (arr (exchange Form.sum) rowRule))

def sumRule := inputs all fun w a d x t => eq (original w a d x t) (dependent w a d x t)
def sumBody := lam rowRule fun row => lam (change Form.sum) fun vary =>
  lam associate fun assoc => inputs lam fun w a d x t =>
    let u := PairPaths.total a d
    let v := mark w a x
    let l := original w a d x t
    let r := dependent w a d x t
    let s := Form.sum a (first w a d x t)
    let z := Form.sum a (last w a d x t)
    let p := three assoc a d (lam u fun b => arr w (eq b (PairPaths.put a d x t)))
    let q := four vary a (lam a (first w a d x t)) (lam a (last w a d x t)) (five row w a d x t)
    let h := three assoc a (lam a fun y => arr w (eq y x))
      (lam v fun m => under w a d x t (fst m) (snd m))
    chain 1 (U 0) l s r p (chain 1 (U 0) s z r q (back 1 (U 0) r z h))
def sumArgs := arr rowRule (arr (change Form.sum) (arr associate sumRule))

theorem rowChecked : Every .empty (rowBody 0) (rowArgs 0) :=
  validate (by unfold accepts; decide +kernel)
theorem sumChecked : Every .empty (sumBody 0) (sumArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def rowOp := Expr.two .app (evaluate (rowBody 0) identifyOp onSum) swapOp
def sumOp := Expr.two .app (evaluate (sumBody 0) rowOp onSum) assocOp
theorem rowTyped (Γ : Env) : Judges Γ rowOp (rowRule 0) := by
  have h : Judges Γ (rowBody 0) (rowArgs 0) := rowChecked.closed 0 Γ
  exact ((h.app (identifyTyped Γ)).app (Distribute.sumTyped Γ)).app (swapTyped Γ)
theorem sumTyped (Γ : Env) : Judges Γ sumOp (sumRule 0) := by
  have h : Judges Γ (sumBody 0) (sumArgs 0) := sumChecked.closed 0 Γ
  exact ((h.app (rowTyped Γ)).app (Distribute.sumTyped Γ)).app (assocTyped Γ)

end RSTT.FlatParameters.Derivation.MarkDistribution
