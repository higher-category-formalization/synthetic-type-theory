import FlatParameters.Fiber38Record

/-! A dependent case principle for the presentation as an edge
with two specified endpoint paths. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def onFlags (i l r t a b d : Form) := all (arr i t) fun e =>
  all (eq (app e l) a) fun p =>
  all (eq (app e r) b) fun q => app d (flagged i l r t e a b p q)
def casesType :=
  all (U 0) fun i => all i fun l => all i fun r => all (U 1) fun t =>
  all t fun a => all t fun b => all (arr (paths i l r t a b) (U 1)) fun d =>
    arr (onFlags i l r t a b d) (all (paths i l r t a b) (app d))
def casesBody := lam (PairPaths.elimType 1 1) fun split =>
  lam (U 0) fun i => lam i fun l => lam i fun r => lam (U 1) fun t =>
  lam t fun a => lam t fun b => lam (arr (paths i l r t a b) (U 1)) fun d =>
  lam (onFlags i l r t a b d) fun u =>
    let e := arr i t
    let v := lam e fun z => boundary l r z a b
    let w := lam e fun z =>
      let p := eq (app z l) a
      let q := eq (app z r) b
      let h := lam (Form.prod p q) fun s => app d (pair (paths i l r t a b) z s)
      four split p (lam p fun _ => q) h (app u z)
    four split e v d w

theorem casesChecked : Every .empty (casesBody 0) (arr (PairPaths.elimType 1 1) casesType 0) :=
  validate (by unfold accepts; decide +kernel)
def casesOp := Expr.two .app (casesBody 0) (PairPaths.Eliminate.term 1 1).read
theorem casesTyped : Every .empty casesOp (casesType 0) := casesChecked.app splitChecked
end RSTT.FlatParameters.Derivation.Fiber38
