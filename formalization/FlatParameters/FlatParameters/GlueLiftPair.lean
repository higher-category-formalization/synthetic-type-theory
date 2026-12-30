import FlatParameters.GlueLiftCompare

/-! Repackage a base path and pointwise dependent paths into a
path in the glued fiber. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 3700000

def bundle (a d q : Form) := Form.sum a fun x => arr q (app d x)
def joinAt (a d q x u y p : Form) :=
  all (arr q (app d y)) fun v =>
    arr (all q fun o => eq (carry 0 a d x (app u o) y p) (app v o))
      (eq (pair (bundle a d q) x u) (pair (bundle a d q) y v))
def paired := all (U 0) fun a => all (arr a (U 0)) fun d =>
  all (U 0) fun q => all a fun x => all (arr q (app d x)) fun u =>
  all a fun y => all (eq x y) (joinAt a d q x u y)

def pairTerm := lam GluingHorn.fe fun ext =>
  lam (U 0) fun a => lam (arr a (U 0)) fun d => lam (U 0) fun q =>
  lam a fun x => lam (arr q (app d x)) fun u =>
  lam a fun y => lam (eq x y) fun p =>
    let b := bundle a d q
    let t := arr q (app d x)
    let m := lam a fun k => lam (eq x k) (joinAt a d q x u k)
    let base := lam t fun v => lam (all q fun o => eq (app u o) (app v o)) fun eqn =>
      let pt := five ext q (const q (app d x)) u v eqn
      induction 0 t u (lam t fun w => lam (eq u w) fun _ =>
        eq (pair b x u) (pair b x w)) (refl (pair b x u)) v pt
    induction 0 a x m base y p

def pairArgs := arr GluingHorn.fe paired
theorem pairChecked : Every .empty (pairTerm 0) (pairArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def joinPair := Expr.two .app (pairTerm 0) extProof.read
theorem pairReady : Every .empty joinPair (paired 0) := pairChecked.app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.GlueLift
