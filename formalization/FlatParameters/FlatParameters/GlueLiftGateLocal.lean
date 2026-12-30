import FlatParameters.GlueLiftInterface

/-! Extend a function on the proposition Z to W whenever, locally
at a test R, there is a map back to Z. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 20000
set_option maxHeartbeats 3300000

def fromLocal := all (U 0) fun z => all (U 0) fun w => all (U 0) fun d => all (U 0) fun r =>
  arr (mere z) (arr (TT.localAt r d) (arr (arr w (arr r z)) (all (arr z d) (agrees z w d))))
def factorLocal := lam GluingHorn.recoverType fun ret =>
  lam (U 0) fun z => lam (U 0) fun w => lam (U 0) fun d => lam (U 0) fun r =>
  lam (mere z) fun s => lam (TT.localAt r d) fun loc => lam (arr w (arr r z)) fun step =>
  lam (arr z d) fun u =>
    let read := fun x => lam r fun y => app u (two step x y)
    let out := lam w fun x => GluingHorn.chosen loc (read x)
    let agree := lam w fun x => lam z fun y =>
      six ret r d loc (read x) (app u y)
        (lam r fun h0 => ap u (two s (two step x h0) y))
    pair (agrees z w d u) out agree

theorem factorChecked : Every .empty (factorLocal 0) (arr GluingHorn.recoverType fromLocal 0) :=
  validate (by unfold accepts; decide +kernel)
def factorOp := Expr.two .app (factorLocal 0) GluingHorn.recoverOp
theorem factorReady : Every .empty factorOp (fromLocal 0) := factorChecked.app GluingHorn.recoverTyped

end RSTT.FlatParameters.Derivation.GlueLift
