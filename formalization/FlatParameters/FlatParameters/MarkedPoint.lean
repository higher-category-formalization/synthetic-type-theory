import FlatParameters.MarkedPair

/-! Equivalence induction with a type equality as motive. Here the
motive is one universe above its arguments. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT
set_option maxRecDepth 26000
set_option maxHeartbeats 5200000

namespace Small
open Script
def principle := piT (U 0) fun a =>
  piT (piT (U 0) fun b => arr (arr a b) (U 1)) fun c =>
  arr (app (app c a) (idF a)) (piT (U 0) fun b => piT (equiv a b) fun e =>
    app (app c b) (fst e))
def inductionBody := lam (U 0) fun a =>
  lam (piT (U 0) fun b => arr (arr a b) (U 1)) fun c =>
  lam (app (app c a) (idF a)) fun d =>
  lam (U 0) fun b => lam (equiv a b) fun e =>
  let center := fst (app (ua a b) e)
  let image := fun x p => app (fun n => Code.pathMapAt 0 (a n) (x n)) p
  let onPath := fun x p => app (app c x) (fst (image x p))
  let m := lam (U 0) fun x => lam (path a x) (onPath x)
  let b₀ := asT d (app (app m a) (refl a))
  let q := elim 1 (U 0) a m b₀ b (fst center)
  let t := image b (fst center)
  let r := lam (equiv a b) fun f => lam (path t f) fun _ => app (app c b) (fst f)
  elim 1 (equiv a b) t r (asT q (app (app r t) (refl t))) e (snd center)
theorem inductionChecked : Every .empty inductionBody.read principle.read :=
  verified (t:=inductionBody) (a:=principle) 100 (by unfold derivable; decide +kernel)
end Small

open TT.Form TT.Induction Disjunction
def inductionRule := all (U 0) fun a =>
  all (all (U 0) fun b => arr (arr a b) (U 1)) fun c =>
  arr (two c a (lam a id)) (all (U 0) fun b => all (Canonical.equiv a b) fun e =>
    two c b (fst e))
def pointedRule := all (U 0) fun w => all (U 0) fun a =>
  all (U 0) fun b => all (arr a b) fun f => arr (isEquiv a b f) (all a fun x =>
    eq (mark w a x) (mark w b (app f x)))
def pointedBody := lam inductionRule fun ind => lam (U 0) fun w => lam (U 0) fun a =>
  lam (U 0) fun b => lam (arr a b) fun f => lam (isEquiv a b f) fun h =>
    let c := lam (U 0) fun v => lam (arr a v) fun g => all a fun x =>
      eq (mark w a x) (mark w v (app g x))
    five ind a c (lam a fun x => refl (mark w a x)) b (pair (Canonical.equiv a b) f h)
theorem pointedChecked : Every .empty (pointedBody 0) (arr inductionRule pointedRule 0) :=
  validate (by unfold accepts; decide +kernel)
def pointedOp := Expr.two .app (pointedBody 0) Small.inductionBody.read
theorem pointedReady : Every .empty pointedOp (pointedRule 0) :=
  pointedChecked.app Small.inductionChecked

end RSTT.FlatParameters.Derivation.MarkDistribution
