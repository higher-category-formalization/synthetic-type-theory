import FlatParameters.MatchingMove

/-! Act on initial equations before substituting the triangle. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def liftPathData (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun i => k i fun b => k (arr i (U 0)) fun a =>
  let x := maps i a
  k x fun f => k x fun g => k (eq f g) fun p =>
  k (U 0) fun t => k (arr (eq (app f b) (app g b)) t) (body i b a f g p t)
def liftPath := lam atPathType fun see =>
  liftPathData lam fun i b a f g p _ v => ap v (six see i b a f g p)
def liftPathType := liftPathData all fun i b a f g p _ v =>
  eq (app v (two (Relative.pointwise i a f g) p b))
    (app v (ap (lam (maps i a) fun s => app s b) p))
theorem liftPathChecked : Every .empty (liftPath 0) (arr atPathType liftPathType 0) :=
  validate (by unfold accepts; decide +kernel)
def liftPathOp := app liftPath atPath
theorem liftPathReady : Every .empty (liftPathOp 0) (liftPathType 0) :=
  liftPathChecked.app atPathChecked

def atOrderWith (k : Form) := all (U 0) fun o => all (U 0) fun a =>
  all (arr o a) fun g => all a fun y => all (all o fun r => eq (app g r) y) fun c =>
  all o fun i => all o fun j => all (eq i j) fun p =>
    eq (six k a (app g j) (app g i) y (ap g p) (app c i)) (app c j)
def liftOrderData (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun o => k (U 0) fun a => k (arr o a) fun g => k a fun y =>
  k (all o fun r => eq (app g r) y) fun c =>
  k o fun i => k o fun j => k (eq i j) fun p =>
  k (U 0) fun t => k (arr (eq (app g j) y) t) (body o a g y c i j p t)
def liftOrder := lam transportType fun b => lam (atOrderWith b) fun see =>
  liftOrderData lam fun o a g y c i j p _ v => ap v (two (six see o a g y c i) j p)
def liftOrderType (b : Form) := liftOrderData all fun _ a g y c i j p _ v =>
  eq (app v (six b a (app g j) (app g i) y (ap g p) (app c i))) (app v (app c j))
def liftOrderGoal := all transportType fun b => arr (atOrderWith b) (liftOrderType b)
theorem liftOrderChecked : Every .empty (liftOrder 0) (liftOrderGoal 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Matching
