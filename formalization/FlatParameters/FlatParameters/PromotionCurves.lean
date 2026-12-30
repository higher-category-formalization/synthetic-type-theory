import FlatParameters.RelativeInterval
import FlatParameters.PromotionTriangle

/-! Subintervals j ≤ i parameterized by r ↦ j ∨ (i ∧ r).
The endpoint paths are retained for use in dependent transport. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
open Relative.Lattice (comm absorb)
set_option maxRecDepth 20000
set_option maxHeartbeats 3400000

def line (a m n i j : Form) := lam a fun r => two n j (two m i r)
def baseType := all (U 0) fun a => all a fun b =>
  all (op a) fun m => all (op a) fun n =>
  arr (lowerBound a b m) (arr (comm a m) (arr (absorb a n m)
    (all a fun i => all a fun j => eq (app (line a m n i j) b) j)))

def origin := lam Relative.Lattice.evaluateJoinType fun joinAt => lam (U 0) fun a => lam a fun b =>
  lam (op a) fun m => lam (op a) fun n =>
  lam (lowerBound a b m) fun v => lam (comm a m) fun c =>
  lam (absorb a n m) fun u => lam a fun i => lam a fun j =>
    let low := fun x => chain 0 a (two m x b) (two m b x) b (two c x b) (app v x)
    let p := two (five joinAt a n j (two m j b) (two m i b))
      (chain 0 a (two m j b) b (two m i b) (low j) (back 0 a (two m i b) b (low i))) (two u j b)
    p

def targetType := all (U 0) fun a => all a fun e =>
  all (op a) fun m => all (op a) fun n =>
  arr (upperBound a e m) (arr (comm a m) (arr (comm a n) (arr (absorb a n m)
    (all a fun i => all a fun j => arr (ord m j i) (eq (app (line a m n i j) e) i)))))

def terminal := lam Relative.Lattice.evaluateJoinType fun joinAt => lam (U 0) fun a => lam a fun e =>
  lam (op a) fun m => lam (op a) fun n =>
  lam (upperBound a e m) fun w => lam (comm a m) fun c => lam (comm a n) fun d =>
  lam (absorb a n m) fun u => lam a fun i => lam a fun j => lam (ord m j i) fun h =>
    let p := chain 0 a (two m i j) (two m j i) j (two c i j) h
    let q := two (five joinAt a n i (two m i j) j) p (two u i j)
    chain 0 a (two n j (two m i e)) (two n j i) i (ap (app n j) (app w i))
      (chain 0 a (two n j i) (two n i j) i (two d j i) q)

theorem originChecked : Every .empty (origin 0) (arr Relative.Lattice.evaluateJoinType baseType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem terminalChecked : Every .empty (terminal 0) (arr Relative.Lattice.evaluateJoinType targetType 0) :=
  validate (by unfold accepts; decide +kernel)

def beginOp := app origin Relative.Lattice.evaluateJoin
def endOp := app terminal Relative.Lattice.evaluateJoin
theorem beginReady : Every .empty (beginOp 0) (baseType 0) :=
  originChecked.app Relative.Lattice.evaluateJoinChecked
theorem endReady : Every .empty (endOp 0) (targetType 0) :=
  terminalChecked.app Relative.Lattice.evaluateJoinChecked

end RSTT.FlatParameters.Derivation.Promotion.Geometry
