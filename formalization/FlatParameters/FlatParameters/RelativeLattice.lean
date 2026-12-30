import FlatParameters.RelativeFlexible

namespace RSTT.FlatParameters.Derivation.Relative.Lattice
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

/-! Consequences of the interval lattice laws. -/

def op (a : Form) := arr a (arr a a)
def comm (a m : Form) := all a fun i => all a fun j => eq (two m i j) (two m j i)
def assoc (a m : Form) := all a fun i => all a fun j => all a fun k =>
  eq (two m (two m i j) k) (two m i (two m j k))
def absorb (a m n : Form) := all a fun i => all a fun j => eq (two m i (two n i j)) i

def topMeet (a e m : Form) := all a fun i => eq (two m e i) i
def bottomJoin (a b n : Form) := all a fun i => eq (two n b i) i
def topJoin (a e n : Form) := all a fun i => eq (two n e i) e
def repeatJoin (a n : Form) := all a fun j => all a fun i =>
  eq (two n (two n j i) i) (two n j i)
def above (a m n : Form) := all a fun s => all a fun t => all a fun i =>
  arr (ord m t s) (ord m t (two n s i))

def meetHigh := lam (U 0) fun a => lam a fun e => lam (op a) fun m =>
  lam (upperBound a e m) fun w => lam (comm a m) fun c => lam a fun i =>
    chain 0 a (two m e i) (two m i e) i (two c e i) (app w i)
def meetHighType := all (U 0) fun a => all a fun e => all (op a) fun m =>
  arr (upperBound a e m) (arr (comm a m) (topMeet a e m))

theorem meetHighChecked : Every .empty (meetHigh 0) (meetHighType 0) :=
  validate (by unfold accepts; decide +kernel)

def reduceJoin (a n x y z p q : Form) :=
  chain 0 a (two n x z) (two n x y) x
    (back 0 a (two n x y) (two n x z) (ap (app n x) p)) q

def evaluateJoin :=
  lam (U 0) fun a => lam (op a) fun n => lam a fun x => lam a fun y => lam a fun z =>
  lam (eq y z) fun p => lam (eq (two n x y) x) (reduceJoin a n x y z p)
def evaluateJoinType :=
  all (U 0) fun a => all (op a) fun n => all a fun x => all a fun y => all a fun z =>
  arr (eq y z) (arr (eq (two n x y) x) (eq (two n x z) x))
theorem evaluateJoinChecked : Every .empty (evaluateJoin 0) (evaluateJoinType 0) :=
  validate (by unfold accepts; decide +kernel)

def bottomTerm :=
  lam evaluateJoinType fun k =>
  lam (U 0) fun a => lam a fun b => lam (op a) fun m => lam (op a) fun n =>
  lam (lowerBound a b m) fun v => lam (comm a m) fun c => lam (comm a n) fun d =>
  lam (absorb a n m) fun h => lam a fun i =>
    let p := chain 0 a (two m i b) (two m b i) b (two c i b) (app v i)
    chain 0 a (two n b i) (two n i b) i (two d b i) (two (five k a n i (two m i b) b) p (two h i b))
def bottomType :=
  all (U 0) fun a => all a fun b => all (op a) fun m => all (op a) fun n =>
  arr (lowerBound a b m) (arr (comm a m) (arr (comm a n)
    (arr (absorb a n m) (bottomJoin a b n))))

def high :=
  lam (U 0) fun a => lam a fun e => lam (op a) fun m => lam (op a) fun n =>
  lam (topMeet a e m) fun w => lam (absorb a n m) fun h => lam a fun i =>
    reduceJoin a n e (two m e i) i (app w i) (two h e i)
def highType :=
  all (U 0) fun a => all a fun e => all (op a) fun m => all (op a) fun n =>
    arr (topMeet a e m) (arr (absorb a n m) (topJoin a e n))

def repeatSelf :=
  lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (reflexive a m) fun s => lam (absorb a n m) fun h => lam a fun i =>
    reduceJoin a n i (two m i i) i (app s i) (two h i i)

def selfType :=
  all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (reflexive a m) (arr (absorb a n m) (reflexive a n))

theorem bottomTermChecked : Every .empty (bottomTerm 0) (arr evaluateJoinType bottomType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem highChecked : Every .empty (high 0) (highType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem selfChecked : Every .empty (repeatSelf 0) (selfType 0) :=
  validate (by unfold accepts; decide +kernel)

def bottom := app bottomTerm evaluateJoin
theorem bottomChecked : Every .empty (bottom 0) (bottomType 0) :=
  bottomTermChecked.app evaluateJoinChecked

end RSTT.FlatParameters.Derivation.Relative.Lattice
