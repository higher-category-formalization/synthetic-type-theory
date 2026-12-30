import FlatParameters.RelativeLattice

namespace RSTT.FlatParameters.Derivation.Relative.Lattice
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 4400000

def appendTwice :=
  lam (U 0) fun a => lam (op a) fun n => lam (reflexive a n) fun d =>
  lam (assoc a n) fun h => lam a fun j => lam a fun i =>
    chain 0 a (two n (two n j i) i) (two n j (two n i i)) (two n j i)
      (three h j i i) (ap (app n j) (app d i))
def appendType := all (U 0) fun a => all (op a) fun n =>
  arr (reflexive a n) (arr (assoc a n) (repeatJoin a n))

theorem appendChecked : Every .empty (appendTwice 0) (appendType 0) :=
  validate (by unfold accepts; decide +kernel)

def raise :=
  lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (assoc a m) fun h => lam (absorb a m n) fun k =>
  lam a fun s => lam a fun t => lam a fun i => lam (ord m t s) fun p =>
    let z := two n s i
    let u := two m t z
    let v := two m (two m t s) z
    let w := two m t (two m s z)
    let r := two m t s
    let d := ap (lam a fun x => two m x z) p
    let e := ap (app m t) (two k s i)
    chain 0 a u v t (back 0 a v u d)
      (chain 0 a v w t (three h t s z) (chain 0 a w r t e p))

def raiseType :=
  all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (assoc a m) (arr (absorb a m n) (above a m n))

theorem raiseChecked : Every .empty (raise 0) (raiseType 0) :=
  validate (by unfold accepts; decide +kernel)

def coord :=
  all (U 0) fun a => all (op a) fun m => arr (unique a m)
  (all a fun i => all a fun j => all (ord m j i) fun p =>
  all a fun k => arr (eq i k) (all a fun l => arr (eq j l)
    (all (ord m l k) fun q => eq (Horn.atPoint a m i j p) (Horn.atPoint a m k l q))))

theorem coordChecked : Every .empty (Sorting.coordinatePath 0).read (coord 0) :=
  Sorting.coordinatePathTyped

def frameArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (reflexive a m) fun d =>
  bind (op a) (body a b e m s v w r d)

end RSTT.FlatParameters.Derivation.Relative.Lattice
