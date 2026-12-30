import FlatParameters.GluingEstimates

/-! A one-variable interval estimate implies the needed two-variable
bounds on the sorted part of a square. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

def twoBounds (m j x e : Form) :=
  Form.prod (ord m (two m e j) x) (ord m x e)

def endpoint (a e m : Form) := all (arr a a) fun f => all a fun i =>
  twoBounds m i (app f i) (app f e)

def moveBoundsType := all (U 0) fun a => all (op a) fun m => all a fun j =>
  all a fun x => all a fun y => all a fun e => all a fun f =>
    arr (eq x y) (arr (eq e f) (arr (twoBounds m j x e) (twoBounds m j y f)))

def moveBounds := lam (U 0) fun a => lam (op a) fun m => lam a fun j =>
  lam a fun x => lam a fun y => lam a fun e => lam a fun f =>
  lam (eq x y) fun p => lam (eq e f) fun q => lam (twoBounds m j x e) fun r =>
    let v := carry 0 a (lam a fun k => twoBounds m j k e) x r y p
    carry 0 a (lam a (twoBounds m j y)) e v f q

theorem boundsChecked : Every .empty (moveBounds 0) (moveBoundsType 0) :=
  validate (by unfold accepts; decide +kernel)

def aboveJoin (a m n : Form) :=
  all a fun x => all a fun y => arr (ord m y x) (eq (two n x y) x)
def capJoin (a e n : Form) := all a fun x => eq (two n x e) e
def absorbs (a n m : Form) := all a fun x => all a fun y => eq (two n x (two m x y)) x

def aboveTerm := lam (U 0) fun a => lam (op a) fun m => lam (op a) fun n =>
  lam (symmetric a m) fun s => lam (absorbs a n m) fun r =>
  lam a fun x => lam a fun y => lam (ord m y x) fun p =>
    let u := two m x y
    let q := chain 0 a u (two m y x) y (two s x y) p
    carry 0 a (lam a fun v => eq (two n x v) x) u (two r x y) y q

def aboveType := all (U 0) fun a => all (op a) fun m => all (op a) fun n =>
  arr (symmetric a m) (arr (absorbs a n m) (aboveJoin a m n))

theorem aboveChecked : Every .empty (aboveTerm 0) (aboveType 0) :=
  validate (by unfold accepts; decide +kernel)

def highTerm := lam aboveType fun j =>
  lam (U 0) fun a => lam a fun e => lam (op a) fun m => lam (op a) fun n =>
  lam (symmetric a m) fun s => lam (symmetric a n) fun c =>
  lam (absorbs a n m) fun r => lam (upperBound a e m) fun u =>
  lam a fun x =>
    let p := three (five j a m n s r) e x (app u x)
    chain 0 a (two n x e) (two n e x) e (two c x e) p

def highType := all (U 0) fun a => all a fun e => all (op a) fun m => all (op a) fun n =>
  arr (symmetric a m) (arr (symmetric a n) (arr (absorbs a n m)
    (arr (upperBound a e m) (capJoin a e n))))

theorem highChecked : Every .empty (highTerm 0) (arr aboveType highType 0) :=
  validate (by unfold accepts; decide +kernel)

def squareBounds (a e m : Form) := all (op a) fun k => all a fun x => all a fun y =>
  arr (ord m y x) (twoBounds m y (two k x y) (two k e e))

def squareTerm := lam moveBoundsType fun move =>
  lam (U 0) fun a => lam a fun e => lam (op a) fun m => lam (op a) fun n =>
  lam (aboveJoin a m n) fun lo => lam (capJoin a e n) fun hi =>
  lam (endpoint a e m) fun u =>
  lam (op a) fun k => lam a fun x => lam a fun y => lam (ord m y x) fun h =>
    let f := lam a fun i => two k (two n x i) i
    let b := ap (lam a fun j => two k j y) (three lo x y h)
    let c := ap (lam a fun j => two k j e) (app hi x)
    let v := six move a m y (app f y) (two k x y) (app f e)
    four v (two k e e) b c (two u f y)

def squareType := all (U 0) fun a => all a fun e => all (op a) fun m => all (op a) fun n =>
  arr (aboveJoin a m n) (arr (capJoin a e n) (arr (endpoint a e m) (squareBounds a e m)))

theorem squareChecked : Every .empty (squareTerm 0) (arr moveBoundsType squareType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
