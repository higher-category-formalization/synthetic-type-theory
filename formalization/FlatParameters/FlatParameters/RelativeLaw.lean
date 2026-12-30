import FlatParameters.RelativeCorner
import FlatParameters.RelativePatch
import FlatParameters.RelativeRestriction

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Paths on the two edges with a specified common-corner square. -/

def equality (a m f g : Form) := lam (tri a m) fun z => eq (app f z) (app g z)
def rim (a u f g : Form) := all a fun i => eq (app f (app u i)) (app g (app u i))

def corner (a b e m v w r t f g l k : Form) :=
  let x := app (lower a b m v) e
  let y := app (upper a e m w) b
  let z := four r b e (app v e) (app w b)
  eq (chain 0 t (app f x) (app g x) (app g y) (app l e) (ap (Seam.alongOrder a b e m g) z))
    (chain 0 t (app f x) (app f y) (app g y) (ap (Seam.alongOrder a b e m f) z) (app k b))

def pathArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (U 0) fun t => bind (arr (tri a m) t) fun f =>
  bind (arr (tri a m) t) fun g =>
  bind (rim a (lower a b m v) f g) fun l => bind (rim a (upper a e m w) f g) fun k =>
  bind (corner a b e m v w r t f g l k) (body a b e m s v w r t f g l k)

def witnessed :=
  lam fromSquareType fun d =>
  pathArgs lam fun a b e m _ v w r t f g l k h =>
    let q := four r b e (app v e) (app w b)
    let u := six d (ord m b e) t (Seam.alongOrder a b e m f) (Seam.alongOrder a b e m g)
      (app v e) (app l e)
    four u (app w b) q (app k b) h

def witnessedType := pathArgs all fun a b e m _ v w r _ f g l k _ =>
  atCorner b e m v w r (curryD a m (equality a m f g)) l k

theorem witnessedChecked : Every .empty (witnessed 0) (arr fromSquareType witnessedType 0) :=
  validate (by unfold accepts; decide +kernel)

def witnessedOp := app witnessed fromSquare
theorem witnessedReady : Every .empty (witnessedOp 0) (witnessedType 0) :=
  witnessedChecked.app fromSquareChecked

end RSTT.FlatParameters.Derivation.Relative
