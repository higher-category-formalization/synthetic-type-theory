import FlatParameters.RelativeInterval

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! Compare a triangle with a map of one coordinate. On the
constant edge, normalize the supplied family at the corner. -/

def axis (left : Bool) (z : Form) := if left then fst (snd z) else fst z
def axisMap (left : Bool) (a m y : Form) :=
  lam (tri a m) fun z => app y (axis left z)

def knownL (left : Bool) (a b m v f y : Form) :=
  if left then endPaths a (compose a f (lower a b m v)) (app y b)
  else all a fun i => eq (app f (app (lower a b m v) i)) (app y i)
def knownR (left : Bool) (a e m w f y : Form) :=
  if left then all a fun j => eq (app f (app (upper a e m w) j)) (app y j)
  else endPaths a (compose a f (upper a e m w)) (app y e)

def axisArgs (bind : Disjunction.Binder) (left : Bool)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun f => bind (arr a t) fun y =>
  bind (knownL left a b m v f y) fun l =>
  bind (knownR left a e m w f y) (body a b e m s v w r t seg f y l)

def prepare (left : Bool) :=
  lam normalizeType fun z =>
  axisArgs lam left fun a b e m _ v w _ t _ f y l k =>
    if left then six z a e t (compose a f (lower a b m v)) (app y b) l
    else six z a b t (compose a f (upper a e m w)) (app y e) k

def prepareType (left : Bool) :=
  axisArgs all left fun a b e m _ v w _ _ _ f y _ _ =>
    let g := axisMap left a m y
    if left then flex a (lower a b m v) e f g else flex a (upper a e m w) b f g

def prepareRaw (left : Bool) :=
  axisArgs all left fun a b e m _ v w _ _ _ f y _ _ =>
    let i := if left then e else b
    let g := compose a f (if left then lower a b m v else upper a e m w)
    let z := app y (if left then b else e)
    all (eq (app g i) z) fun d => sum (endPaths a g z) fun h => eq (app h i) d

def prepareInputs (left : Bool) := arr normalizeType (prepareRaw left)
theorem prepareLeftChecked : Every .empty (prepare true 0) (prepareInputs true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem prepareRightChecked : Every .empty (prepare false 0) (prepareInputs false 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative.Shift
