import FlatParameters.RelativeInput

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Use locality for horn inclusion with the section just constructed. -/

def trace (a b e m f g h : Form) :=
  extension (shape a b e m) (tri a m) (lam (shape a b e m) fst) f g h

def traceArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m _ => bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun f => bind (arr (tri a m) t) fun g =>
  bind (onHorn a b e m (equality a m f g)) (body a b e m t seg f g)

def onTrace :=
  lam restrictedType fun k =>
  traceArgs lam fun a b e m t seg f g h =>
    let r := shape a b e m
    two (six k r (tri a m) (lam r fst) t seg f) g h

def traceType := traceArgs all fun a b e m _ _ f g h => trace a b e m f g h
theorem traceChecked : Every .empty (onTrace 0) (arr restrictedType traceType 0) :=
  validate (by unfold accepts; decide +kernel)

def traceOp := Expr.two .app (onTrace 0) restrictOp
theorem traceReady : Every .empty traceOp (traceType 0) :=
  traceChecked.app restrictReady

end RSTT.FlatParameters.Derivation.Relative
