import FlatParameters.CutLattice

namespace RSTT.FlatParameters.Derivation.CutComposition
open TT TT.Form TT.Induction Disjunction Horn Relative.Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Pointwise computation at 0, 1 and j∨i. Compare the order
proofs in the sigma type, not just their first projections. -/

def bounds (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  lattice bind fun a m n s d r cm cn ab =>
  bind a fun b => bind a fun e => bind (lowerBound a b m) fun v =>
  bind (topMeet a e m) fun u => bind a (body a m n s d r cm cn ab b e v u)

def cutZero :=
  lam compareType fun c =>
  bounds lam fun a m _ s d r _ _ _ b _ v _ i =>
    three (six c a m r i (two m b i) (below a m s d i b)) b (app v i) (app v i)

def cutOne :=
  lam compareType fun c =>
  bounds lam fun a m _ s d r _ _ _ _ e _ u i =>
    three (six c a m r i (two m e i) (below a m s d i e)) i (app u i) (app d i)

def cutJoin :=
  lam compareType fun c => lam aboveType fun h =>
  bounds lam fun a m n s d r cm cn ab _ _ _ _ i => lam a fun j =>
    let z := two n j i
    let p := five (six h a m n s d r) cm cn ab i j
    three (six c a m r i (two m z i) (below a m s d i z)) i p (app d i)

def zeroType := bounds all fun a m _ s d _ _ _ _ b _ v _ i =>
  eq (two (cut a m s d) b i) (bottom a b m v i)
def oneType := bounds all fun a m _ s d _ _ _ _ _ e _ _ i =>
  eq (two (cut a m s d) e i) (endpt a m d i)
def joinType := bounds all fun a m n s d _ _ _ _ _ _ _ _ i =>
  all a fun j => eq (two (cut a m s d) (two n j i) i) (endpt a m d i)

def joinInputs := arr compareType (arr aboveType joinType)

theorem zeroChecked : Every .empty (cutZero 0) (arr compareType zeroType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem oneChecked : Every .empty (cutOne 0) (arr compareType oneType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem joinChecked : Every .empty (cutJoin 0) (joinInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def zeroOp := Expr.two .app (cutZero 0) (Segment.compare 0).read
def oneOp := Expr.two .app (cutOne 0) (Segment.compare 0).read
def joinOp := evaluate (cutJoin 0) (Segment.compare 0).read (above 0)

theorem zeroReady : Every .empty zeroOp (zeroType 0) :=
  zeroChecked.app compareChecked
theorem oneReady : Every .empty oneOp (oneType 0) :=
  oneChecked.app compareChecked
theorem joinReady : Every .empty joinOp (joinType 0) :=
  (joinChecked.app compareChecked).app aboveChecked

end RSTT.FlatParameters.Derivation.CutComposition
