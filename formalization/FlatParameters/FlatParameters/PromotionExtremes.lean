import FlatParameters.PromotionLengths

/-! The extreme parameter values give the constant and identity lines. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

open Relative.Lattice (bottomJoin topMeet)

def atZero := lam GluingHorn.fe fun ext => frame lam fun a b _ m n =>
  lam (bottomJoin a b n) fun w => lam (lowerBound a b m) fun v =>
    let h := lam a fun i =>
      chain 0 a (two n b (two m b i)) (two m b i) b (app w (two m b i)) (app v i)
    five ext a (constLine a a) (app (initial a b m n) b) (constLine a b) h

def atOne := lam GluingHorn.fe fun ext => frame lam fun a b e m n =>
  lam (bottomJoin a b n) fun w => lam (topMeet a e m) fun v =>
    let h := lam a fun i =>
      chain 0 a (two n b (two m e i)) (two m e i) i (app w (two m e i)) (app v i)
    five ext a (constLine a a) (app (initial a b m n) e) (ident a) h

def zeroType := frame all fun a b _ m n =>
  arr (bottomJoin a b n) (arr (lowerBound a b m) (eq (app (initial a b m n) b) (constLine a b)))
def oneType := frame all fun a b e m n =>
  arr (bottomJoin a b n) (arr (topMeet a e m) (eq (app (initial a b m n) e) (ident a)))

theorem zeroChecked : Every .empty (atZero 0) (arr GluingHorn.fe zeroType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem oneChecked : Every .empty (atOne 0) (arr GluingHorn.fe oneType 0) :=
  validate (by unfold accepts; decide +kernel)

def zeroOp := Expr.two .app (atZero 0) extProof.read
def oneOp := Expr.two .app (atOne 0) extProof.read
theorem zeroReady : Every .empty zeroOp (zeroType 0) := zeroChecked.app GluingHorn.feTyped
theorem oneReady : Every .empty oneOp (oneType 0) := oneChecked.app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.Promotion.Corners
