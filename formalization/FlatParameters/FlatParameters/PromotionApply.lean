import FlatParameters.PromotionTransportSide

/-! Reduction of reconstruction to one comparison on the bottom row. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def pathRule (a b e m r v w : Form) :=
  all (domain a) fun d => all (through a m d) fun u =>
    arr (detection a b e m d) (all (two d e b) fun x =>
      arr (throughMiddle a b e u v w x)
        (eq (first a m r u) (last a m r u)))

def geometry (a b e m r v d n z : Form) :=
  arr (detection a b e m d) (arr (agreesBelow a b m v n z)
    (eq (first a m r (interpolate a m n z)) z))

def applyAt := lam getType fun tip => lam lastType fun stop =>
  setting lam fun a b e m r v w d n s z =>
  lam (pathRule a b e m r v w) fun identify =>
  lam (detection a b e m d) fun test => lam (agreesBelow a b m v n z) fun p =>
    let pack := fun f => five (six f a b e m r v) w d n s z
    let u := interpolate a m n z
    let k := five identify d u test (three z e b (app v e)) (app (pack tip) p)
    chain 0 (pathSystem a m d) (first a m r u) (last a m r u) z k (pack stop)

def applyType := setting all fun a b e m r v w d n _ z =>
  arr (pathRule a b e m r v w) (geometry a b e m r v d n z)
def applyArgs := arr getType (arr lastType applyType)

theorem applyChecked : Every .empty (applyAt 0) (applyArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def applyOp := evaluate (applyAt 0) (getOp 0) lastOp
theorem applyReady : Every .empty applyOp (applyType 0) :=
  (applyChecked.app getChecked).app lastReady

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
