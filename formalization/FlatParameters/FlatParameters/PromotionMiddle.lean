import FlatParameters.PromotionTransportAt

/-! Transport of a local lift along the rest of its own row gives the last vertex comparison. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def flatRow (a b m v z : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun _ => three z i b (app v i)
def agreesBelow (a b m v n z : Form) :=
  eq (acrossBottom a b m v n z) (flatRow a b m v z)
def sourceRow (a b m d : Form) :=
  all a fun i => all a fun j => arr (ord m j i) (two d i b)

def evalAt := lam (U 0) fun a => lam a fun b => lam a fun e => lam (op a) fun m =>
  lam (upperBound a e m) fun w => lam (domain a) fun d =>
  let t := sourceRow a b m d
  lam t fun f => lam t fun g => lam (eq f g) fun p =>
  lam a fun i => ap (lam t fun k => three k e i (app w i)) p
def evalType := all (U 0) fun a => all a fun b => all a fun e => all (op a) fun m =>
  all (upperBound a e m) fun w => all (domain a) fun d =>
  let t := sourceRow a b m d
  all t fun f => all t fun g => arr (eq f g)
    (all a fun i => eq (three f e i (app w i)) (three g e i (app w i)))

theorem evalChecked : Every .empty (evalAt 0) (evalType 0) :=
  validate (by unfold accepts; decide +kernel)

def getMiddle := lam evalType fun act => setting lam fun a b e m _ v w d n _ z =>
  two (six act a b e m w d) (acrossBottom a b m v n z) (flatRow a b m v z)
def getType := setting all fun a b e m _ v w _ n _ z =>
  arr (agreesBelow a b m v n z)
    (throughMiddle a b e (interpolate a m n z) v w (three z e b (app v e)))

def getRaw := setting all fun a b e m _ v w _ n _ z =>
  arr (agreesBelow a b m v n z) (all a fun i =>
    eq (three (acrossBottom a b m v n z) e i (app w i)) (three (flatRow a b m v z) e i (app w i)))

theorem getRawChecked : Every .empty (getMiddle 0) (arr evalType getRaw 0) :=
  validate (by unfold accepts; decide +kernel)
theorem getTypeChecked : Every .empty (getType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem getBeta : Conv (getRaw 0) (getType 0) := by
  iterate 13 apply Conv.bind (.refl _)
  exact ((conversion _ _ 70).get (by decide +kernel)).down
def getOp := app getMiddle evalAt
theorem getChecked : Every .empty (getOp 0) (getType 0) :=
  (getRawChecked.app evalChecked).conv getTypeChecked getBeta

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
