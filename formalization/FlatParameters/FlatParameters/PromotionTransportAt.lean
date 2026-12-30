import FlatParameters.PromotionStagesAt

/-! Transport the given triangle from the intermediate point to the right. The same operator is used on the first row. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def horizontal (a m d : Form) :=
  all a fun j => all a fun i => all a fun y =>
  arr (ord m y i) (arr (two d y j) (two d i j))
def stationaryAt (a d r n : Form) :=
  all a fun j => all a fun i => all (two d i j) fun x => eq (five n j i i (app r i) x) x
def interpolate (a m n z : Form) :=
  lam a fun i => lam a fun j => lam a fun y =>
  between lam m i j y fun v w => five n j i y w (three z y j v)
def acrossBottom (a b m v n z : Form) :=
  lam a fun i => lam a fun j => lam (ord m j i) fun p =>
    five n b i j p (three z j b (app v j))

def setting (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (op a) fun m => bind (reflexive a m) fun r =>
  bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (domain a) fun d => bind (horizontal a m d) fun n =>
  bind (stationaryAt a d r n) fun s => bind (pathSystem a m d) (k a b e m r v w d n s)

def interpolateTerm := setting lam fun a _ _ m _ _ _ _ n _ z => interpolate a m n z
def interpolateType := setting all fun a _ _ m _ _ _ d _ _ _ => through a m d

def lastTerm := lam triangleExtType fun ext =>
  setting lam fun a _ _ m r _ _ d n s z =>
    let f := last a m r (interpolate a m n z)
    let v := lam a fun i => lam a fun j => lam (ord m j i) fun p =>
      three s j i (three z i j p)
    six ext a m d f z v
def lastType := setting all fun a _ _ m r _ _ _ n _ z =>
  eq (last a m r (interpolate a m n z)) z

theorem interpolationChecked : Every .empty (interpolateTerm 0) (interpolateType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem lastChecked : Every .empty (lastTerm 0) (arr triangleExtType lastType 0) :=
  validate (by unfold accepts; decide +kernel)

def lastOp := Expr.two .app (lastTerm 0) extOp
theorem lastReady : Every .empty lastOp (lastType 0) := lastChecked.app extReady

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
