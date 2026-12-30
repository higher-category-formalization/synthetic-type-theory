import FlatParameters.PromotionRim

/-! Two triangles with local bottom edges agree once their diagonals agree. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def allEqual := lam (U 0) fun t => lam (contr t) fun v => lam t fun x => lam t fun y =>
  chain 0 t x (fst v) y (back 0 t (fst v) x (app (snd v) x)) (app (snd v) y)
def fromCenter := all (U 0) fun t => arr (contr t) (mere t)
theorem centerChecked : Every .empty (allEqual 0) (fromCenter 0) :=
  validate (by unfold accepts; decide +kernel)
def cancel := lam fromCenter fun c => lam (U 0) fun t => lam (U 0) fun b => lam (arr t b) fun r =>
  lam t fun x => lam t fun y => lam (contr (Form.fiber t r (app r y))) fun v =>
  lam (eq (app r x) (app r y)) fun p =>
    let f := Form.fiber t r (app r y)
    let z := pair f x p
    let w := pair f y (refl (app r y))
    ap (lam f fst) (four c f v z w)
def cancelType := all (U 0) fun t => all (U 0) fun b => all (arr t b) fun r =>
  all t fun x => all t fun y => arr (contr (Form.fiber t r (app r y)))
    (arr (eq (app r x) (app r y)) (eq x y))
theorem cancelChecked : Every .empty (cancel 0) (arr fromCenter cancelType 0) :=
  validate (by unfold accepts; decide +kernel)

def rimOn (s k t f g p : Form) := lam t fun z => record s s k k (app f z) (app g z) (app p z)
def fiberParams (bind : Disjunction.Binder)
    (c : Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun s => bind (arr s a) fun k => bind (arr s (U 0)) fun q =>
  bind (Extension.uniqueSide a s k q) fun u =>
  bind (U 0) fun t => bind (arr t s) fun f => bind (arr t s) fun g =>
  bind (all t fun z => eq (app k (app f z)) (app k (app g z))) fun p =>
  bind t fun x => bind t fun y =>
  bind (app q (app f x)) fun l => bind (app q (app f y)) fun n =>
  bind (eq (app g x) (app g y)) fun e =>
  let r := rimOn s k t f g p
  bind (contr (Form.fiber t r (app r y))) (c a s k q u t f g p x y l n e r)
def byDiagonal := lam changeType fun change => lam cancelType fun inj =>
  fiberParams lam fun a s k q u t f g p x y l n e r v =>
    let h := six change a s k q u (app f x)
    let i := six h l (app f y) n (app g x) (app p x) (app g y)
    app (six inj t (edges s s k k) r x y v) (two i e (app p y))
def diagonalLaw := fiberParams all fun _ _ _ _ _ _ _ _ _ x y _ _ _ _ _ => eq x y

theorem byDiagonalChecked : Every .empty (byDiagonal 0) (arr changeType (arr cancelType diagonalLaw) 0) :=
  validate (by unfold accepts; decide +kernel)

def diagonalOp := two byDiagonal changeOp (app cancel allEqual)
theorem diagonalReady : Every .empty (diagonalOp 0) (diagonalLaw 0) :=
  (byDiagonalChecked.app changeReady).app (cancelChecked.app centerChecked)

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
