import FlatParameters.PromotionInterpolant

/-! A marked boundary is determined by its diagonal. Its common vertex path is retained. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def labeled (s k q x f p l : Form) :=
  pair (Extension.tag s k q x) f (pair (Form.prod (eq (app k f) x) (app q f)) p l)
def forget (s k q g : Form) := lam (Extension.tag s k q (app k g)) fun u =>
  record s s k k (fst u) g (fst (snd u))

def rimParams (bind : Disjunction.Binder)
    (c : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind (U 0) fun s => bind (arr s a) fun k => bind (arr s (U 0)) fun q =>
  bind (Extension.uniqueSide a s k q) fun u =>
  bind s fun f => bind (app q f) fun l => bind s fun w => bind (app q w) fun n =>
  bind s (c a s k q u f l w n)

def fixedRim := rimParams lam fun _ s k q u f l w n g =>
  lam (eq (app k f) (app k g)) fun p => lam (eq (app k w) (app k g)) fun r =>
  let x := app k g
  let y := labeled s k q x f p l
  let z := labeled s k q x w r n
  ap (forget s k q g) (three u x y z)
def fixedType := rimParams all fun _ s k _ _ f _ w _ g =>
  all (eq (app k f) (app k g)) fun p => all (eq (app k w) (app k g)) fun r =>
    eq (record s s k k f g p) (record s s k k w g r)

theorem fixedChecked : Every .empty (fixedRim 0) (fixedType 0) :=
  validate (by unfold accepts; decide +kernel)

def aim (s k f g p w h : Form) := all (eq (app k w) (app k h)) fun r =>
  eq (record s s k k f g p) (record s s k k w h r)
def changeRim := lam fixedType fun recenter =>
  rimParams lam fun a s k q u f l w n g => lam (eq (app k f) (app k g)) fun p =>
  lam s fun h => lam (eq g h) fun e =>
    let t := five (six recenter a s k q u f) l w n g p
    carry 0 s (lam s (aim s k f g p w)) g t h e
def changeType := rimParams all fun _ s k _ _ f _ w _ g =>
  all (eq (app k f) (app k g)) fun p => all s fun h =>
    arr (eq g h) (aim s k f g p w h)

theorem changeChecked : Every .empty (changeRim 0) (arr fixedType changeType 0) :=
  validate (by unfold accepts; decide +kernel)
def changeOp := app changeRim fixedRim
theorem changeReady : Every .empty (changeOp 0) (changeType 0) :=
  changeChecked.app fixedChecked

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
