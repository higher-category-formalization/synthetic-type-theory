import FlatParameters.RelativeAdjust

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Complete the fourth side of a square and impose the computed
value on an adjustable path family. -/

def squareAt (a x y u v p q l r : Form) :=
  eq (chain 0 a x y v l q) (chain 0 a x u v p r)
def chooseLeft (a x y u v p q : Form) :=
  all (eq u v) fun r => sum (eq x y) fun l => squareAt a x y u v p q l r
def chooseRight (a x y u v p q : Form) :=
  all (eq x y) fun l => sum (eq u v) fun r => squareAt a x y u v p q l r

def squareArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun x => bind a fun y => bind a fun u => bind a fun v =>
  bind (eq x u) fun p => bind (eq y v) (body a x y u v p)

def completeLeft :=
  squareArgs lam fun a x y u v p q =>
    let m := lam a fun w => lam (eq y w) (chooseLeft a x y u w p)
    let d := lam (eq u y) fun r =>
      let l := chain 0 a x u y p r
      pair (sum (eq x y) fun k => squareAt a x y u y p (refl y) k r) l (refl l)
    induction 0 a y m d v q

def completeRight :=
  squareArgs lam fun a x y u v p q =>
    let m := lam a fun w => lam (eq x w) fun e => chooseRight a x y w v e q
    let d := lam (eq x y) fun l =>
      let r := chain 0 a x y v l q
      pair (sum (eq x v) fun k => squareAt a x y x v (refl x) q l k) r (Seam.prepend a x v r)
    induction 0 a x m d u p

def completeLeftType := squareArgs all chooseLeft
def completeRightType := squareArgs all chooseRight

theorem completeLeftChecked : Every .empty (completeLeft 0) (completeLeftType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem completeRightChecked : Every .empty (completeRight 0) (completeRightType 0) :=
  validate (by unfold accepts; decide +kernel)

def adjustable (a i d : Form) :=
  all (app d i) fun x => sum (Induction.sections a d) fun f => eq (app f i) x

def impose :=
  lam (U 0) fun a => lam a fun i => lam (arr a (U 0)) fun d =>
  lam (arr (app d i) (U 0)) fun p => lam (adjustable a i d) fun s =>
  lam (sum (app d i) (app p)) fun z =>
    let l := app s (fst z)
    let q := back 0 (app d i) (app (fst l) i) (fst z) (snd l)
    let m := sum (Induction.sections a d) fun f => app p (app f i)
    pair m (fst l) (carry 0 (app d i) p (fst z) (snd z) (app (fst l) i) q)

def imposeType :=
  all (U 0) fun a => all a fun i => all (arr a (U 0)) fun d =>
  all (arr (app d i) (U 0)) fun p => arr (adjustable a i d)
    (arr (sum (app d i) (app p)) (sum (Induction.sections a d) fun f => app p (app f i)))

theorem imposeChecked : Every .empty (impose 0) (imposeType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative
