import FlatParameters.GluingCut

/-! Combining the full extension with the original partial section.
The overlap uses its restriction path and proof irrelevance of Q. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def combine (a x y z p r : Form) :=
  carry 0 a (lam a fun v => eq v z) y r x (back 0 a x y p)

def fromAll (t q b i : Form) := lam (everywhere t q) fun k => app (fst (app b k)) i
def fromFace (t h s i v : Form) :=
  lam (app h i) fun l => two s (pair (total t h) i l) v

def compat (t h q d r s b i v : Form) :=
  lam (everywhere t q) fun k => lam (app h i) fun l =>
    let z := pair (total t h) i l
    let e := ap (lam (rim t h d) fun f => app f z) (snd (app b k))
    let u := app k i
    let p := ap (lam (app q i) (app (app s z))) (three r i u v)
    combine (app d i) (app (fst (app b k)) i) (two s z u) (two s z v) e p

def overlapType := factors all fun t h q d =>
  all (predProp t q) fun _ => all (rim t h (cutAt t q d)) fun s =>
  all (dataAt t h q d s) fun b => all t fun i => all (app q i) fun v =>
    agree (everywhere t q) (app h i) (fromAll t q b i) (fromFace t h s i v)

def overlapTerm := factors lam fun t h q d =>
  lam (predProp t q) fun r => lam (rim t h (cutAt t q d)) fun s =>
  lam (dataAt t h q d s) fun b => lam t fun i => lam (app q i) (compat t h q d r s b i)

theorem overlapChecked : Every .empty (overlapTerm 0) (overlapType 0) :=
  validate (by unfold accepts; decide +kernel)

def tested (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  factors bind fun t h q d => bind (arr t (U 0)) fun w =>
  bind (predProp t h) fun l => bind (predProp t q) fun r => bind (mere (everywhere t q)) fun m =>
  bind (covered t h q w) fun c => bind (localTest t w d) (body t h q d w l r m c)

def atValue (a k t h q d w l r m c j s b i v : Form) :=
  let f := fromAll t q b i
  let g := fromFace t h s i v
  let u := three (six a t h q d r s) b i v
  invoke k (everywhere t q) (app h i) m (app l i) (app w i) (two c i v)
    (app d i) (app j i) f g u

def extendAt (a k t h q d w l r m c j s b : Form) :=
  lam t fun i => lam (app q i) (atValue a k t h q d w l r m c j s b i)

def extendTerm := lam overlapType fun a => lam method fun k =>
  tested lam fun t h q d w l r m c j =>
    lam (rim t h (cutAt t q d)) fun s => lam (dataAt t h q d s) (extendAt a k t h q d w l r m c j s)

def extended := tested all fun t h q d _ _ _ _ _ _ =>
  all (rim t h (cutAt t q d)) fun s => arr (dataAt t h q d s) (flatAt t (cutAt t q d))

theorem extendChecked : Every .empty (extendTerm 0) (arr overlapType (arr method extended) 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
