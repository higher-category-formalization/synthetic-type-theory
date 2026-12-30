import FlatParameters.GluingOverlap

/-! Each extension agrees with the supplied section along the face.
A section that already extends canonically is recovered. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 4600000

def pointRight (a k : Form) := tested all fun t h q d w l r m c j =>
  all (rim t h (cutAt t q d)) fun s => all (dataAt t h q d s) fun b =>
  all t fun i => all (app q i) fun v => all (app h i) fun x =>
    eq (atValue a k t h q d w l r m c j s b i v)
      (app (fromFace t h s i v) x)

def viaRight := lam overlapType fun a => lam method fun k => lam (atRight k) fun u =>
  tested lam fun t h q d w l r m c j =>
    lam (rim t h (cutAt t q d)) fun s => lam (dataAt t h q d s) fun b =>
    lam t fun i => lam (app q i) fun v =>
      let f := fromAll t q b i
      let g := fromFace t h s i v
      let p := three (six a t h q d r s) b i v
      invoke u (everywhere t q) (app h i) m (app l i) (app w i) (two c i v)
        (app d i) (app j i) f g p

def viaRightType := all overlapType fun a => all method fun k => arr (atRight k) (pointRight a k)

theorem viaRightChecked : Every .empty (viaRight 0) (viaRightType 0) :=
  validate (by unfold accepts; decide +kernel)

def comparison (t q r f i v : Form) :=
  lam (everywhere t q) fun b => ap (lam (app q i) (app (app f i))) (three r i (app b i) v)

def fromSection (t q f i : Form) :=
  lam (everywhere t q) fun b => two f i (app b i)

def rawPoint (k : Form) := tested all fun t h q d w l r m c j =>
  all (flatAt t (cutAt t q d)) fun f => all t fun i => all (app q i) fun v =>
    let a := everywhere t q
    let p := app h i
    let x := two f i v
    eq (invoke k a p m (app l i) (app w i) (two c i v) (app d i) (app j i)
      (fromSection t q f i) (const p x) (common a p (comparison t q r f i v))) x

def viaConst := lam method fun k => lam (atConst k) fun u =>
  tested lam fun t h q d w l r m c j =>
    lam (flatAt t (cutAt t q d)) fun f => lam t fun i => lam (app q i) fun v =>
      four (six u (everywhere t q) (app h i) m (app l i) (app w i) (two c i v))
        (app d i) (app j i) (fromSection t q f i) (two f i v)
      |> fun z => app z (comparison t q r f i v)

def viaConstType := all method fun k => arr (atConst k) (rawPoint k)

theorem viaConstChecked : Every .empty (viaConst 0) (viaConstType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
