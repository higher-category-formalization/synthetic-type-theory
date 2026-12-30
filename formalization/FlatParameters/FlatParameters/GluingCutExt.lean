import FlatParameters.GluingOverlap

/-! Function extensionality on the cut and on its restriction to
the face. The face argument is a dependent pair. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def equalAt (t q f g : Form) :=
  all t fun i => all (app q i) fun v => eq (two f i v) (two g i v)

def fullExtType := factors all fun t _ q d =>
  let a := flatAt t (cutAt t q d)
  all a fun f => all a fun g => arr (equalAt t q f g) (eq f g)

def fullExtTerm := lam fe fun ext => factors lam fun t _ q d =>
  let a := cutAt t q d
  lam (flatAt t a) fun f => lam (flatAt t a) fun g => lam (equalAt t q f g) fun u =>
    five ext t a f g (lam t fun i =>
      five ext (app q i) (const (app q i) (app d i)) (app f i) (app g i) (app u i))

theorem fullExtChecked : Every .empty (fullExtTerm 0) (arr fe fullExtType 0) :=
  validate (by unfold accepts; decide +kernel)

def equalFace (t h q f s : Form) :=
  all t fun i => all (app q i) fun v => all (app h i) fun x =>
    eq (two f i v) (two s (pair (total t h) i x) v)

def faceExtType := factors all fun t h q d =>
  let a := cutAt t q d
  all (flatAt t a) fun f => all (rim t h a) fun s =>
    arr (equalFace t h q f s) (eq (app (restr t h a) f) s)

def pairwiseType := all (U 0) fun t => all (arr t (U 0)) fun h =>
  let b := total t h
  all (arr b (U 0)) fun a => all (flatAt b a) fun f => all (flatAt b a) fun g =>
    arr (all t fun i => all (app h i) fun l =>
      let z := pair b i l
      eq (app f z) (app g z)) (eq f g)

def pairwiseTerm := lam fe fun ext => lam pairRule fun cases =>
  lam (U 0) fun t => lam (arr t (U 0)) fun h =>
  let b := total t h
  lam (arr b (U 0)) fun a => lam (flatAt b a) fun f => lam (flatAt b a) fun g =>
    lam (all t fun i => all (app h i) fun l =>
      let z := pair b i l
      eq (app f z) (app g z)) fun u =>
    let m := lam b fun z => eq (app f z) (app g z)
    five ext b a f g (four cases t h m u)

theorem pairwiseChecked : Every .empty (pairwiseTerm 0) (arr fe (arr pairRule pairwiseType) 0) :=
  validate (by unfold accepts; decide +kernel)

def onPairs (t h f s : Form) :=
  all t fun i => all (app h i) fun x => eq (app f i) (app s (pair (total t h) i x))

def atPairsType := factors all fun t h q d =>
  let a := cutAt t q d
  all (flatAt t a) fun f => all (rim t h a) fun s =>
    arr (equalFace t h q f s) (onPairs t h f s)

def atPairsTerm := lam fe fun ext => factors lam fun t h q d =>
  let a := cutAt t q d
  lam (flatAt t a) fun f => lam (rim t h a) fun s => lam (equalFace t h q f s) fun u =>
  lam t fun i => lam (app h i) fun x =>
    let z := pair (total t h) i x
    let j := lam (app q i) fun v => three u i v x
    five ext (app q i) (const (app q i) (app d i)) (app f i) (app s z) j

theorem atPairsChecked : Every .empty (atPairsTerm 0) (arr fe atPairsType 0) :=
  validate (by unfold accepts; decide +kernel)

def faceExtTerm := lam pairwiseType fun cases => lam atPairsType fun p =>
  factors lam fun t h q d =>
  let a := cutAt t q d
  let b := total t h
  lam (flatAt t a) fun f => lam (rim t h a) fun s => lam (equalFace t h q f s) fun u =>
    let k := app (six p t h q d f s) u
    six cases t h (lam b fun z => app a (fst z)) (app (restr t h a) f) s k

theorem faceExtChecked : Every .empty (faceExtTerm 0) (arr pairwiseType (arr atPairsType faceExtType) 0) :=
  validate (by unfold accepts; decide +kernel)

def closeType := factors all fun t h q d =>
  let a := cutAt t q d
  all (orthogonal t h d) fun e => all (flatAt t a) fun f =>
    let s := app (restr t h a) f
    all (dataAt t h q d s) fun b => all (arr (dataAt t h q d s) (flatAt t a)) fun g =>
    arr (equalAt t q (app g b) f) (eq (app g (select t h q s e)) f)

def alignType := all (U 0) fun x => all (U 0) fun y => all (arr x y) fun g =>
  all x fun u => all x fun v => all y fun z =>
    arr (eq u v) (arr (eq (app g v) z) (eq (app g u) z))

def alignTerm := lam (U 0) fun x => lam (U 0) fun y => lam (arr x y) fun g =>
  lam x fun u => lam x fun v => lam y fun z =>
    lam (eq u v) fun p => lam (eq (app g v) z) fun r =>
      chain 0 y (app g u) (app g v) z (ap g p) r

theorem alignChecked : Every .empty (alignTerm 0) (alignType 0) :=
  validate (by unfold accepts; decide +kernel)

def closeTerm := lam alignType fun l => lam fullExtType fun ext => lam centerType fun pick =>
  factors lam fun t h q d =>
  let a := cutAt t q d
  lam (orthogonal t h d) fun e => lam (flatAt t a) fun f =>
    let s := app (restr t h a) f
    lam (dataAt t h q d s) fun b => lam (arr (dataAt t h q d s) (flatAt t a)) fun g =>
    lam (equalAt t q (app g b) f) fun v =>
      let u := app (six pick t h q d e s) b
      let r := app (six ext t h q d (app g b) f) v
      two (six l (dataAt t h q d s) (flatAt t a) g (select t h q s e) b f) u r

def closeArgs := arr alignType (arr fullExtType (arr centerType closeType))

theorem closeChecked : Every .empty (closeTerm 0) (closeArgs 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.GluingHorn
