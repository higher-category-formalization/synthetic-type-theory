import FlatParameters.GluingChoiceLaws

/-! Restrictions to the face predicate H and to a further cut Q.
The cover of Q is tested locally. Its two branches are H and the
assertion that Q holds on the entire domain. -/
namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000

def total (t h : Form) := sum t (app h)
def flatAt (t d : Form) := all t (app d)
def rim (t h d : Form) := all (total t h) fun z => app d (fst z)
def restr (t h d : Form) := lam (flatAt t d) fun s => lam (total t h) fun z => app s (fst z)
def orthogonal (t h d : Form) := isEquiv (flatAt t d) (rim t h d) (restr t h d)
def cutAt (t q d : Form) := lam t fun i => arr (app q i) (app d i)

def predProp (t q : Form) := all t fun i => mere (app q i)
def everywhere (t q : Form) := all t (app q)
def covered (t h q w : Form) :=
  all t fun i => arr (app q i) (arr (app w i) (either (everywhere t q) (app h i)))
def localTest (t w d : Form) := all t fun i => TT.localAt (app w i) (app d i)

def onFull (t h s k : Form) :=
  lam (total t h) fun z => two s z (app k (fst z))
def dataAt (t h q d s : Form) :=
  all (everywhere t q) fun k => Form.fiber (flatAt t d) (restr t h d) (onFull t h s k)
def select (t h q s e : Form) :=
  lam (everywhere t q) fun k => fst (app e (onFull t h s k))

def canonical (t h q d s : Form) :=
  lam (everywhere t q) fun k =>
    let f := lam t fun i => two s i (app k i)
    let r := restr t h d
    pair (Form.fiber (flatAt t d) r (app r f)) f (refl (app r f))

def factors (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form) :=
  bind (U 0) fun t => bind (arr t (U 0)) fun h => bind (arr t (U 0)) fun q =>
  bind (arr t (U 0)) (body t h q)

def canonType := factors all fun t h q d =>
  let a := cutAt t q d
  all (flatAt t a) fun s => dataAt t h q d (app (restr t h a) s)

def canonTerm := factors lam fun t h q d =>
  lam (flatAt t (cutAt t q d)) (canonical t h q d)

theorem canonChecked : Every .empty (canonTerm 0) (canonType 0) :=
  validate (by unfold accepts; decide +kernel)

def centerType := factors all fun t h q d =>
  all (orthogonal t h d) fun e => all (rim t h (cutAt t q d)) fun s =>
    all (dataAt t h q d s) (eq (select t h q s e))

def centerTerm := lam fe fun ext => factors lam fun t h q d =>
  lam (orthogonal t h d) fun e => lam (rim t h (cutAt t q d)) fun s =>
  lam (dataAt t h q d s) fun b =>
    let u := lam (everywhere t q) fun k =>
      Form.fiber (flatAt t d) (restr t h d) (onFull t h s k)
    let l := lam (everywhere t q) fun k => app (snd (app e (onFull t h s k))) (app b k)
    five ext (everywhere t q) u (select t h q s e) b l

theorem centerChecked : Every .empty (centerTerm 0) (arr fe centerType 0) :=
  validate (by unfold accepts; decide +kernel)

def apexType := all (U 0) fun t => all (arr t (U 0)) fun q =>
  arr (predProp t q) (mere (everywhere t q))

def apexTerm := lam fe fun ext => lam (U 0) fun t => lam (arr t (U 0)) fun q =>
  lam (predProp t q) fun r => lam (everywhere t q) fun x => lam (everywhere t q) fun y =>
    five ext t q x y (lam t fun i => three r i (app x i) (app y i))

theorem apexChecked : Every .empty (apexTerm 0) (arr fe apexType 0) :=
  validate (by unfold accepts; decide +kernel)

def pairRule := all (U 0) fun t => all (arr t (U 0)) fun h =>
  let a := total t h
  all (arr a (U 0)) fun m => arr (all t fun i => all (app h i) fun x => app m (pair a i x))
    (all a (app m))

section
open Script

def pairElim := Script.lam (Script.U 0) fun t =>
  Script.lam (Script.arr t (Script.U 0)) fun h =>
    let a := sig t (Script.app h)
    Script.lam (Script.arr a (Script.U 0)) fun m =>
      Script.lam (piT t fun i => piT (Script.app h i) fun x => Script.app m (Script.pair a i x))
      fun k => Script.lam a fun z => split z m k

theorem pairChecked : Every .empty pairElim.read (pairRule 0) :=
  certified (g := .empty) (t := pairElim 0) 80 (by decide +kernel)
end

end RSTT.FlatParameters.Derivation.GluingHorn
