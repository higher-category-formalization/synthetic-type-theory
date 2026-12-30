import FlatParameters.GlueLiftStart

/-! Lifts in two families along the same line. If h preserves chosen
edges and marked lifts in the target are unique with their specified
source paths, a chosen target lift has compatible lifts in the fibers. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap rows over)
set_option maxRecDepth 24000
set_option maxHeartbeats 4400000

def frames (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind i fun b =>
  bind (arr i (U 0)) fun f => bind (arr i (U 0)) fun g => bind (familyMap i f g) fun h =>
  bind (arr (rows i f) (U 0)) fun p => bind (arr (rows i g) (U 0)) (body i b f g h p)
def marks (i b f p x : Form) :=
  Form.sum (rows i f) fun v => Form.prod (eq (app v b) x) (app p v)
def select (i b f p : Form) := all (app f b) (marks i b f p)
def project (i h v : Form) := lam i fun j => two h j (app v j)
def preserves (i f h p r : Form) :=
  all (rows i f) fun v => arr (app p v) (app r (project i h v))
def unique (i b g r : Form) := all (app g b) fun y => mere (marks i b g r y)

def pullBack (i z : Form) := lam i fun j => fst (app z j)
def sectionsOver (i f h v : Form) := all i fun j => Form.fiber (app f j) (app h j) (app v j)
def selected (i b f g h p y v e z : Form) :=
  Form.sum (sectionsOver i f h v) fun u =>
    let t := lam (app g b) (Form.fiber (app f b) (app h b))
    Form.prod (eq (carry 0 (app g b) t (app v b) (app u b) y e) z)
      (app p (pullBack i u))
def sectionAt (i b f g h p y v z : Form) :=
  selected i b f g h p y (fst v) (fst (snd v)) z

def prerequisites (i b f g h p r : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form) :=
  bind (select i b f p) fun a => bind (preserves i f h p r) fun d =>
  bind (unique i b g r) fun m => bind (app g b) fun y =>
  bind (marks i b g r y) fun v => bind (Form.fiber (app f b) (app h b) y) (body a d m y v)

def compatibility := frames all fun i b f g h p r =>
  prerequisites i b f g h p r all fun _ _ _ y v z => sectionAt i b f g h p y v z

def compare := lam basis fun seed => lam Probes.Comparison.etaType fun eta =>
  frames lam fun i b f g h p r => prerequisites i b f g h p r lam fun a d m y v z =>
    let u := app a (fst z)
    let k := fst u
    let w := project i h k
    let x := app k b
    let e := two (six seed (app f b) (app g b) (app h b) x (fst z) (fst (snd u))) y (snd z)
    let s := fst e
    let marked := pair (marks i b g r y) w
      (pair (Form.prod (eq (app w b) y) (app r w)) s (two d k (snd (snd u))))
    let j := lam i fun l => asFiber (app f l) (app h l) (app k l)
    let t := Form.fiber (app f b) (app h b) y
    let z' := pair t (fst z) (snd z)
    let q := three eta (app f b) (lam (app f b) fun c => eq (two h b c) y) z
    let c := lam (app g b) (Form.fiber (app f b) (app h b))
    let z0 := carry 0 (app g b) c (app w b) (app j b) y s
    let proof := chain 0 t z0 z' z (snd e) q
    let pk := carry 0 (rows i f) p k (snd (snd u)) (pullBack i j)
      (back 0 (rows i f) (pullBack i j) k (unary .eta k))
    let u0 := pair (sectionAt i b f g h p y marked z) j
      (pair (Form.prod (eq z0 z) (app p (pullBack i j))) proof pk)
    let motive := lam (marks i b g r y) fun l => sectionAt i b f g h p y l z
    carry 0 (marks i b g r y) motive marked u0 v (three m y marked v)

def compareArgs := arr basis (arr Probes.Comparison.etaType compatibility)
theorem compareChecked : Every .empty (compare 0) (compareArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def align := evaluate (compare 0) (source 0) Probes.Comparison.etaTerm.read
theorem alignReady : Every .empty align (compatibility 0) :=
  (compareChecked.app sourceReady).app Probes.Comparison.etaTyped

end RSTT.FlatParameters.Derivation.GlueLift
