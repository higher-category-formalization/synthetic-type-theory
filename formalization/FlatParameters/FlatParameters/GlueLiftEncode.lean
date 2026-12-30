import FlatParameters.GlueLiftGate
import FlatParameters.GlueLiftPair

/-! The comparison and the gate rule together give compatible
second components over the selected target lift. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap rows over atEach stable)
set_option maxRecDepth 27000
set_option maxHeartbeats 4600000

def markedOver (i f h p v : Form) := lam (sectionsOver i f h v) fun z => app p (pullBack i z)
def sourceAt (b f g h q y v t : Form) :=
  let w := lam (app g b) (Form.fiber (app f b) (app h b))
  lam (app q b) fun o => lam (Form.fiber (app f b) (app h b) (app (fst v) b)) fun z =>
    eq (carry 0 (app g b) w (app (fst v) b) z y (fst (snd v))) (app t o)

def gates (i b f g q s : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form) :=
  bind (access i b q s) fun ac => bind (atEach i s f) fun sf => bind (atEach i s g) (body ac sf)
def baseInput (i b f g h p r : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form) :=
  bind (select i b f p) fun a => bind (preserves i f h p r) fun d =>
  bind (unique i b g r) (body a d)
def endpoints (i b f g h r q : Form) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form) :=
  bind (app g b) fun y => bind (marks i b g r y) fun v =>
  bind (arr (app q b) (Form.fiber (app f b) (app h b) y)) (body y v)

def encodeType := all (arr (U 0) (U 0)) fun s => arr (stable s)
  (frames all fun i b f g h p r =>
  all (arr i (U 0)) fun q => gates i b f g q s all fun _ _ _ =>
  baseInput i b f g h p r all fun _ _ _ => endpoints i b f g h r q all fun y v t =>
    output i b (over i f h (fst v)) q (sourceAt b f g h q y v t) (markedOver i f h p (fst v)))

def encodeBody := lam compatibility fun cmp => lam gateRule fun gt =>
  lam (arr (U 0) (U 0)) fun s => lam (stable s) fun fib =>
  frames lam fun i b f g h p r =>
  lam (arr i (U 0)) fun q => gates i b f g q s lam fun ac sf sg =>
  baseInput i b f g h p r lam fun a d m => endpoints i b f g h r q lam fun y v t =>
    let c := app (six cmp i b f g h p) r
    let given := lam (app q b) fun o => six c a d m y v (app t o)
    let u := lam i fun j =>
      six fib (app f j) (app g j) (app h j) (app sf j) (app sg j) (app (fst v) j)
    let z := six gt i b (over i f h (fst v)) q s (sourceAt b f g h q y v t)
    four z (markedOver i f h p (fst v)) ac u given

def encodeArgs := arr compatibility (arr gateRule encodeType)
theorem encodeChecked : Every .empty (encodeBody 0) (encodeArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def encode := evaluate (encodeBody 0) align (gateTerm 0)
theorem encodeReady : Every .empty encode (encodeType 0) :=
  (encodeChecked.app alignReady).app gateChecked

end RSTT.FlatParameters.Derivation.GlueLift
