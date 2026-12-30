import FlatParameters.GlueLiftEncode

/-! Package the chosen edge in the gluing, with a path in its
actual source fiber, a marked first projection, and the compatible
marked second components for every point of the zero predicate. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap rows over atEach stable glued glueAt)
set_option maxRecDepth 29000
set_option maxHeartbeats 5300000

def glAt (f g h q j : Form) := glued (app f j) (app g j) (app h j) (app q j)
def whole (i f g h q : Form) := all i (glAt f g h q)
def slots (i v : Form) := lam i fun j => snd (app v j)
def decoration (i b f h p r q v : Form) :=
  let y := pullBack i v
  Form.prod (app r y)
    (keeps i b (over i f h y) q (markedOver i f h p y) (slots i v))

def decorated (i b f g h p r q z : Form) :=
  Form.sum (whole i f g h q) fun v =>
    Form.prod (eq (app v b) z) (decoration i b f h p r q v)

def packageType := frames all fun i b f g h p r => all (arr i (U 0)) fun q =>
  endpoints i b f g h r q all fun y v t =>
    arr (output i b (over i f h (fst v)) q (sourceAt b f g h q y v t) (markedOver i f h p (fst v)))
      (decorated i b f g h p r q (pair (glAt f g h q b) y t))

def packageBody := lam paired fun assemble =>
  frames lam fun i b f g h p r => lam (arr i (U 0)) fun q =>
  endpoints i b f g h r q lam fun y v t =>
  lam (output i b (over i f h (fst v)) q (sourceAt b f g h q y v t) (markedOver i f h p (fst v))) fun u =>
    let z := pair (glAt f g h q b) y t
    let line := fst v
    let s := lam i fun j => pair (glAt f g h q j) (app line j) (app (fst u) j)
    let first := pullBack i s
    let k := back 0 (rows i g) first line (unary .eta line)
    let e := carry 0 (rows i g) r line (snd (snd v)) first k
    let m := pair (decoration i b f h p r q s) e (snd (snd u))
    let d := lam (app g b) (Form.fiber (app f b) (app h b))
    let start := six assemble (app g b) d (app q b) (app line b) (app (fst u) b) y
    let path := three start (fst (snd v)) t (fst (snd u))
    pair (decorated i b f g h p r q z) s
      (pair (Form.prod (eq (app s b) z) (decoration i b f h p r q s)) path m)

def packageArgs := arr paired packageType
theorem packageChecked : Every .empty (packageBody 0) (packageArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def bundleOp := Expr.two .app (packageBody 0) joinPair
theorem packageReady : Every .empty bundleOp (packageType 0) := packageChecked.app pairReady

end RSTT.FlatParameters.Derivation.GlueLift
