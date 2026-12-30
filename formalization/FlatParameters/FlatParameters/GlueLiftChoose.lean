import FlatParameters.GlueLiftAssembly

/-! Arbitrary marked edges, independent of any presentation of the
marking. No choice is used except for the two input selections. -/
namespace RSTT.FlatParameters.Derivation.GlueLift
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (familyMap rows over atEach stable glued glueAt)
set_option maxRecDepth 29000
set_option maxHeartbeats 5300000

def result (i b f g h p r q : Form) := all (glAt f g h q b) (decorated i b f g h p r q)
def selection (s : Form) := frames all fun i b f g h p r =>
  all (arr i (U 0)) fun q => gates i b f g q s all fun _ _ _ =>
  baseInput i b f g h p r all fun _ _ _ =>
  arr (select i b g r) (result i b f g h p r q)
def chooseType := all (arr (U 0) (U 0)) fun s => arr (stable s) (selection s)

def chooseBody := lam encodeType fun enc => lam packageType fun pack =>
  lam Probes.Comparison.etaType fun eta =>
  lam (arr (U 0) (U 0)) fun s => lam (stable s) fun fib =>
  frames lam fun i b f g h p r =>
  lam (arr i (U 0)) fun q => gates i b f g q s lam fun ac sf sg =>
  baseInput i b f g h p r lam fun a d m =>
  lam (select i b g r) fun e => lam (glAt f g h q b) fun z =>
    let y := fst z
    let t := snd z
    let v := app e y
    let raw := six (two enc s fib) i b f g h p
    let first := three (five raw r q ac sf sg) a d m
    let u := three first y v t
    let base := six (six pack i b f g h p) r q y v t u
    let w := glAt f g h q b
    let initial := pair w y t
    let vp := lam (app g b) fun x => arr (app q b) (Form.fiber (app f b) (app h b) x)
    let eqn := three eta (app g b) vp z
    let motive := lam w (decorated i b f g h p r q)
    carry 0 w motive initial base z eqn

def chooseArgs := arr encodeType (arr packageType (arr Probes.Comparison.etaType chooseType))
theorem chooseChecked : Every .empty (chooseBody 0) (chooseArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def choose := Expr.two .app (evaluate (chooseBody 0) encode bundleOp) Probes.Comparison.etaTerm.read
theorem chooseReady : Every .empty choose (chooseType 0) :=
  ((chooseChecked.app encodeReady).app packageReady).app Probes.Comparison.etaTyped

end RSTT.FlatParameters.Derivation.GlueLift
