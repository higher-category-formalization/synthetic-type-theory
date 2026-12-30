import FlatParameters.MarkedPair

/-! Under a nondependent argument, equations involving transport
are precisely sections of the equations on each argument. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 32000
set_option maxHeartbeats 7000000

def functions (q a d : Form) := lam a fun x => arr q (app d x)
def vertical (a d y r x p t : Form) := eq (carry 0 a d y r x p) t
def splitPath (q a d y r x p t : Form) :=
  all q fun u => vertical a d y (app r u) x p (app t u)
def mapPath (q a d y r x p t : Form) := vertical a (functions q a d) y r x p t
def compute (q a d y r x p : Form) := all (arr q (app d x)) fun t =>
  eq (mapPath q a d y r x p t) (splitPath q a d y r x p t)
def transportRule := all (U 0) fun q => all (U 0) fun a => all (arr a (U 0)) fun d =>
  all a fun y => all (arr q (app d y)) fun r =>
    all a fun x => all (eq y x) (compute q a d y r x)
def transportBody := lam byEquiv fun ua => lam Relative.strong fun fe =>
  lam (U 0) fun q => lam (U 0) fun a => lam (arr a (U 0)) fun d =>
  lam a fun y => lam (arr q (app d y)) fun r => lam a fun x => lam (eq y x) fun p =>
    let m := lam a fun z => lam (eq y z) (compute q a d y r z)
    let c := const q (app d y)
    let k := lam (arr q (app d y)) fun t =>
      four ua (eq r t) (Relative.links q r t) (Relative.pointwise q c r t) (four fe q c r t)
    induction 1 a y m k x p
def transportArgs := arr byEquiv (arr Relative.strong transportRule)

theorem transportChecked : Every .empty (transportBody 0) (transportArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def transportOp := evaluate (transportBody 0) (asType 0) strongProof.read
theorem transportReady : Every .empty transportOp (transportRule 0) :=
  (transportChecked.app byEquivReady).app Relative.strongChecked

end RSTT.FlatParameters.Derivation.MarkDistribution
