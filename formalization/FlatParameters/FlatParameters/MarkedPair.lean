import FlatParameters.DistributeAssoc
import FlatParameters.DistributeSwap
import FlatParameters.PairPaths

/-! A row of matching equations at a pair. Each equation retains its
own first-component path, including all the transport data. -/
namespace RSTT.FlatParameters.Derivation.MarkDistribution
open TT TT.Form TT.Induction Disjunction Distribute
set_option maxRecDepth 34000
set_option maxHeartbeats 8600000

def mark (w a x : Form) := Form.sum a fun y => arr w (eq y x)
def follows (w a d x t y h r : Form) := all w fun i =>
  eq (carry 0 a d y r x (app h i)) t
def under (w a d x t y h : Form) := Form.sum (app d y) (follows w a d x t y h)
def dependent (w a d x t : Form) :=
  Form.sum (mark w a x) fun z => under w a d x t (fst z) (snd z)
def original (w a d x t : Form) :=
  mark w (PairPaths.total a d) (PairPaths.put a d x t)
def inputs (b : Disjunction.Binder) (body : Form → Form → Form → Form → Form → Form) :=
  b (U 0) fun w => b (U 0) fun a => b (arr a (U 0)) fun d =>
    b a fun x => b (app d x) (body w a d x)
def pre (w a d x t y r : Form) := arr w (PairPaths.paths a d y x r t)
def post (w a d x t y r : Form) := Form.sum (arr w (eq y x)) fun h => follows w a d x t y h r
def identify := inputs all fun w a d x t =>
  all a fun y => all (app d y) fun r => eq (pre w a d x t y r) (post w a d x t y r)
def identifyBody := lam byEquiv fun ua => lam (PairPaths.statement 0) fun split =>
  lam (change all) fun vary => lam law fun dist => inputs lam fun w a d x t =>
  lam a fun y => lam (app d y) fun r =>
    let p := PairPaths.paths a d y x r t
    let q := PairPaths.code a d y x r t
    let e := four ua p q (PairPaths.encode 0 a d y x r t) (six split a d y x r t)
    let h := four vary w (const w p) (const w q) (const w e)
    let k := three dist w (const w (eq y x))
      (const w (lam (eq y x) fun l => eq (carry 0 a d y r x l) t))
    chain 1 (U 0) (arr w p) (arr w q) (post w a d x t y r) h k
def identifyArgs := arr byEquiv (arr (PairPaths.statement 0) (arr (change all) (arr law identify)))

theorem identifyChecked : Every .empty (identifyBody 0) (identifyArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def identifyOp := evaluate (evaluate (identifyBody 0) (asType 0) (PairPaths.proof 0)) onPi lawOp
theorem identifyTyped (Γ : Env) : Judges Γ identifyOp (identify 0) := by
  have h : Judges Γ (.two .app (identifyBody 0) (asType 0))
      (arr (PairPaths.statement 0) (arr (change all) (arr law identify)) 0) :=
    (identifyChecked.app byEquivReady).closed 0 Γ
  exact ((h.app (PairPaths.proofTyped0 Γ)).app (piTyped Γ)).app (lawTyped Γ)

end RSTT.FlatParameters.Derivation.MarkDistribution
