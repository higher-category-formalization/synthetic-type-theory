import FlatParameters.Fiber38Cells
import FlatParameters.Fiber38Cases

/-! The relevant covers are fibers of the readout.
Their propositionality is exactly the assumed embedding. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def uniqueRecords (i l r t d m : Form) :=
  emb (arr i t) triple (read i l r t d m)
def conclusion (i l r t d m : Form) := all t fun a => all t fun b =>
  emb (paths i l r t a b) (maps d a b) (image i l r t d m a b)
def combine := params all fun i l r t d m =>
  arr (uniqueRecords i l r t d m) (all (sections i l r t d m) fun g =>
    arr (extensionType i l r t d m g) (conclusion i l r t d m))
def combineBody := lam criterion fun test => lam casesType fun cases =>
  params lam fun i l r t d m =>
  lam (uniqueRecords i l r t d m) fun u => lam (sections i l r t d m) fun g =>
    lam (extensionType i l r t d m g) fun w => lam t fun a => lam t fun b =>
    let x := paths i l r t a b
    let y := maps d a b
    let j := five test x y (image i l r t d m a b) (liftType i l r t d m a b) (two g a b)
    let v := lam y fun f => app u (record (app d a) (app d b) f)
    let s := two (six cases i l r t a b) (lam x (enough i l r t d m g a b)) (two w a b)
    two j v s

def combineInputs := arr criterion (arr casesType combine)
theorem combineChecked : Every .empty (combineBody 0) (combineInputs 0) :=
  validate (by unfold accepts; decide +kernel)
def combineOp := evaluate (combineBody 0) criterionOp casesOp
theorem combineTyped : Every .empty combineOp (combine 0) :=
  (combineChecked.app criterionTyped).app casesTyped
end RSTT.FlatParameters.Derivation.Fiber38
