import FlatParameters.GlobalAssemble

/-! Specialize the abstract criterion to a line in a large base and every square extending it. The retraction uses the typed function eta path. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 30000
set_option maxHeartbeats 7400000

namespace GlobalHorn
open Script Sorting
open GlobalChoice

def line (i : Script) := arr i (U 0)
def plane (i : Script) := arr i (line i)
def sections (i m : Script) := piT i (app m)
def row (i o w : Script) := lam i fun z => bin w z o
def repeatOn (i u : Script) := lam i fun z => lam i fun _ => app u z
def localInput (i : Script) := piT (line i) fun m => arr (sections i m) (U 0)
def squareInput (i o : Script) := piT (plane i) fun w => arr (sections i (row i o w)) (U 0)
def localMere (i p : Script) := piT (line i) fun m => GlobalChoice.unique (sections i m) (app p m)
def fixedMere (i o t : Script) :=
  piT (plane i) fun w => GlobalChoice.unique (sections i (row i o w)) (app t w)
def repeated (i _o p t : Script) := piT (line i) fun m =>
  implies (sections i m) (app t (repeatOn i m)) (app p m)
def alongSquare (i o p t w : Script) :=
  implies (sections i (row i o w)) (app p (row i o w)) (app t w)
def trace (i h u : Script) := lam i fun z => app h (app u z)
def diagram (i h z : Script) := lam i fun j => lam i fun k => app h (bin z j k)
def lines (i x : Script) := arr i x
def squares (i x : Script) := arr i (lines i x)
def starts (i o x h : Script) := lam (lines i x) fun u => app h (app u o)
def edges (i x h : Script) := lam (lines i x) fun u => sections i (trace i h u)
def ev (i o x h : Script) := lam (lines i x) fun u =>
  lam (sections i (trace i h u)) fun f => app f o
def lTest (i x h p : Script) := lam (lines i x) fun u => app p (trace i h u)
def tTest (i x h t : Script) := lam (squares i x) fun z => app t (diagram i h z)
def first (i o x : Script) := lam (squares i x) (row i o)
def again (i x : Script) := lam (lines i x) (repeatOn i)

def choicesAt (i o x h q : Script) :=
  piT (lines i x) fun u =>
    let m := trace i h u
    piT (app m o) fun y => sig (sections i m) fun f =>
      prod (path (app f o) y) (bin q u f)
def glob (i o x h t : Script) := globalTest (lines i x) (edges i x h)
  (squares i x) (first i o x) (tTest i x h t)
def comparisonAt (i o x h p t : Script) :=
  let a := choicesAt i o x h (lTest i x h p)
  let b := choicesAt i o x h (glob i o x h t)
  arr (arr a (piT (squares i x) fun z => alongSquare i o p t (diagram i h z))) (equiv a b)

def inputs (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U 0) fun i => bind i fun o => bind (localInput i) fun p => bind (squareInput i o) fun t =>
  bind (localMere i p) fun hp => bind (fixedMere i o t) fun ht =>
  bind (repeated i o p t) fun d => bind (U 1) fun x => bind (arr x (U 0)) (act i o p t hp ht d x)
def applyRule := lam criterion fun convert =>
  inputs lam fun i o p t hp ht d x h =>
    let b := lines i x
    let s := edges i x h
    let c := squares i x
    let r := first i o x
    let cp := bin (bin (bin convert b s) (lTest i x h p) c) r (tTest i x h t)
    let e := lam b fun u => reversePath 1 b (app r (app (again i x) u)) u (eta u)
    let k := bin (bin cp (starts i o x h) (ev i o x h)) (again i x) e
    let w := app k (lam b fun u => app d (trace i h u))
    bin w (lam b fun u => app hp (trace i h u)) (lam c fun z => app ht (diagram i h z))
def rule := inputs piT fun i o p t _ _ _ x h => comparisonAt i o x h p t
def args := arr criterion rule
theorem applyRuleChecked : Every .empty applyRule.read args.read :=
  verified (t:=applyRule) (a:=args) 80 (by unfold derivable; decide +kernel)

def theoremOp := Expr.two .app applyRule.read assembleAt
theorem ruleTyped (Γ : Env) : Judges Γ theoremOp rule.read :=
  (applyRuleChecked.closed 0 Γ).app (criterionTyped Γ)

end GlobalHorn
end RSTT.FlatParameters.Derivation
