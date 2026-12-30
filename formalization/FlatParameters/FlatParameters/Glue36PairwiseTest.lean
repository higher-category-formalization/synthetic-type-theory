import FlatParameters.Glue36PairwiseEta

/-! Marking preservation follows by testing lines specified by separate coordinates. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT Script
namespace Lines
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def sectionOf (i a : Script) := piT i fun j => app a j
def predicates (i : Script) := piT (arr i (U 0)) fun a => arr (sectionOf i a) (U 0)
def acts (s a b : Script) := piT s fun z => arr (app a z) (app b z)
def marks (i m a b h : Script) :=
  piT (sectionOf i a) fun t => arr (app (app m a) t)
    (app (app m b) (lam i fun j => app (app h j) (app t j)))
def onLine (i m a b h v : Script) :=
  let pull := fun c => lam i fun j => app c (app v j)
  marks i m (pull a) (pull b) (pull h)
def checkLine (i m x a b h v k : Script) :=
  let pull := fun c => lam i fun j => app c (pair (base x i) (app v j) (app k j))
  marks i m (pull a) (pull b) (pull h)
def byPairs (i m x a b h : Script) := piT (arr i x) fun v => piT (arr i i) fun k =>
  checkLine i m x a b h v k
def allLines (i m s a b h : Script) := piT (arr i s) fun v => onLine i m a b h v
def data (n : Nat) (r : Script → (Script → Script) → Script)
    (d : Script → Script → Script → Script → Script → Script → Script) :=
  r (U 0) fun i => r (predicates i) fun m => r (U n) fun x =>
  let s := base x i
  r (arr s (U 0)) fun a => r (arr s (U 0)) fun b => r (acts s a b) (d i m x a b)
def statement (n : Nat) := data n piT fun i m x a b h =>
  arr (byPairs i m x a b h) (allLines i m (base x i) a b h)
def reduction (n : Nat) := lam (condition n) fun test => data n lam fun i m x a b h =>
  lam (byPairs i m x a b h) fun d =>
    let motive := lam (arr i (base x i)) (onLine i m a b h)
    app (app (app (app test i) x) motive) d
def parameters (n : Nat) := arr (condition n) (statement n)
theorem zero : Every .empty (reduction 0).read (parameters 0).read :=
  verified (t:=reduction 0) (a:=parameters 0) 120 (by unfold derivable; decide +kernel)
theorem one : Every .empty (reduction 1).read (parameters 1).read :=
  verified (t:=reduction 1) (a:=parameters 1) 120 (by unfold derivable; decide +kernel)
def test (n : Nat) := Expr.two .app (reduction n).read (operator n)
theorem testTyped (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1) :
    Judges Γ (test n) (statement n).read := by
  have h := operatorTyped Γ n hn
  rcases hn with rfl|rfl
  · exact (zero.closed 0 Γ).app h
  · exact (one.closed 0 Γ).app h
end Lines

end RSTT.FlatParameters.Derivation.Glue36
