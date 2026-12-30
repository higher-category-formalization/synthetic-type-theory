import FlatParameters.StartProjection

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor.Start
open Script Sorting Selection

def statement (s a p t r : Script) :=
  let q := property s p t r
  arr (Selection.compare s a p t r) (arr (lifts s a p t r)
    (eqv (object s q) a (first s p q)))
def result (n : Nat) := parameters n piT statement
def solve (n : Nat) := lam (sufficientType n) fun d => lam (firstType n) fun h =>
  parameters n lam fun s a p t r =>
    let q := property s p t r
    lam (Selection.compare s a p t r) fun e =>
      app (bin (bin h s a) p q) (bin (bin (bin d s a) p t) r e)
def solveArgs (n : Nat) := arr (sufficientType n) (arr (firstType n) (result n))
theorem solveTyped : Every .empty (solve 0).read (solveArgs 0).read :=
  verified (t := solve 0) (a := solveArgs 0) 80 (by unfold derivable; decide +kernel)



def proof := Expr.two .app (shift 0 (app (solve 0) sufficient).read) initial
theorem proofTyped (Γ : Env) : Judges Γ proof (result 0).read := by
  have k : Judges Γ (shift 0 (app (solve 0) sufficient).read)
      ((firstType 0).read.fn (result 0).read) := (solveTyped.app sufficientTyped).closed 0 Γ
  exact k.applyFn (initialTyped Γ)
end Factor.Start
end RSTT.FlatParameters.Derivation
