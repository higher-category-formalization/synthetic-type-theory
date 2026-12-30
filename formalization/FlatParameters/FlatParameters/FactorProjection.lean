import FlatParameters.FactorDiagonal
import FlatParameters.FactorCompose
import FlatParameters.FactorMarked

/-! The long-edge projection of the marked triangles is an equivalence from pointed uniqueness and a section. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor
open Script Sorting Selection

def long (s p t r : Script) :=
  twice (source s p t r) (side s p t r) (readDiag s p (property s p t r))
def statement (s a p t r : Script) :=
  arr (Selection.compare s a p t r) (arr (lifts s a p t r)
    (eqv (source s p t r) s (long s p t r)))
def result (n : Nat) := parameters n piT statement
def solve (n : Nat) := lam (decoratedType n) fun m => lam (sufficientType n) fun d =>
  lam (diagType n) fun h => lam (composeType n) fun c =>
  parameters n lam fun s a p t r =>
    let k := fun u => app (bin (bin u s a) p t) r
    let q := property s p t r
    lam (Selection.compare s a p t r) fun e =>
    lam (lifts s a p t r) fun w =>
      let l := bin (bin (bin h s a) p q) (app (k d) e) w
      let op := bin (bin c (source s p t r) (marked s p q)) s (side s p t r)
      app (bin op (readDiag s p q) (k m)) l
def finalArgs (n : Nat) := arr (diagType n) (arr (composeType n) (result n))
def solveArgs (n : Nat) := arr (decoratedType n) (arr (sufficientType n) (finalArgs n))
theorem solveTyped : Every .empty (solve 0).read (solveArgs 0).read :=
  verified (t := solve 0) (a := solveArgs 0) 80 (by unfold derivable; decide +kernel)



def byMaps := bin (solve 0) decorated sufficient
theorem byMapsTyped : Every .empty byMaps.read (finalArgs 0).read :=
  (solveTyped.app decoratedTyped).app sufficientTyped
def proof := evaluate (shift 0 byMaps.read) diagonal composite
theorem proofTyped (Γ : Env) : Judges Γ proof (result 0).read := by
  have k : Judges Γ (shift 0 byMaps.read)
      ((diagType 0).read.fn ((composeType 0).read.fn (result 0).read)) := byMapsTyped.closed 0 Γ
  exact (k.applyFn (diagonalTyped Γ)).applyFn (compositeTyped Γ)
end Factor
end RSTT.FlatParameters.Derivation
