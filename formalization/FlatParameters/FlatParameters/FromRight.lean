import FlatParameters.FunctionFiber
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def fromRight (i : Nat) := lam (functionFiberType i) fun fibers =>
  lam (U i) fun x => lam (U i) fun a => lam (U i) fun b =>
  lam (arr a b) fun f => lam (arr x b) fun g =>
  app (app (app (app (app fibers (arr x a)) x) b) (post x a f)) g
def fromRightInputs (i : Nat) := arr (functionFiberType i) (fromRightType i)

theorem fromRightTyped :
    Every .empty (fromRight 0).read (fromRightInputs 0).read :=
  verified (t := fromRight 0) (a := fromRightInputs 0) 80 (by unfold derivable; decide +kernel)

def rightSide (i : Nat) := Expr.two .app (shift i (fromRight 0).read) (functionProof i)
theorem rightSideTyped (Γ : Env) (i : Nat) :
    Judges Γ (rightSide i) (fromRightType i).read := by
  have t : Judges Γ (shift i (fromRight 0).read)
      ((functionFiberType i).read.fn (fromRightType i).read) := fromRightTyped.closed i Γ
  exact t.applyFn (functionTyped Γ i)

end RSTT.FlatParameters.Derivation
