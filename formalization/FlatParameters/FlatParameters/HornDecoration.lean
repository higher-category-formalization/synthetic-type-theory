import FlatParameters.FactorMarked

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

def extendType (n : Nat) := piT (U n) fun t => piT (U n) fun b => piT (arr t b) fun r =>
  piT (arr b (U n)) fun d => arr (eqv t b r)
    (eqv (Vertical.along t b r d) (Vertical.full b d) (Vertical.project t b r d))
def extendBody (n : Nat) := lam (Vertical.liftType n) fun k =>
  lam (U n) fun t => lam (U n) fun b => lam (arr t b) fun r =>
  lam (arr b (U n)) fun d => lam (eqv t b r) fun e =>
    lam (Vertical.full b d) fun w => app (Vertical.act k t b r d w) (app e (fst w))
def extendArgs (n : Nat) := arr (Vertical.liftType n) (extendType n)
theorem extendBodyTyped : Every .empty (extendBody 0).read (extendArgs 0).read :=
  verified (t := extendBody 0) (a := extendArgs 0) 80 (by unfold derivable; decide +kernel)



def extend := app (extendBody 0) Vertical.liftProof
theorem extendTyped : Every .empty extend.read (extendType 0).read :=
  extendBodyTyped.app Vertical.liftTyped
end Slice
end RSTT.FlatParameters.Derivation
