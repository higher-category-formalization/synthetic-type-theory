import FlatParameters.ConstantReturn

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def localType (n : Nat) := piT (U n) fun a => piT (U n) fun Z =>
  let s := arr a Z
  piT (arr s Z) fun p => piT (U n) fun u => piT (arr u (Selection.boundary s p)) fun r =>
  piT s fun f => arr (Selection.localAt s p u r f) (Selection.localAt s p u r (lam a (app f)))
def localEta (n : Nat) := lam (U n) fun a => lam (U n) fun Z =>
  let s := arr a Z
  lam (arr s Z) fun p => lam (U n) fun u => lam (arr u (Selection.boundary s p)) fun r =>
  lam s fun f => lam (Selection.localAt s p u r f) fun v =>
    let g := lam a (app f)
    transport n s (lam s (Selection.localAt s p u r)) f v g (reversePath n s g f (eta f))
theorem localEtaTyped : Every .empty (localEta 0).read (localType 0).read :=
  verified (t := localEta 0) (a := localType 0) 80 (by unfold derivable; decide +kernel)

end Constant
end RSTT.FlatParameters.Derivation
