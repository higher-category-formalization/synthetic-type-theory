import FlatParameters.StartCancel

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Factor.Start
open Script Sorting Selection

def sequence (n : Nat) (b : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script) :=
  b (U n) fun a => b (U n) fun b' => b (U n) fun s => b (U n) fun t =>
  b (U n) fun x => b (U n) fun y => b (U n) fun z =>
  b (arr a s) fun u => b (arr b' t) fun v =>
  b (arr s (arr x y)) fun l => b (arr t (arr y z)) (k a b' s t x y z u v l)
def applyGate (n : Nat) := sequence n lam fun a b _ _ x _ _ u v l r =>
  lam a fun h => lam b fun k => lam x fun e => bin r (app v k) (bin l (app u h) e)
def gateType (n : Nat) := sequence n piT fun a b _ _ x _ z _ _ _ _ => arr a (arr b (arr x z))
theorem applyGateTyped : Every .empty (applyGate 0).read (gateType 0).read :=
  verified (t := applyGate 0) (a := gateType 0) 80 (by unfold derivable; decide +kernel)



end Factor.Start
end RSTT.FlatParameters.Derivation
