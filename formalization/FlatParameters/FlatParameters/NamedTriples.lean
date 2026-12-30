import FlatParameters.SingletonMap

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace NamedArrows
namespace Triples
open Script
open SmallPower (call run apply5)

def ends (y : Script) := sig y fun _ => y
def ops (y : Script) := arr y (arr y (U 0))
def value (p t : Script) := call t (fst p) (snd p)
def rel (y t : Script) := lam (ends y) fun p => value p t
def space (y t : Script) := sig (ends y) (app (rel y t))
def again (y t w : Script) := pair (space y t)
  (pair (ends y) (fst (fst w)) (snd (fst w))) (snd w)
def statement (y t w : Script) := path (again y t w) w
def principle := piT (U 0) fun y => piT (ops y) fun t =>
  piT (space y t) (statement y t)
def prove := lam (U 0) fun y => lam (ops y) fun t => lam (space y t) fun w =>
  let m := lam (space y t) (statement y t)
  let v := fun e h => pair (space y t) e h
  let s := lam (ends y) fun e => piT (app (rel y t) e) fun h => app m (v e h)
  let base := lam y fun u => lam y fun z =>
    let e := pair (ends y) u z
    lam (call t u z) fun h => refl (v e h)
  split w m (lam (ends y) fun e => split e s base)

theorem proveChecked : Every .empty prove.read principle.read :=
  verified (t := prove) (a := principle) 80 (by unfold derivable; decide +kernel)



end Triples
end NamedArrows
end RSTT.FlatParameters.Derivation
