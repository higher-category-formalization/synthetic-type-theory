import FlatParameters.PointProperties
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting


def componentType (n : Nat) := piT (U n) fun a => piT (U n) fun b =>
  arr (isProp a) (arr (isProp b) (isProp (prod a b)))

def component (n : Nat) := lam (U n) fun a => lam (U n) fun b =>
  lam (isProp a) fun f => lam (isProp b) fun g =>
    let t := prod a b
    lam t fun u => split u (lam t fun z => piT t (path z)) (lam a fun x => lam b fun y =>
      let r := pair t x y
      lam t fun v => split v (lam t (path r)) (lam a fun x' => lam b fun y' =>
        let q := pair t x' y
        joinPath n t r q (pair t x' y')
          (ap (lam a fun w => pair t w y) (bin f x x'))
          (ap (lam b fun w => pair t x' w) (bin g y y'))))

theorem componentTyped :
    Every .empty (component 0).read (componentType 0).read :=
  verified (t := component 0) (a := componentType 0) 80 (by unfold derivable; decide +kernel)

end Selection
end RSTT.FlatParameters.Derivation
