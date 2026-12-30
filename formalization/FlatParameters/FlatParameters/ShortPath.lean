import FlatParameters.ArrowLines
import FlatParameters.StartCancel

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Arrow
open Script Sorting

def composePath (x f g p : Script) :=
  path (ap (Factor.twice x f g) p) (ap g (ap f p))
def composePathType (n : Nat) :=
  piT (U n) fun x => piT (U n) fun y => piT (U n) fun z =>
  piT (arr x y) fun f => piT (arr y z) fun g =>
  piT x fun l => piT x fun r => piT (path l r) (composePath x f g)
def pathBody (n : Nat) :=
  lam (U n) fun x => lam (U n) fun y => lam (U n) fun z =>
  lam (arr x y) fun f => lam (arr y z) fun g =>
  lam x fun l => lam x fun r => lam (path l r) fun p =>
    let m := lam x fun v => lam (path l v) (composePath x f g)
    elim n x l m (refl (refl (app g (app f l)))) r p
theorem pathBodyTyped : Every .empty (pathBody 0).read (composePathType 0).read :=
  verified (t := pathBody 0) (a := composePathType 0) 80 (by unfold derivable; decide +kernel)



end Arrow
end RSTT.FlatParameters.Derivation
