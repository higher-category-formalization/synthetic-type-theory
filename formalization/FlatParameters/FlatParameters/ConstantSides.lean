import FlatParameters.ConstantReturn

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def evalAt (z e h : Script) := lam z fun x => bin h x e
def sidesType (n : Nat) := piT (U n) fun a => piT (U n) fun t =>
  piT (arr a t) fun f => piT (arr a t) fun d => piT (U n) fun Z =>
  piT (U n) fun z => piT (arr z (arr a Z)) fun read => piT (arr t Z) fun u =>
  piT z fun v => piT z fun w => piT z fun x => piT z fun y => piT a fun b =>
  arr (Inverses.agree a f u (app read v)) (arr (Inverses.agree a d u (app read w))
  (arr (path v x) (arr (path w y) (arr (Inverses.constant a (app read y) (bin read x b))
    (Inverses.closedFace a t f d Z (app read x) (bin read x b))))))
def sides (n : Nat) := lam (U n) fun a => lam (U n) fun t =>
  lam (arr a t) fun f => lam (arr a t) fun d => lam (U n) fun Z =>
  lam (U n) fun z => lam (arr z (arr a Z)) fun read => lam (arr t Z) fun u =>
  lam z fun v => lam z fun w => lam z fun x => lam z fun y => lam a fun b =>
  lam (Inverses.agree a f u (app read v)) fun F => lam (Inverses.agree a d u (app read w)) fun G =>
  lam (path v x) fun p => lam (path w y) fun q =>
  lam (Inverses.constant a (app read y) (bin read x b)) fun j =>
    let along := fun face A B h e i => joinPath n Z (app u (app face i)) (bin read A i)
      (bin read B i) (app h i) (ap (evalAt z i read) e)
    let first := lam a (along f v x F p)
    let last := lam a fun i => joinPath n Z (app u (app d i)) (bin read y i)
      (bin read x b) (along d w y G q i) (app j i)
    let both := prod (Inverses.agree a f u (app read x)) (Inverses.cap a d u (bin read x b))
    pair (Inverses.closedFace a t f d Z (app read x) (bin read x b)) u (pair both first last)
theorem sidesTyped : Every .empty (sides 0).read (sidesType 0).read :=
  verified (t := sides 0) (a := sidesType 0) 80 (by unfold derivable; decide +kernel)

end Constant
end RSTT.FlatParameters.Derivation
