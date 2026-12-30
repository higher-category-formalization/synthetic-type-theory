import FlatParameters.ArrowEndData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace ArrowIdentity
open Script
open SmallPower (call run apply5)

open Derivation.Directed (zero one shape intervalSet eliminate)
def lowerTerm := lam (extType 0) fun ext => lam (qinvType 0) fun q =>
  lam (U 0) fun i => lam i fun o => lam (intervalSet i) fun set =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f => snd (zero ext q o set a b f)

def lowerSpec := arr (extType 0) (arr (qinvType 0)
  (piT (U 0) fun i => piT i fun o => arr (intervalSet i)
    (piT (U 0) fun a => piT (U 0) fun b => piT (arr a b) fun f =>
      eqv (shape a b f (path o o)) a (lam (shape a b f (path o o)) fun z => fst (app (snd z) (refl o))))))

def upperTerm := lam (extType 0) fun ext => lam (qinvType 0) fun q =>
  lam (U 0) fun i => lam i fun o => lam i fun e => lam (U 0) fun empty =>
  lam (arr (path o e) empty) fun apart => lam (eliminate empty) fun emptyRec =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f => snd (one ext q i o e empty apart emptyRec a b f)

def upperSpec := arr (extType 0) (arr (qinvType 0)
  (piT (U 0) fun i => piT i fun o => piT i fun e => piT (U 0) fun empty =>
    arr (arr (path o e) empty) (arr (eliminate empty)
      (piT (U 0) fun a => piT (U 0) fun b => piT (arr a b) fun f =>
        eqv (shape a b f (path e o)) b (lam (shape a b f (path e o)) fst)))))


theorem lowerTermChecked : Every .empty lowerTerm.read lowerSpec.read :=
  verified (t := lowerTerm) (a := lowerSpec) 80 (by unfold derivable; decide +kernel)

theorem upperTermChecked : Every .empty upperTerm.read upperSpec.read :=
  verified (t := upperTerm) (a := upperSpec) 80 (by unfold derivable; decide +kernel)



end ArrowIdentity
end RSTT.FlatParameters.Derivation
