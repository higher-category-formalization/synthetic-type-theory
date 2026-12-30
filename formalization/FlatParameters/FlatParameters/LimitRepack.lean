import FlatParameters.LimitStage

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

open LocalFamilies

def repackAlong (a t p w : Script) :=
  packAlong a t p (lam a fun i => fst (app w i)) (lam a fun i => snd (app w i))

def repackType (n : Nat) := piT (U n) fun a => piT (U n) fun t => piT (arr a (arr t (U n))) fun p =>
  piT (totalRows a t p) fun w => path (repackAlong a t p w) w

def repackBody := lam (extType 0) fun ext => lam repTarget fun law =>
  lam (U 0) fun a => lam (U 0) fun t => lam (arr a (arr t (U 0))) fun p =>
  lam (totalRows a t p) fun w =>
    let k := bin ext a (lam a fun i => object t (app p i))
    app (bin k (repackAlong a t p w) w) (lam a fun i => app (bin law t (app p i)) (app w i))
def repackInputs := arr (extType 0) (arr repTarget (repackType 0))

theorem repackBodyTyped : Every .empty repackBody.read repackInputs.read :=
  verified (t := repackBody) (a := repackInputs) 80 (by unfold derivable; decide +kernel)

def repath := bin repackBody extProof repTerm
theorem repathTyped : Every .empty repath.read (repackType 0).read :=
  (repackBodyTyped.app funext).app repChecked

end Limits
end RSTT.FlatParameters.Derivation
