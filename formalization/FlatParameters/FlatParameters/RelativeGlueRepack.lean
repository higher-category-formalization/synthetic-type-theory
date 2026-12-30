import FlatParameters.RelativeGlueStage

/-! The dependent-index version of LimitRepack. The family T varies
with the point of the indexing shape. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

namespace RelativeGluing
open Limits (rows pull relativeAt inverse counit unit)
open Script Sorting

open LocalFamilies

def repackAlong (a t p w : Script) :=
  packAlong a t p (lam a fun i => fst (app w i)) (lam a fun i => snd (app w i))

def repackType (n : Nat) := piT (U n) fun a => piT (arr a (U n)) fun t => piT (piT a fun i => arr (app t i) (U n)) fun p =>
  piT (totalRows a t p) fun w => path (repackAlong a t p w) w

def repackBody := lam (extType 0) fun ext => lam repTarget fun law =>
  lam (U 0) fun a => lam (arr a (U 0)) fun t => lam (piT a fun i => arr (app t i) (U 0)) fun p =>
  lam (totalRows a t p) fun w =>
    let k := bin ext a (lam a fun i => object (app t i) (app p i))
    app (bin k (repackAlong a t p w) w) (lam a fun i => app (bin law (app t i) (app p i)) (app w i))
def repackInputs := arr (extType 0) (arr repTarget (repackType 0))

theorem repackBodyTyped : Every .empty repackBody.read repackInputs.read :=
  verified (t := repackBody) (a := repackInputs) 80 (by unfold derivable; decide +kernel)

def repath := bin repackBody extProof repTerm
theorem repathTyped : Every .empty repath.read (repackType 0).read :=
  (repackBodyTyped.app funext).app repChecked

end RelativeGluing
end RSTT.FlatParameters.Derivation
