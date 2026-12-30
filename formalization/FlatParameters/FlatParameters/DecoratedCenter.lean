import FlatParameters.DecoratedFiber

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def act (f t b r d z : Script) := app (bin (bin f t b) r d) z
def center (f t b r d z h : Script) := app (act f t b r d z) (fst h)
def normalize (f t b r d : Script) :=
  let j := project t b r d
  piT t fun x => piT (app d (app r x)) fun u =>
    let w := pair (along t b r d) x u
    let z := app j w
    let intro := pair (fiberT t r (app r x)) x (refl (app r x))
    path (app (act f t b r d z) intro) (pair (over t b r d z) w (refl z))
def dataType (i : Nat) (f : Script) :=
  piT (U i) fun t => piT (U i) fun b => piT (arr t b) fun r =>
    piT (arr b (U i)) (normalize f t b r)

def normalForm (i : Nat) :=
  lam (U i) fun t => lam (U i) fun b => lam (arr t b) fun r =>
    lam (arr b (U i)) fun d => lam t fun x => lam (app d (app r x)) fun u =>
      let w := pair (along t b r d) x u
      let z := app (project t b r d) w
      refl (pair (over t b r d z) w (refl z))

def contractionGoal (t r z : Script) := contr (fiberT t r (fst z))
def aim (f t b r d z v : Script) :=
  piT (contractionGoal t r z) fun h => path (center f t b r d z h) v
def baseResult (f t b r d w : Script) :=
  let z := app (project t b r d) w
  aim f t b r d z (pair (over t b r d z) w (refl z))
def baseType (i : Nat) (f : Script) := piT (U i) fun t => piT (U i) fun b =>
  piT (arr t b) fun r => piT (arr b (U i)) fun d =>
    piT (along t b r d) (baseResult f t b r d)

def baseProof (i : Nat) := lam (decType i) fun f => lam (dataType i f) fun norm =>
  lam (U i) fun t => lam (U i) fun b => lam (arr t b) fun r =>
  lam (arr b (U i)) fun d =>
    let v := along t b r d
    lam v fun w => split w (lam v (baseResult f t b r d)) (lam t fun x =>
      lam (app d (app r x)) fun u =>
        let a := pair v x u
        let z := app (project t b r d) a
        let s := pair (fiberT t r (app r x)) x (refl (app r x))
        let k := act f t b r d z
        lam (contractionGoal t r z) fun h =>
          let m := bin (bin (bin norm t b) r d) x u
          joinPath i (over t b r d z) (app k (fst h)) (app k s)
            (pair (over t b r d z) a (refl z)) (ap k (app (snd h) s)) m)

def baseInputs (i : Nat) := piT (decType i) fun f => arr (dataType i f) (baseType i f)
def sameType (i : Nat) := piT (U i) fun t => piT (U i) fun b => piT (arr t b) fun r =>
  piT (arr b (U i)) fun d => piT t fun x => piT (app d (app r x)) fun u =>
    let w := pair (along t b r d) x u
    let z := app (project t b r d) w
    let v := pair (over t b r d z) w (refl z)
    path v v
def normalType (i : Nat) := dataType i (dec i)

theorem normalFormTyped : Every .empty (normalForm 0).read (sameType 0).read :=
  verified (t := normalForm 0) (a := sameType 0) 80 (by unfold derivable; decide +kernel)

def level (i : Nat) := U (i+1)
theorem normalTypeTyped : Every .empty (normalType 0).read (level 0).read :=
  verified (t := normalType 0) (a := level 0) 80 (by unfold derivable; decide +kernel)

theorem baseProofTyped : Every .empty (baseProof 0).read (baseInputs 0).read :=
  verified (t := baseProof 0) (a := baseInputs 0) 80 (by unfold derivable; decide +kernel)


theorem beta : Every .empty (normalForm 0).read (normalType 0).read :=
  normalFormTyped.conv normalTypeTyped ((conversion _ _ 110).get (by decide +kernel)).down

def base := bin (baseProof 0) (dec 0) (normalForm 0)
theorem baseTyped : Every .empty base.read (baseType 0 (dec 0)).read :=
  (baseProofTyped.app decTyped).app beta
end Vertical
end RSTT.FlatParameters.Derivation
