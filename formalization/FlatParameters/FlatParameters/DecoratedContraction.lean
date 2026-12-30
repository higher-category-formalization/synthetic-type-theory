import FlatParameters.DecoratedCenter

/-! Every contractible fiber of r remains contractible after pulling the label over its base back to the domain. The comparison uses the same label in both total spaces. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Vertical
open Script Sorting

def pointType (i : Nat) (f : Script) :=
  params i piT fun t b r d z => piT (over t b r d z) (aim f t b r d z)
def pointBody (i : Nat) := lam (decType i) fun f => lam (baseType i f) fun k =>
  params i lam fun t b r d z =>
    let j := project t b r d
    let lift := along t b r d
    let out := full b d
    let target := over t b r d
    lam (target z) fun v => split v (lam (target z) (aim f t b r d z))
      (lam lift fun w => lam (path (app j w) z) fun p =>
        elim i out (app j w) (lam out fun y => lam (path (app j w) y) fun q =>
          aim f t b r d y (pair (target y) w q)) (act k t b r d w) z p)

def pointInputs (i : Nat) := piT (decType i) fun f => arr (baseType i f) (pointType i f)

def liftType (i : Nat) := params i piT fun t b r d z =>
  arr (contractionGoal t r z) (contr (over t b r d z))
def liftBody (i : Nat) := lam (decType i) fun f => lam (pointType i f) fun point =>
  params i lam fun t b r d z =>
    let e := over t b r d z
    lam (contractionGoal t r z) fun h =>
      pair (contr e) (center f t b r d z h) (lam e fun v => bin (act point t b r d z) v h)

def liftInputs (i : Nat) := piT (decType i) fun f => arr (pointType i f) (liftType i)

theorem pointBodyTyped : Every .empty (pointBody 0).read (pointInputs 0).read :=
  verified (t := pointBody 0) (a := pointInputs 0) 80 (by unfold derivable; decide +kernel)

theorem liftBodyTyped : Every .empty (liftBody 0).read (liftInputs 0).read :=
  verified (t := liftBody 0) (a := liftInputs 0) 80 (by unfold derivable; decide +kernel)


def atPoint := bin (pointBody 0) (dec 0) base
def liftProof := bin (liftBody 0) (dec 0) atPoint
theorem atPointTyped : Every .empty atPoint.read (pointType 0 (dec 0)).read :=
  (pointBodyTyped.app decTyped).app baseTyped
theorem liftTyped : Every .empty liftProof.read (liftType 0).read :=
  (liftBodyTyped.app decTyped).app atPointTyped
end Vertical
end RSTT.FlatParameters.Derivation
