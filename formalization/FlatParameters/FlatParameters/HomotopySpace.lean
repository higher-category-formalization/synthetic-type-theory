import FlatParameters.SectionsTotal

/-! The space of dependent functions equipped with a homotopy from a
fixed one is contractible. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def homSpace (a p f : Script) := sig (piT a (app p)) (hom a f)
def homSpaceType (i : Nat) := piT (U i) fun a => piT (arr a (U i)) fun p =>
  piT (piT a (app p)) fun f => contr (homSpace a p f)

def homSpaceBody (i : Nat) := lam (collectType i) fun rearrangePair =>
  lam (weakType i) fun weak => lam (basedType i) fun singletonSpace =>
  lam (U i) fun a => lam (arr a (U i)) fun p =>
  lam (piT a (app p)) fun f =>
  let r := lam a fun x => lam (app p x) (path (app f x))
  let w := app (app (app weak a) (lam a fun x => point (app p x) (app f x)))
    (lam a fun x => app (app singletonSpace (app p x)) (app f x))
  app (app (app (app rearrangePair a) p) r) w

def homSpaceInputs (i : Nat) :=
  arr (collectType i) (arr (weakType i) (arr (basedType i) (homSpaceType i)))

theorem homSpaceBodyTyped :
    Every .empty (homSpaceBody 0).read (homSpaceInputs 0).read :=
  verified (t := homSpaceBody 0) (a := homSpaceInputs 0) 80 (by unfold derivable; decide +kernel)

def homSpaceProof := app (app (app (homSpaceBody 0) collectProof) weakProof) (based 0)

theorem homSpaceTyped : Every .empty homSpaceProof.read (homSpaceType 0).read :=
  ((homSpaceBodyTyped.app collectTyped).app weakFunext).app basedTyped

end RSTT.FlatParameters.Derivation
