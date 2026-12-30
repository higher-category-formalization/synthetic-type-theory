import FlatParameters.IdentitySystem

/-! A family with contractible total space represents paths from its base. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def systemType (i : Nat) := piT (U i) fun a =>
  piT (arr a (U i)) fun p => piT a fun x => piT (app p x) fun u =>
    arr (contr (sig a (app p))) (recognized i a p x u)

def systemBody (i : Nat) := lam (pointedType i) fun sec =>
  lam (recognizeType i) fun recognizePoint =>
  lam (U i) fun a => lam (arr a (U i)) fun p => lam a fun x => lam (app p x) fun u =>
  let d := sig a (app p)
  lam (contr d) fun c =>
    let w := app (app (app (app (app sec d) c) (encFamily i a p x u))
      (pair d x u)) (encBase i a p x u)
    app (app (app (app (app recognizePoint a) p) x) u) w

def systemInputs (i : Nat) := arr (pointedType i) (arr (recognizeType i) (systemType i))

theorem systemBodyTyped :
    Every .empty (systemBody 0).read (systemInputs 0).read :=
  verified (t := systemBody 0) (a := systemInputs 0) 80 (by unfold derivable; decide +kernel)

def systemProof := app (app (systemBody 0) (sectionAt 0)) (recognize 0)

theorem systemTyped : Every .empty systemProof.read (systemType 0).read :=
  (systemBodyTyped.app sectionAtTyped).app recognizeTyped

theorem identitySystem (Γ : Env) (i : Nat) :
    Judges Γ (shift i systemProof.read) (systemType i).read := systemTyped.closed i Γ

end RSTT.FlatParameters.Derivation
