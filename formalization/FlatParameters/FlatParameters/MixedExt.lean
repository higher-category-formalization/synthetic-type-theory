import FlatParameters.Funext

/-! Family level i, parameter level i+1. The old derivation works
with a smaller motive for transport in the family. -/
namespace RSTT.FlatParameters.Mixed
open TT Derivation Derivation.Script
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

theorem projection :
    Every .empty (projectAt 1 0).read (projectTypeAt 1 0).read :=
  verified (t := projectAt 1 0) (a := projectTypeAt 1 0) 80 (by unfold derivable; decide +kernel)
theorem contractionBody :
    Every .empty (weakBodyAt 1 0).read (weakInputsAt 1 0).read :=
  verified (t := weakBodyAt 1 0) (a := weakInputsAt 1 0) 80 (by unfold derivable; decide +kernel)
theorem extensionBody :
    Every .empty (extBodyAt 1 0).read (extInputsAt 1 0).read :=
  verified (t := extBodyAt 1 0) (a := extInputsAt 1 0) 80 (by unfold derivable; decide +kernel)

def weak (i : Nat) := evaluate (shift i (weakBodyAt 1 0).read)
  (shift (i+1) postProof.read) (shift i (projectAt 1 0).read)

theorem weakTyped (Γ : Env) (i : Nat) :
    Judges Γ (weak i) (weakTypeAt (i+1) i).read := by
  have u : Judges Γ (shift i (weakBodyAt 1 0).read)
      ((postType (i+1)).read.fn ((projectTypeAt (i+1) i).read.fn (weakTypeAt (i+1) i).read)) :=
    contractionBody.closed i Γ
  exact (u.applyFn (postTyped.closed (i+1) Γ)).applyFn (projection.closed i Γ)

def ext (i : Nat) := evaluate (shift i (extBodyAt 1 0).read) (weak i)
  (shift i (based 0).read)

theorem extTyped (Γ : Env) (i : Nat) :
    Judges Γ (ext i) (extTypeAt (i+1) i).read := by
  have u : Judges Γ (shift i (extBodyAt 1 0).read)
      ((weakTypeAt (i+1) i).read.fn ((basedType i).read.fn (extTypeAt (i+1) i).read)) :=
    extensionBody.closed i Γ
  exact (u.applyFn (weakTyped Γ i)).applyFn (basedTyped.closed i Γ)

end RSTT.FlatParameters.Mixed
