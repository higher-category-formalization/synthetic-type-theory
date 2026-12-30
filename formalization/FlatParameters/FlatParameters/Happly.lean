import FlatParameters.HomotopySpace
import FlatParameters.Recognition

/-! Strong dependent function extensionality by recognition of the
homotopy family. The specified map computes pointwise at reflexivity. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def happly (i : Nat) (a p f g : Script) :=
  let d := piT a (app p)
  encodePath i d (lam d (hom a f)) f (lam a fun x => refl (app f x)) g

def strongType (i : Nat) := piT (U i) fun a => piT (arr a (U i)) fun p =>
  let d := piT a (app p)
  piT d fun f => piT d fun g => eqv (path f g) (hom a f g) (happly i a p f g)

def strongBody (i : Nat) := lam (systemType i) fun inductionSystem =>
  lam (homSpaceType i) fun pointwise =>
  lam (U i) fun a => lam (arr a (U i)) fun p =>
  let d := piT a (app p)
  lam d fun f =>
  let canonical := app (app (app (app inductionSystem d)
    (lam d (hom a f))) f) (lam a fun x => refl (app f x))
  app canonical (app (app (app pointwise a) p) f)

def strongInputs (i : Nat) := arr (systemType i) (arr (homSpaceType i) (strongType i))

theorem strongBodyTyped :
    Every .empty (strongBody 0).read (strongInputs 0).read :=
  verified (t := strongBody 0) (a := strongInputs 0) 80 (by unfold derivable; decide +kernel)

def strongProof := app (app (strongBody 0) systemProof) homSpaceProof

theorem strongTyped : Every .empty strongProof.read (strongType 0).read :=
  (strongBodyTyped.app systemTyped).app homSpaceTyped

theorem happlyEquivalence (Γ : Env) (i : Nat) :
    Judges Γ (shift i strongProof.read) (strongType i).read := strongTyped.closed i Γ

/-- The four free slots are the domain, the family, a section and an argument. -/
theorem happlyRefl (i : Nat) :
    Conv ((app (app (happly i (free 0) (free 1) (free 2) (free 2))
      (refl (free 2))) (free 3)) 4).raw
      ((refl (app (free 2) (free 3))) 4).raw := by
  apply Conv.trans (Conv.two Conv.beta (.refl _))
  apply Conv.trans (Conv.two Conv.ind (.refl _))
  exact Conv.beta

end RSTT.FlatParameters.Derivation
