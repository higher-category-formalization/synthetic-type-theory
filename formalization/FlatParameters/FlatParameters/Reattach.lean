import FlatParameters.LocalProposition

/-! Retain the path specifying the starting point while forgetting
a proposition-valued condition on the chosen edge. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Selection
open Script Sorting

def tagged (s p q x : Script) := sig s fun f =>
  prod (path (app p f) x) (app q f)
def asTag (s p q x f e d : Script) :=
  pair (tagged s p q x) f (pair (prod (path (app p f) x) (app q f)) e d)
def pointed (s p x z : Script) := pair (fiberT s p x) (fst z) (fst (snd z))
def attach (s p q x w d : Script) := asTag s p q x (fst w) (snd w) d
def again (s p q x z : Script) := attach s p q x (pointed s p x z) (snd (snd z))

def tags (n : Nat) (bind : Script → (Script → Script) → Script)
    (b : Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun s => bind (U n) fun a => bind (arr s a) fun p =>
    bind (arr s (U n)) fun q => bind a fun x => b s a p q x

def restoreType (n : Nat) := tags n piT fun s _ p q x =>
  piT (tagged s p q x) fun z => path (again s p q x z) z

def restore (n : Nat) := tags n lam fun s _ p q x =>
  let b := tagged s p q x
  let l := fun z => path (again s p q x z) z
  lam b fun z => split z (lam b l) (lam s fun f =>
    let d := prod (path (app p f) x) (app q f)
    lam d fun w => split w (lam d fun v => l (pair b f v))
      (lam (path (app p f) x) fun e => lam (app q f) fun c => refl (asTag s p q x f e c)))

def stepType (n : Nat) := tags n piT fun s _ p q x =>
  arr (piT s fun f => isProp (app q f))
    (piT (fiberT s p x) fun u => piT (fiberT s p x) fun v =>
      arr (path u v) (piT (app q (fst u)) fun c => piT (app q (fst v)) fun d =>
        path (attach s p q x u c) (attach s p q x v d)))

def step (n : Nat) := tags n lam fun s _ p q x =>
  let b := fiberT s p x
  lam (piT s fun f => isProp (app q f)) fun prop =>
  lam b fun u => lam b fun v => lam (path u v) fun e =>
    let w := app q (fst u)
    let atV := fun z => piT w fun c => piT (app q (fst z)) fun d =>
      path (attach s p q x u c) (attach s p q x z d)
    let base := lam w fun c => lam w fun d =>
      ap (lam w (attach s p q x u)) (bin (app prop (fst u)) c d)
    elim n b u (lam b fun z => lam (path u z) fun _ => atV z) base v e

theorem restoreTyped :
    Every .empty (restore 0).read (restoreType 0).read :=
  verified (t := restore 0) (a := restoreType 0) 80 (by unfold derivable; decide +kernel)
theorem stepTyped :
    Every .empty (step 0).read (stepType 0).read :=
  verified (t := step 0) (a := stepType 0) 80 (by unfold derivable; decide +kernel)

end Selection
end RSTT.FlatParameters.Derivation
