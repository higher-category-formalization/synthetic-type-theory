import FlatParameters.DiagramStore
import FlatParameters.DiagramMatch

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Compose
open Script Sorting

def law (a t f g d k j v p l h : Script) :=
  let c := carrier a k p
  piT c fun x => piT c fun y => arr (coincides a l h x y) (diagrams a t f g d j v p x y)

abbrev Inputs := Script → Script → Script → Script → Script → Script → Script → Script →
  Script → Script → Script → Script → Script → Script → Script → Script → Script
def entries (n : Nat) (binder : Script → (Script → Script) → Script) (z : Inputs) :=
  shape n binder fun a b e t f g d =>
  binder (arr a (U n)) fun k => binder (arr a (sec a k)) fun j =>
  binder (positions a k) fun v => binder (arr a (U n)) fun p =>
  binder (sec a k) fun l => binder (sec a k) fun h =>
  binder (path (app j b) l) fun α => binder (path (app j e) h) fun β =>
  binder (law a t f g d k j v p l h) (z a b e t f g d k j v p l h α β)

def joinType (n : Nat) := entries n piT fun a b e t f g d k j _ p _ _ _ _ _ =>
  comp a b e t f g d (sec a p) (carrier a k p) (showAt a k p j)

def joinBody (n : Nat) := lam (matchType n) fun m => lam (outputType n) fun o =>
  entries n lam fun a b e t f g d k j v p l h α β w =>
    let c := carrier a k p
    let r := showAt a k p j
    lam c fun x => lam c fun y => lam (path (bin r x e) (bin r y b)) fun s =>
      let q := app (bin (bin (bin (bin m a k) p l) h (app j b)) (app j e) x) y
      let z := app (bin q α β) s
      useSide o a b e t f g d k j v p x y (app (bin w x y) z)
def joinInputs (n : Nat) := arr (matchType n) (arr (outputType n) (joinType n))
theorem joinBodyTyped : Every .empty (joinBody 0).read (joinInputs 0).read :=
  verified (t := joinBody 0) (a := joinInputs 0) 80 (by unfold derivable; decide +kernel)


def compose := bin (joinBody 0) across output
theorem composeTyped : Every .empty compose.read (joinType 0).read :=
  (joinBodyTyped.app acrossTyped).app outputTyped
end Compose
end RSTT.FlatParameters.Derivation
