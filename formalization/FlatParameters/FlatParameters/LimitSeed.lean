import FlatParameters.LimitPaths
import FlatParameters.LocalLaws

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

open LocalFamilies

/-! P : B → T → U may depend on both the index and the base value.
    The data on A are pulled back along j in the index. -/
def displaySections (a p f : Script) := piT a fun i => bin p i (app f i)
def displayPre (a b j p f : Script) := lam (displaySections b p f) (along a j)
def displayRelative (a b j t p : Script) := piT (arr b t) fun f =>
  eqv (displaySections b p f) (displaySections a (along a j p) (along a j f)) (displayPre a b j p f)
def displayShape (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (U n) fun b => d (arr a b) fun j =>
  d (U n) fun t => d (arr b (arr t (U n))) (k a b j t)
def object (t p : Script) := sig t (app p)

def totalRows (b t p : Script) := piT b fun i => object t (app p i)
def totalRes (a b j t p : Script) := lam (totalRows b t p) (along a j)
def packAlong (b t p f g : Script) := lam b fun i =>
  pair (object t (app p i)) (app f i) (app g i)

def value (a b j t p f g : Script) :=
  fiberT (totalRows b t p) (totalRes a b j t p) (packAlong a t (along a j p) f g)
def seed (a b j t p : Script) :=
  piT (arr b t) fun f =>
    piT (displaySections a (along a j p) (along a j f)) (value a b j t p (along a j f))
def normal (a b j t p k : Script) := piT (arr b t) fun f =>
  piT (displaySections b p f) fun g => path (fst (bin k f (along a j g))) (packAlong b t p f g)

def seedType (n : Nat) := displayShape n piT fun a b j t p =>
  arr (displayRelative a b j t p) (sig (seed a b j t p) (normal a b j t p))
def seedBody (n : Nat) := displayShape n lam fun a b j t p =>
  lam (displayRelative a b j t p) fun v =>
    let c := lam (arr b t) fun f =>
      let x := along a j f
      lam (displaySections a (along a j p) x) fun y =>
        let h := inverse (app v f) y
        let z := packAlong b t p f h
        let r := asT (lam (displaySections a (along a j p) x) (packAlong a t (along a j p) x))
          (arr (displaySections a (along a j p) x) (totalRows a t (along a j p)))
        pair (value a b j t p x y) z (ap r (counit (app v f) y))
    let w := lam (arr b t) fun f => lam (displaySections b p f) fun g =>
      let r := asT (lam (displaySections b p f) (packAlong b t p f))
        (arr (displaySections b p f) (totalRows b t p))
      ap r (unit (displaySections b p f) (displayPre a b j p f) (app v f) g)
    pair (sig (seed a b j t p) (normal a b j t p)) c w

theorem seedBodyTyped : Every .empty (seedBody 0).read (seedType 0).read :=
  verified (t := seedBody 0) (a := seedType 0) 80 (by unfold derivable; decide +kernel)

end Limits
end RSTT.FlatParameters.Derivation
