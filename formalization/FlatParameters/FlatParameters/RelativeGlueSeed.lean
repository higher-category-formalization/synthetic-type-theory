import FlatParameters.ComparisonConclusion

import FlatParameters.LocalLaws

/-! The dependent-index version of LimitSeed. The family T varies
with the point of the indexing shape. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

namespace RelativeGluing
open Limits (rows pull relativeAt inverse counit unit)
open Script Sorting

open LocalFamilies

/-! P : (i : B) → T i → U may depend on both the index and the base value.
    The data on A are pulled back along j in the index. -/
def displaySections (a p f : Script) := piT a fun i => bin p i (app f i)
def displayPre (a b j p f : Script) := lam (displaySections b p f) (Limits.along a j)
def displayRelative (a b j t p : Script) := piT (rows b t) fun f =>
  eqv (displaySections b p f) (displaySections a (Limits.along a j p) (Limits.along a j f)) (displayPre a b j p f)
def displayShape (n : Nat) (d : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script) :=
  d (U n) fun a => d (U n) fun b => d (arr a b) fun j =>
  d (arr b (U n)) fun t => d (piT b fun i => arr (app t i) (U n)) (k a b j t)
def object (t p : Script) := sig t (app p)

def totalRows (b t p : Script) := piT b fun i => object (app t i) (app p i)
def totalRes (a b j t p : Script) := lam (totalRows b t p) (Limits.along a j)
def packAlong (b t p f g : Script) := lam b fun i =>
  pair (object (app t i) (app p i)) (app f i) (app g i)

def value (a b j t p f g : Script) :=
  fiberT (totalRows b t p) (totalRes a b j t p) (packAlong a (Limits.along a j t) (Limits.along a j p) f g)
def seed (a b j t p : Script) :=
  piT (rows b t) fun f =>
    piT (displaySections a (Limits.along a j p) (Limits.along a j f)) (value a b j t p (Limits.along a j f))
def normal (a b j t p k : Script) := piT (rows b t) fun f =>
  piT (displaySections b p f) fun g => path (fst (bin k f (Limits.along a j g))) (packAlong b t p f g)

def seedType (n : Nat) := displayShape n piT fun a b j t p =>
  arr (displayRelative a b j t p) (sig (seed a b j t p) (normal a b j t p))
def seedBody (n : Nat) := displayShape n lam fun a b j t p =>
  lam (displayRelative a b j t p) fun v =>
    let c := lam (rows b t) fun f =>
      let x := Limits.along a j f
      lam (displaySections a (Limits.along a j p) x) fun y =>
        let h := inverse (app v f) y
        let z := packAlong b t p f h
        let r := asT (lam (displaySections a (Limits.along a j p) x) (packAlong a (Limits.along a j t) (Limits.along a j p) x))
          (arr (displaySections a (Limits.along a j p) x) (totalRows a (Limits.along a j t) (Limits.along a j p)))
        pair (value a b j t p x y) z (ap r (counit (app v f) y))
    let w := lam (rows b t) fun f => lam (displaySections b p f) fun g =>
      let r := asT (lam (displaySections b p f) (packAlong b t p f))
        (arr (displaySections b p f) (totalRows b t p))
      ap r (unit (displaySections b p f) (displayPre a b j p f) (app v f) g)
    pair (sig (seed a b j t p) (normal a b j t p)) c w

theorem seedBodyTyped : Every .empty (seedBody 0).read (seedType 0).read :=
  verified (t := seedBody 0) (a := seedType 0) 80 (by unfold derivable; decide +kernel)

end RelativeGluing
end RSTT.FlatParameters.Derivation
