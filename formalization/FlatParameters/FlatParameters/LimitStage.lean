import FlatParameters.LimitSeed

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

open LocalFamilies
def focus (a b j t y : Script) := fiberT (arr b t) (pre a b j t) y
def baseAt (a b j t f : Script) :=
  pair (focus a b j t (along a j f)) f (refl (along a j f))

def stage (a b j t p : Script) := piT (arr a t) fun y =>
  arr (focus a b j t y) (piT (displaySections a (along a j p) y) (value a b j t p y))
def computesAt (a b j t p k f u v : Script) :=
  path (fst (app (bin k (along a j f) u) (along a j v))) (packAlong b t p f v)
def rule (a b j t p k : Script) := piT (arr b t) fun f =>
  piT (displaySections b p f) (computesAt a b j t p k f (baseAt a b j t f))
def extendType (n : Nat) := displayShape n piT fun a b j t p =>
  arr (displayRelative a b j t p) (sig (stage a b j t p) (rule a b j t p))

def lift (op a b j t p : Script) := app (bin (bin op a b) j t) p

def extendBody (n : Nat) := lam (seedType n) fun make =>
  displayShape n lam fun a b j t p =>
    lam (displayRelative a b j t p) fun k =>
    let h := app (lift make a b j t p) k
    let goal := lam (arr a t) fun y => piT (displaySections a (along a j p) y) (value a b j t p y)
    let w := lam (arr a t) fun y => lam (focus a b j t y) fun z =>
      transport n (arr a t) goal (along a j (fst z)) (app (fst h) (fst z)) y (snd z)
    pair (sig (stage a b j t p) (rule a b j t p)) w (snd h)
def extendInputs (n : Nat) := arr (seedType n) (extendType n)

theorem extendBodyTyped : Every .empty (extendBody 0).read (extendInputs 0).read :=
  verified (t := extendBody 0) (a := extendInputs 0) 80 (by unfold derivable; decide +kernel)

def extend := app (extendBody 0) (seedBody 0)
theorem extendTyped : Every .empty extend.read (extendType 0).read :=
  extendBodyTyped.app seedBodyTyped
end Limits
end RSTT.FlatParameters.Derivation
