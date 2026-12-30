import FlatParameters.LimitRepack

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Limits
open Script Sorting

open LocalFamilies

def chosen (a b j t p h k : Script) := piT (arr b t) fun f =>
  piT (displaySections b p f) (computesAt a b j t p k f (fst (app h (along a j f))))
def branches (n : Nat) (d : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script) :=
  displayShape n d fun a b j t p => d (orth a b j t) fun h =>
  d (stage a b j t p) (w a b j t p h)
def chosenType (n : Nat) := branches n piT fun a b j t p h k =>
  arr (rule a b j t p k) (chosen a b j t p h k)

def form (a b j t p k : Script) (pick : Script → Script) :=
  piT (arr b t) fun f => piT (displaySections b p f) fun g =>
    let x := along a j f
    let u := focus a b j t x
    let read := lam u fun s => fst (app (bin k x s) (along a j g))
    path (app read (pick f)) (packAlong b t p f g)

def pointType := branches 0 piT fun a b j t p h k =>
  arr (form a b j t p k (baseAt a b j t))
    (form a b j t p k fun f => fst (app h (along a j f)))
def pointInputs := arr moveSpec pointType
def chosenTerm := lam moveSpec fun move =>
  branches 0 lam fun a b j t p h k =>
  lam (form a b j t p k (baseAt a b j t)) fun r => lam (arr b t) fun f => lam (displaySections b p f) fun g =>
    let x := along a j f
    let u := focus a b j t x
    let y := totalRows b t p
    let read := lam u fun s => fst (app (bin k x s) (along a j g))
    app (bin (bin (bin move u (app h x)) (baseAt a b j t f) y) read (packAlong b t p f g)) (bin r f g)
theorem chosenRaw : Every .empty chosenTerm.read pointInputs.read :=
  verified (t := chosenTerm) (a := pointInputs) 80 (by unfold derivable; decide +kernel)

theorem target : Every .empty (chosenType 0).read (.univ 1) :=
  verified (t := chosenType 0) (a := U 1) 80 (by unfold derivable; decide +kernel)

theorem beta : Conv pointType.read (chosenType 0).read := by
  iterate 7 apply Conv.bind (Conv.refl _)
  apply Conv.bind
  · exact .bind (.refl _) (.bind (.refl _) (.two .beta (.refl _)))
  · exact .bind (.refl _) (.bind (.refl _) (.two .beta (.refl _)))

def choose := app chosenTerm moveTerm
theorem chooseTyped : Every .empty choose.read (chosenType 0).read :=
  (chosenRaw.app moveChecked).conv target beta
end Limits
end RSTT.FlatParameters.Derivation
