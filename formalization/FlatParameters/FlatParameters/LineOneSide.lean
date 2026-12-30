import FlatParameters.LineSquareCut

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (atEach)
open GlueLift (atLines markMap)
open ProductLine (lineData)
def oneSide (i r l q x a : Form) := Form.prod (atEach x r a)
  (Form.prod (planes i q x a) (atLines i x l a))
def admissible (n : Nat) (i p r s l j q : Form) := RelativeGluing.graph n all fun x a b f =>
  arr (oneSide i r l q x a) (arr (oneSide i r l q x b) (arr (markMap i p x a b f)
    (good i (tag i p r s l j) x a b f)))
def allInputs (n : Nat) := kinds all fun i p r s l j =>
  all (squareType i) fun q => arr (slicing n i q s j) (admissible n i p r s l j q)

def sideAt (i r s l j x a c u v : Form) :=
  let d := mapTo i a u
  let e := three c x a (fst (snd v))
  pair (output i r s l j d)
    (pair (lineData i r s l d) (mapTo i (fst v) u)
      (pair (Form.prod (atEach i s d) (app l d)) (mapTo i (fst e) u) (app (snd (snd v)) u)))
    (app (snd e) u)

def part (n : Nat) (i r s l j q : Form) := all (U n) fun x => all (arrow x) fun a =>
  arr (oneSide i r l q x a) (all (arr i x) fun u => output i r s l j (mapTo i a u))
def partType (n : Nat) := kinds all fun i _ r s l j =>
  all (squareType i) fun q => arr (slicing n i q s j) (part n i r s l j q)
def qualify (n : Nat) := kinds lam fun i _ r s l j =>
  lam (squareType i) fun q => lam (slicing n i q s j) fun c =>
  lam (U n) fun x => lam (arrow x) fun a => lam (oneSide i r l q x a) fun t =>
  lam (arr i x) (fun u => sideAt i r s l j x a c u t)
theorem qualifyTyped0 : Every .empty (qualify 0 0) (partType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem qualifyTyped1 : Every .empty (qualify 1 0) (partType 1 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.LineInduction
