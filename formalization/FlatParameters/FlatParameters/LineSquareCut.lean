import FlatParameters.LineInduction

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open RelativeGluing (atEach)
open GlueLift (atLines lineAt)
open GluingHorn (segalCode)
open ProductLine (low)

def squareType (i : Form) := arr (arr i (arrow i)) (U 0)
def planes (i q x a : Form) :=
  atEach (arr i (arr i x)) q (lineAt i (arr i x) (lineAt i x a))
def constantSquare (i q : Form) := lam (U 0) fun t => app q (lam i fun _ => lam i fun _ => t)
def firstSquare (i q : Form) := lam (arrow i) fun t => app q (lam i fun z => lam i fun _ => app t z)
def faces (i s j x a : Form) := Form.prod (atEach x s a) (atLines i x j a)
def cuts (i q x a : Form) := faces i (constantSquare i q) (firstSquare i q) x a
def cutType (n : Nat) := all (U 0) fun i => all (squareType i) fun q => all (U n) fun x =>
  all (arrow x) fun a => arr (planes i q x a) (cuts i q x a)
def cut (n : Nat) := lam (U 0) fun i => lam (squareType i) fun q => lam (U n) fun x => lam (arrow x) fun a =>
  lam (planes i q x a) fun h => pair (cuts i q x a)
    (lam x fun z => app h (lam i fun _ => lam i fun _ => z))
    (lam (arr i x) fun u => app h (lam i fun z => lam i fun _ => app u z))

theorem cutTyped0 : Every .empty (cut 0 0) (cutType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem cutTyped1 : Every .empty (cut 1 0) (cutType 1 0) :=
  validate (by unfold accepts; decide +kernel)

def slicing (n : Nat) (i q s j : Form) := all (U n) fun x =>
  all (arrow x) fun a => arr (planes i q x a) (faces i s j x a)
end RSTT.FlatParameters.Derivation.LineInduction
