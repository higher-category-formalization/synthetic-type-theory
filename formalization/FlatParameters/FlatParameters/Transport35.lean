import FlatParameters.GlueLiftSpecialize

/-! Transport in the interval coordinate, using a lift at each vertical
line with its specified initial path. -/
namespace RSTT.FlatParameters.Derivation.Transport35
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 27000
set_option maxHeartbeats 5300000

def level (x a j : Form) := lam x fun u => app a (pair (product x I) u j)
def vertical (x a u : Form) := lam I fun j => app a (pair (product x I) u j)
def lifts (x a : Form) := all x fun u => TT.hasLocal (vertical x a u)
def transport (x a h : Form) := lam x fun u =>
  lam (app (vertical x a u) lo) fun b => app (fst (two h u b)) hi
def preserves (x a h : Form) :=
  GlueLift.markMap I P x (level x a lo) (level x a hi) (transport x a h)

def along (x u : Form) := lam I fun j => pair (product x I) u j
def allLines (x a : Form) := all (arr I (product x I)) fun v => TT.hasLocal (mapTo I a v)
def selected (x w : Form) := lam x fun u => app w (along x u)
def dataAt (n : Nat) (k : Disjunction.Binder) (body : Form → Form → Form) :=
  k (U n) fun x => k (arr (product x I) (U 0)) (body x)

def choose (n : Nat) := dataAt n lam fun x a => lam (allLines x a) (selected x)
def chosen (n : Nat) := dataAt n all fun x a => arr (allLines x a) (lifts x a)
def send (n : Nat) := dataAt n lam fun x a => lam (lifts x a) (transport x a)
def maps (n : Nat) := dataAt n all fun x a =>
  arr (lifts x a) (familyMap x (level x a lo) (level x a hi))

end RSTT.FlatParameters.Derivation.Transport35
