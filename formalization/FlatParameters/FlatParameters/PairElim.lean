import FlatParameters.PairCode

namespace RSTT.FlatParameters.Derivation.PairPaths
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

namespace Eliminate
open Script
def binders (n k : Nat) (b : Script → (Script → Script) → Script)
    (t : Script → Script → Script → Script) :=
  b (Script.U n) fun x => b (Script.arr x (Script.U k)) fun a =>
  b (Script.arr (sig x (Script.app a)) (Script.U n)) (t x a)
def cases (x a m : Script) :=
  piT x fun i => piT (Script.app a i) fun u =>
    Script.app m (Script.pair (sig x (Script.app a)) i u)
def goal (n k : Nat) := binders n k piT fun x a m =>
  Script.arr (cases x a m) (piT (sig x (Script.app a)) (Script.app m))
def term (n k : Nat) := binders n k Script.lam fun x a m =>
  Script.lam (cases x a m) fun h =>
    Script.lam (sig x (Script.app a)) fun z => Script.split z m h
theorem small : Every .empty (term 0 0).read (goal 0 0).read :=
  verified (t:=term 0 0) (a:=goal 0 0) 65 (by unfold derivable; decide +kernel)
theorem mixed : Every .empty (term 1 0).read (goal 1 0).read :=
  verified (t:=term 1 0) (a:=goal 1 0) 65 (by unfold derivable; decide +kernel)
end Eliminate

def elimType (n k : Nat) := all (U n) fun x => all (arr x (U k)) fun a =>
  all (arr (total x a) (U n)) fun m =>
    arr (all x fun i => all (app a i) fun u => app m (put x a i u)) (all (total x a) (app m))
theorem small : Every .empty (Eliminate.term 0 0).read (elimType 0 0 0) := Eliminate.small
theorem large : Every .empty (Eliminate.term 1 0).read (elimType 1 0 0) := Eliminate.mixed

end RSTT.FlatParameters.Derivation.PairPaths
