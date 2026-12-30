import FlatParameters.OverContractible
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace PointedRezk
open Script Sorting

def con (t a : Script) := lam a fun x => lam t fun _ => x
def localType (t a : Script) := eqv a (arr t a) (con t a)
def contractMaps (t a : Script) := piT (arr t a) fun w => fiberT a (con t a) w
def constantOn (t w : Script) := piT t fun j => piT t fun k => path (app w j) (app w k)
def noVariation (t a : Script) := piT (arr t a) fun w => constantOn t w
def align (i : Nat) (t a x y : Script) :=
  happly i t (lam t fun _ => a) (app (con t a) x) (app (con t a) y)
def pulled (i : Nat) (t a y s : Script) := app (align i t a (fst s) y) (snd s)
def toY (t a y : Script) := fiberT a (con t a) (app (con t a) y)
def compareType (i : Nat) := piT (U i) fun t => piT (U i) fun a =>
  piT (localType t a) fun _ => piT a fun y => piT (toY t a y) fun s =>
    constantOn t (pulled i t a y s)

def compareInputs (i : Nat) := arr (alongType i) (compareType i)
def compare (i : Nat) := lam (alongType i) fun move =>
  lam (U i) fun t => lam (U i) fun a => lam (localType t a) fun h => lam a fun y =>
  let e := toY t a y
  let b := app (con t a) y
  let r := pair e y (refl b)
  let d := lam e fun z => constantOn t (pulled i t a y z)
  let u := lam t fun _ => lam t fun _ => refl (refl y)
  app (bin (bin move e (app h b)) d r) u

theorem compareTyped :
    Every .empty (compare 0).read (compareInputs 0).read :=
  verified (t := compare 0) (a := compareInputs 0) 80 (by unfold derivable; decide +kernel)
def comparison := app (compare 0) (along 0)
theorem comparisonTyped : Every .empty comparison.read (compareType 0).read :=
  compareTyped.app alongTyped
end PointedRezk
end RSTT.FlatParameters.Derivation
