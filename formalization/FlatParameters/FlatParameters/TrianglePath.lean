import FlatParameters.Funext

/-! A path between triangles from paths between their two coordinates.
The proof field is compared after transporting the coordinates by J. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Sorting
open Script

def op (a : Script) := arr a (arr a a)
def bin (f x y : Script) := app (app f x) y
def rel (m x y : Script) := path (bin m y x) y
def fiber (a m x : Script) := sig a (rel m x)
def triangle (a m : Script) := sig a (fiber a m)
def mk (a m x y p : Script) :=
  pair (triangle a m) x (pair (fiber a m x) y p)
def unique (a m : Script) := piT a fun y => piT a fun x =>
  piT (rel m x y) fun p => piT (rel m x y) (path p)

def compare (a m x y p z w : Script) :=
  piT (rel m z w) fun q => path (mk a m x y p) (mk a m z w q)
def onlySecond (a m x y p z : Script) := piT a fun w =>
  arr (path y w) (compare a m x y p z w)
def pathType (i : Nat) :=
  piT (U i) fun a => piT (op a) fun m => arr (unique a m)
    (piT a fun x => piT a fun y => piT (rel m x y) fun p =>
      piT a fun z => arr (path x z) (onlySecond a m x y p z))

def coordinatePath (i : Nat) := lam (U i) fun a => lam (op a) fun m =>
  lam (unique a m) fun u => lam a fun x => lam a fun y => lam (rel m x y) fun p =>
  lam a fun z => lam (path x z) fun e =>
    let without := lam (rel m x y) fun q =>
      ap (lam (rel m x y) (mk a m x y)) (bin (bin u y x) p q)
    let once := lam a fun w => lam (path y w) fun t =>
      elim i a y (lam a fun v => lam (path y v) fun _ => compare a m x y p x v) without w t
    elim i a x (lam a fun v => lam (path x v) fun _ => onlySecond a m x y p v) once z e

theorem coordinatePathTyped :
    Every .empty (coordinatePath 0).read (pathType 0).read :=
  verified (t := coordinatePath 0) (a := pathType 0) 80 (by unfold derivable; decide +kernel)
end Sorting

end RSTT.FlatParameters.Derivation
