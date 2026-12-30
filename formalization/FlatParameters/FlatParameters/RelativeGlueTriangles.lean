import FlatParameters.RelativeGlueChoose

/-! The dependent-index version of LimitTriangles. The family T varies
with the point of the indexing shape. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

namespace RelativeGluing
open Limits (rows pull relativeAt inverse counit unit)
open Script Sorting

open LocalFamilies

def lower (a z : Script) := lam a fun i => fst (app z i)
def upper (a z : Script) := lam a fun i => snd (app z i)
def givenAt (a h k z : Script) :=
  let u := lower a z
  app (bin k u (fst (app h u))) (upper a z)
def back (a j t p h k : Script) := lam (totalRows a (Limits.along a j t) (Limits.along a j p)) fun z => fst (givenAt a h k z)
def leftType (n : Nat) := branches n piT fun a b j t p h k =>
  arr (chosen a b j t p h k) (triangles (totalRows b t p) (back a j t p h k) (totalRes a b j t p))
def rightType (n : Nat) := branches n piT fun a b j t p h k =>
  triangles (totalRows a (Limits.along a j t) (Limits.along a j p)) (totalRes a b j t p) (back a j t p h k)

def etaAt (x a t p z : Script) := bin (bin x a t) p z
def leftBody (n : Nat) := lam (repackType n) fun e =>
  branches n lam fun a b j t p h k =>
    let g := back a j t p h k
    lam (chosen a b j t p h k) fun r => lam (totalRows b t p) fun z =>
      let y := app (totalRes a b j t p) z
      joinPath n (totalRows b t p) (app g y) (repackAlong b t p z) z
        (bin r (lower b z) (upper b z)) (etaAt e b t p z)

def rightBody (n : Nat) := lam (repackType n) fun e =>
  branches n lam fun a b j t p h k =>
    let g := back a j t p h k
    lam (totalRows a (Limits.along a j t) (Limits.along a j p)) fun z =>
      let y := app (totalRes a b j t p) (app g z)
      joinPath n (totalRows a (Limits.along a j t) (Limits.along a j p)) y (repackAlong a (Limits.along a j t) (Limits.along a j p) z) z
        (snd (givenAt a h k z)) (etaAt e a (Limits.along a j t) (Limits.along a j p) z)
def leftInputs (n : Nat) := arr (repackType n) (leftType n)
def rightInputs (n : Nat) := arr (repackType n) (rightType n)
theorem leftBodyTyped : Every .empty (leftBody 0).read (leftInputs 0).read :=
  verified (t := leftBody 0) (a := leftInputs 0) 80 (by unfold derivable; decide +kernel)

theorem rightBodyTyped : Every .empty (rightBody 0).read (rightInputs 0).read :=
  verified (t := rightBody 0) (a := rightInputs 0) 80 (by unfold derivable; decide +kernel)

def left := app (leftBody 0) repath
def right := app (rightBody 0) repath
theorem leftTyped : Every .empty left.read (leftType 0).read := leftBodyTyped.app repathTyped
theorem rightTyped : Every .empty right.read (rightType 0).read := rightBodyTyped.app repathTyped
end RelativeGluing
end RSTT.FlatParameters.Derivation
