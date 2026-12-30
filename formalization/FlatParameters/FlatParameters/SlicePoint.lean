import FlatParameters.SliceCenter

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

def rightType (n : Nat) := data n piT fun s a p f =>
  triangles (aim s p f) (front n s a p f) (restore n s a p f)
def rightBody (n : Nat) := lam LocalFamilies.repTarget fun rep => lam (rightPointType n) fun k =>
  data n lam fun s a p f => lam (aim s p f) fun z =>
    let b := aim s p f
    let v := pair b (fst z) (snd z)
    let m := lam b fun w => path (app (front n s a p f) (app (restore n s a p f) w)) w
    let u := bin (bin (bin k s a) p f) (fst z) (snd z)
    let e := app (bin rep s (lam s fun g => paths p g f)) z
    transport n b m v u z e
def rightInputs (n : Nat) := arr LocalFamilies.repTarget (arr (rightPointType n) (rightType n))
theorem rightBodyTyped : Every .empty (rightBody 0).read (rightInputs 0).read :=
  verified (t := rightBody 0) (a := rightInputs 0) 80 (by unfold derivable; decide +kernel)

open Promotion.Restricted
def centerGoal (n : Nat) (s a p z : Script) :=
  let g := fst z
  there n s a p g (pair (fixedB s p g) z (refl g))
def centerType (n : Nat) := piT (U n) fun s => piT (U n) fun a => piT (arr s a) fun p =>
  piT (boundary s p) (centerGoal n s a p)
def centerBody (n : Nat) := lam (etaType n) fun rep => lam (atEqualType n) fun k =>
  lam (U n) fun s => lam (U n) fun a => lam (arr s a) fun p =>
    let b := boundary s p
    lam b fun z =>
      let e := bin (bin (bin rep a s) s p) p z
      let d := bin (bin (bin k s a) p (fst z)) (fst (snd z)) (snd (snd z))
      transport n b (lam b (centerGoal n s a p)) (rebuild s s p p z) d z e
def centerInputs (n : Nat) := arr (etaType n) (arr (atEqualType n) (centerType n))
theorem centerBodyTyped : Every .empty (centerBody 0).read (centerInputs 0).read :=
  verified (t := centerBody 0) (a := centerInputs 0) 80 (by unfold derivable; decide +kernel)



def right := bin (rightBody 0) LocalFamilies.repTerm atRight
def center := bin (centerBody 0) (Promotion.Restricted.restore 0) atLeft
theorem rightTyped : Every .empty right.read (rightType 0).read :=
  (rightBodyTyped.app LocalFamilies.repChecked).app atRightTyped
theorem centerTyped : Every .empty center.read (centerType 0).read :=
  (centerBodyTyped.app restoreChecked).app atLeftTyped
end Slice
end RSTT.FlatParameters.Derivation
