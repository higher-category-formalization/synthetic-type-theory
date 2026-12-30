import FlatParameters.SlicePoint

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Slice
open Script Sorting Selection

def onBoundary (n : Nat) (s a p f z : Script) := piT (path (fst z) f) fun e =>
  there n s a p f (pair (fixedB s p f) z e)
def boundaryType (n : Nat) := data n piT fun s a p f =>
  piT (boundary s p) (onBoundary n s a p f)
def boundaryBody (n : Nat) := lam (centerType n) fun k =>
  data n lam fun s a p f => lam (boundary s p) fun z =>
    lam (path (fst z) f) fun e =>
      let m := lam s fun g => lam (path (fst z) g) fun h =>
        there n s a p g (pair (fixedB s p g) z h)
      elim n s (fst z) m (bin (bin k s a) p z) f e
def boundaryArgs (n : Nat) := arr (centerType n) (boundaryType n)
theorem boundaryBodyTyped : Every .empty (boundaryBody 0).read (boundaryArgs 0).read :=
  verified (t := boundaryBody 0) (a := boundaryArgs 0) 80 (by unfold derivable; decide +kernel)

def leftType (n : Nat) := data n piT fun s a p f =>
  triangles (fixedB s p f) (restore n s a p f) (front n s a p f)
def leftBody (n : Nat) := lam LocalFamilies.repTarget fun rep => lam (boundaryType n) fun k =>
  data n lam fun s a p f => lam (fixedB s p f) fun z =>
    let b := fixedB s p f
    let v := pair b (fst z) (snd z)
    let m := lam b (there n s a p f)
    let u := bin (bin (bin k s a) p f) (fst z) (snd z)
    let e := app (bin rep (boundary s p) (Promotion.FixedSide.decorate (boundary s p) f)) z
    transport n b m v u z e
def leftInputs (n : Nat) := arr LocalFamilies.repTarget (arr (boundaryType n) (leftType n))
theorem leftBodyTyped : Every .empty (leftBody 0).read (leftInputs 0).read :=
  verified (t := leftBody 0) (a := leftInputs 0) 80 (by unfold derivable; decide +kernel)



def onRim := app (boundaryBody 0) center
def left := bin (leftBody 0) LocalFamilies.repTerm onRim
theorem onRimTyped : Every .empty onRim.read (boundaryType 0).read :=
  boundaryBodyTyped.app centerTyped
theorem leftTyped : Every .empty left.read (leftType 0).read :=
  (leftBodyTyped.app LocalFamilies.repChecked).app onRimTyped
end Slice
end RSTT.FlatParameters.Derivation
