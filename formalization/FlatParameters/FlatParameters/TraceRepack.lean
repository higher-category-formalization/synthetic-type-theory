import FlatParameters.TraceHomotopy
import FlatParameters.LocalTriangles

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

open Segment

def parts (n : Nat) (op' : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script) :=
  op' (U n) fun a => op' (op a) fun m => op' (arr a (U n)) fun p =>
  op' (carrier a (down a m) p) (z a m p)
def repType (n : Nat) := parts n piT fun a m _ f => path (repack a m f) f
def assemblePair (a m : Script) := lam a fun i =>
  let c := Sorting.fiber a m i
  lam c fun y => pt a m i (fst y) (snd y)
def opType (n : Nat) := parts n piT fun a m _ f => path (pre a (down a m) (assemblePair a m) f) f
def repBody := lam (preType 0) fun u => lam LocalFamilies.repTarget fun η =>
  parts 0 lam fun a m p f =>
    let k := assemblePair a m
    let h := lam a fun i => app (app η a) (order a m i)
    bin (bin (bin u a (down a m)) p k) h f
def repInputs := arr (preType 0) (arr LocalFamilies.repTarget (opType 0))

theorem repBodyTyped : Every .empty repBody.read repInputs.read :=
  verified (t := repBody) (a := repInputs) 80 (by unfold derivable; decide +kernel)

theorem repSort : Every .empty (repType 0).read (.univ 1) :=
  verified (t := repType 0) (a := U 1) 80 (by unfold derivable; decide +kernel)

theorem repBeta : Conv (opType 0).read (repType 0).read := by
  iterate 4 apply Conv.bind (Conv.refl _)
  exact .two (.bind (.refl _) (.bind .beta
    (.two (.refl _) (.trans (.two .beta (.refl _)) .beta)))) (.refl _)

def rep := bin repBody preProof LocalFamilies.repTerm
theorem repTyped : Every .empty rep.read (repType 0).read :=
  ((repBodyTyped.app preTyped).app LocalFamilies.repChecked).conv repSort repBeta

end Trace
end RSTT.FlatParameters.Derivation
