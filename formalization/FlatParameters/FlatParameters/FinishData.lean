import FlatParameters.GraphStructure
import FlatParameters.ReturnData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def narrow (a t e f d z m w : Script) :=
  Inverses.turning a t e f d z m (fst w)
def completeData (n : Nat) (bind : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun t => bind (arr a t) fun e =>
  bind (arr a t) fun f => bind (arr a t) fun d => bind a fun b =>
  bind (U n) fun z => bind (Inverses.types n z) fun m => bind (started a b z m) (k a t e f d b z m)
def finishTypeAt (n : Nat) := completeData n piT fun a t e f d b z m w =>
  arr (narrow a t e f d z m w) (Inverses.data a t e f d b z m)

def finishData (n : Nat) := completeData n lam fun a t e f d b z m w =>
  lam (narrow a t e f d z m w) fun k =>
    let r := fst w
    let top := Inverses.atTop a b z m r
    let u := Inverses.units a z m r
    let y := prod u (Inverses.turning a t e f d z m r)
    pair (Inverses.data a t e f d b z m) r
      (pair (prod top y) (fst (snd w)) (pair y (snd (snd w)) k))

theorem finishDataTyped : Every .empty (finishData 0).read (finishTypeAt 0).read :=
  verified (t := finishData 0) (a := finishTypeAt 0) 80 (by unfold derivable; decide +kernel)



end Segment
end RSTT.FlatParameters.Derivation
