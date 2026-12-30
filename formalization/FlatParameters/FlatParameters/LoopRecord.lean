import FlatParameters.TracePackage

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting

open Segment
def recordType (n : Nat) := journey n piT fun a m u b l d k q x g => piT a fun e =>
  arr (path (app g b) (start a m b l)) (arr (path (app g e) (finish a m d))
    (record a b e (Segment.based a u b x) (vertical a m u b l d k x)
      (sourceAt a m u b l d k x) (targetAt n a m u b l d k x) (follow n a m u b l d k q x g)))
def recordBody (n : Nat) := lam (fromType n) fun i => lam (toType n) fun j =>
  lam (unitType n) fun w =>
  journey n lam fun a m u b l d k q x g => lam a fun e =>
  lam (path (app g b) (start a m b l)) fun α => lam (path (app g e) (finish a m d)) fun β =>
    let z := Segment.based a u b x
    let v := vertical a m u b l d k x
    let src' := sourceAt a m u b l d k x
    let dst := targetAt n a m u b l d k x
    let r := follow n a m u b l d k q x g
    let act := fun f => run f a m u b l d k q x g
    let tail := prod (piT v fun t => path (bin r t e) (app dst t))
      (piT z (station a v r))
    pair (record a b e z v src' dst r) (app (act i) α) (pair tail (bin (act j) e β) (act w))
def recordInputs (n : Nat) :=
  arr (fromType n) (arr (toType n) (arr (unitType n) (recordType n)))
theorem recordBodyTyped : Every .empty (recordBody 0).read (recordInputs 0).read :=
  verified (t := recordBody 0) (a := recordInputs 0) 80 (by unfold derivable; decide +kernel)


def records := app (bin (recordBody 0) fromProof toProof) unitProof
theorem recordsTyped : Every .empty records.read (recordType 0).read :=
  ((recordBodyTyped.app fromTyped).app toTyped).app Segment.unitTyped
end Loops
end RSTT.FlatParameters.Derivation
