import FlatParameters.LoopVertical
import FlatParameters.ConstantData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment Loops

def request (n : Nat) (a t g d s y p u r x k : Script) :=
  let z := fiberT s p x
  let v := Vertical.vertical s p u r x
  piT v fun q =>
    let f := Segment.first s p u r x
    let j := Segment.last n s y p u r x
    arr (Inverses.initial z (Inverses.marked n s y p u r x) (app j q))
      (resolved a t g d z v k f j q)

def rowType (n : Nat) := Segment.diagrams n piT fun a b e s y p u r x =>
  let z := fiberT s p x
  let v := Vertical.vertical s p u r x
  piT (Inverses.traces a z v) fun k =>
  arr (verticalRecord n a b e s y p u r x k)
    (shaped n piT a b e z v k fun t _ g d _ _ _ => request n a t g d s y p u r x k)

def rowBody (n : Nat) := lam (givenType n) fun D => lam (roundType n) fun J =>
  lam (recognizedType n) fun H =>
  lam (Loops.firstType n) fun F => lam (Segment.secondType n) fun G =>
  Segment.diagrams n lam fun a b e s y p u r x =>
    let B := Vertical.flagged s p x
    let z := fiberT s p x
    let v := Vertical.vertical s p u r x
    let h := Vertical.forget s p u r x
    let l := rlabel n s y p x
    let op := fun j => bin (bin j s y) p x
    lam (Inverses.traces a z v) fun k =>
    lam (verticalRecord n a b e s y p u r x k) fun w =>
      let α := Loops.toGraph D B z l (lhs s p x) (rhs n s y p x) v h a b e k w
      bin (bin α (op J) (op H)) (op F) (op G)
def rowInputs (n : Nat) := arr (givenType n) (arr (roundType n) (arr (recognizedType n)
  (arr (Loops.firstType n) (arr (Segment.secondType n) (rowType n)))))
theorem rowBodyTyped : Every .empty (rowBody 0).read (rowInputs 0).read :=
  verified (t := rowBody 0) (a := rowInputs 0) 80 (by unfold derivable; decide +kernel)

def row := app (bin (bin (rowBody 0) givenProof roundProof) Loops.recognized Loops.first) Segment.secondProof
theorem rowTyped : Every .empty row.read (rowType 0).read :=
  ((((rowBodyTyped.app givenTyped).app roundTyped).app Loops.recognizedTyped).app
    Loops.firstTyped).app Segment.secondTyped
end Constant
end RSTT.FlatParameters.Derivation
