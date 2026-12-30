import FlatParameters.LoopLabels
import FlatParameters.LoopData
import FlatParameters.TraceToGraph
import FlatParameters.RealizationCriterion

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def verticalRecord (n : Nat) (a b e s y p u r x k : Script) :=
  record a b e (fiberT s p x) (Vertical.vertical s p u r x)
    (Segment.first s p u r x) (Segment.last n s y p u r x) k
def verticalType (n : Nat) := Segment.diagrams n piT fun a b e s y p u r x =>
  let z := fiberT s p x
  let v := Vertical.vertical s p u r x
  piT (Inverses.traces a z v) fun k =>
  arr (verticalRecord n a b e s y p u r x k)
    (shaped n piT a b e z v k fun t f g d _ _ _ => Inverses.tests n a t f g d e s y p u r x)

def verticalBody (n : Nat) := lam (dataType n) fun D => lam (recognizedType n) fun H =>
  lam (firstType n) fun F => lam (Segment.secondType n) fun G =>
  Segment.diagrams n lam fun a b e s y p u r x =>
    let B := Vertical.flagged s p x
    let z := fiberT s p x
    let v := Vertical.vertical s p u r x
    let h := Vertical.forget s p u r x
    let l := rlabel n s y p x
    let op := fun j => bin (bin j s y) p x
    lam (Inverses.traces a z v) fun k =>
    lam (verticalRecord n a b e s y p u r x k) fun w =>
      let α := toGraph D B z l (lhs s p x) (rhs n s y p x) v h a b e k w
      app (bin α (op H) (op F)) (op G)
def verticalInputs (n : Nat) := arr (dataType n) (arr (recognizedType n)
  (arr (firstType n) (arr (Segment.secondType n) (verticalType n))))
theorem verticalBodyTyped : Every .empty (verticalBody 0).read (verticalInputs 0).read :=
  verified (t := verticalBody 0) (a := verticalInputs 0) 80 (by unfold derivable; decide +kernel)


def verticalData := bin (bin (verticalBody 0) package recognized) first Segment.secondProof
theorem verticalTyped : Every .empty verticalData.read (verticalType 0).read :=
  (((verticalBodyTyped.app packageTyped).app recognizedTyped).app firstTyped).app Segment.secondTyped
end Loops
end RSTT.FlatParameters.Derivation
