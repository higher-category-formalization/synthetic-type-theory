import FlatParameters.LoopBoundary
import FlatParameters.GraphStructure

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def firstType (n : Nat) := Vertical.context n piT fun s a p x =>
  isSource (fiberT s p x) (rlabel n s a p x) (lhs s p x)
def firstBody (n : Nat) := lam (Vertical.firstType n) fun k =>
  Vertical.context n lam fun s a p x =>
    let d := fiberT s p x
    lam d fun v => lam d fun w => bin (bin (bin k s a) p x) v w
def firstInputs (n : Nat) := arr (Vertical.firstType n) (firstType n)

def recognizedType (n : Nat) := Vertical.context n piT fun s a p x =>
  honest (Vertical.flagged s p x) (fiberT s p x)
    (rlabel n s a p x) (lhs s p x) (rhs n s a p x)

def recognizedBody (n : Nat) := lam (honestType n) fun H => lam (roundType n) fun R =>
  Vertical.context n lam fun s a p x =>
    let B := Vertical.flagged s p x
    let z := fiberT s p x
    let h := bin (bin H B z) (rlabel n s a p x) (lhs s p x)
    bin h (rhs n s a p x) (bin (bin R s a) p x)
def recognizedInputs (n : Nat) := arr (honestType n) (arr (roundType n) (recognizedType n))
theorem firstBodyTyped : Every .empty (firstBody 0).read (firstInputs 0).read :=
  verified (t := firstBody 0) (a := firstInputs 0) 80 (by unfold derivable; decide +kernel)

theorem recognizedBodyTyped : Every .empty (recognizedBody 0).read (recognizedInputs 0).read :=
  verified (t := recognizedBody 0) (a := recognizedInputs 0) 80 (by unfold derivable; decide +kernel)


def first := app (firstBody 0) (Vertical.first 0)
theorem firstTyped : Every .empty first.read (firstType 0).read :=
  firstBodyTyped.app Vertical.firstTyped
def recognized := bin (recognizedBody 0) (honestProof 0) roundProof
theorem recognizedTyped : Every .empty recognized.read (recognizedType 0).read :=
  (recognizedBodyTyped.app honestProofTyped).app roundTyped
end Loops
end RSTT.FlatParameters.Derivation
