import FlatParameters.RealizationCriterion
import FlatParameters.FinishData
import FlatParameters.TraceToGraph

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

abbrev All := Script → Script → Script → Script → Script → Script → Script → Script →
  Script → Script → Script → Script → Script → Script
def parameters (n : Nat) (bind : Script → (Script → Script) → Script) (k : All) :=
  bind (U n) fun a => bind (U n) fun t => bind (arr a t) fun e =>
  bind (arr a t) fun f => bind (arr a t) fun d => bind a fun b =>
  Selection.parameters n bind fun s y p j r => bind y fun x =>
    bind (graphOf n a b s y p j r x) (k a t e f d b s y p j r x)

def remaining (n : Nat) : All := fun a t e f d _ s y p j r x w =>
  narrow a t e f d (fiberT s p x) (Inverses.marked n s y p j r x) w

def realizeType (n : Nat) := parameters n piT fun a t e f d b s y p j r x w =>
  arr (remaining n a t e f d b s y p j r x w) (Inverses.tests n a t e f d b s y p j r x)

def realizeBody (n : Nat) := lam (finishTypeAt n) fun h =>
  parameters n lam fun a t e f d b s y p j r x w =>
    let l := bin (bin (bin h a t) e f) d b
    app (bin l (fiberT s p x) (Inverses.marked n s y p j r x)) w
def realizeInputs (n : Nat) := arr (finishTypeAt n) (realizeType n)

theorem realizeBodyTyped : Every .empty (realizeBody 0).read (realizeInputs 0).read :=
  verified (t := realizeBody 0) (a := realizeInputs 0) 80 (by unfold derivable; decide +kernel)


def realizeProof := app (realizeBody 0) (finishData 0)
theorem realizeTyped : Every .empty realizeProof.read (realizeType 0).read :=
  realizeBodyTyped.app finishDataTyped
end Segment
end RSTT.FlatParameters.Derivation
