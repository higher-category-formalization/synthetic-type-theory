import FlatParameters.ReturnData
import FlatParameters.LocalInitial

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Inverses
open Script Sorting

abbrev Use := Script → Script → Script → Script → Script → Script → Script → Script →
  Script → Script → Script → Script → Script → Script → Script
def stage (i : Nat) (b : Script → (Script → Script) → Script) (k : Use) :=
  b (U i) fun a => b (U i) fun t => b (U i) fun c =>
  b (arr a t) fun e => b (arr a t) fun f => b (arr a t) fun d => b (arr a c) fun h =>
  b a fun j =>
  Selection.parameters i b fun s y p u r => b y (k a t c e f d h j s y p u r)

def tests (i : Nat) (a t e f d j s y p u r x : Script) :=
  data a t e f d j (fiberT s p x) (marked i s y p u r x)

def criterionType (i : Nat) := stage i piT fun a t c e f d h j s y p u r x =>
  arr (diagrams a t c e f d h (fiberT s p x))
    (arr (tests i a t e f d j s y p u r x)
      (Selection.coherentPath s p (Selection.property s p u r) x))

def criterionBody (i : Nat) := lam (returnType i) fun k => lam (localType i) fun l =>
  stage i lam fun a t c e f d h j s y p u r x =>
    let z := fiberT s p x
    lam (diagrams a t c e f d h z) fun test =>
    lam (tests i a t e f d j s y p u r x) fun v =>
      let n := bin (bin (bin (bin k a t) c e) f d) h z
      let uniq := bin (bin n test j) (marked i s y p u r x) v
      bin (Vertical.act l s y p u r) x uniq
def criterionInputs (i : Nat) := arr (returnType i) (arr (localType i) (criterionType i))

theorem criterionBodyTyped : Every .empty (criterionBody 0).read (criterionInputs 0).read :=
  verified (t := criterionBody 0) (a := criterionInputs 0) 80 (by unfold derivable; decide +kernel)


def criterion := bin (criterionBody 0) fromData localProof
theorem criterionTyped : Every .empty criterion.read (criterionType 0).read :=
  (criterionBodyTyped.app fromDataTyped).app localTyped

end Inverses
end RSTT.FlatParameters.Derivation
