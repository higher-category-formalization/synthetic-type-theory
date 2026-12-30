import FlatParameters.LocalInitial
import FlatParameters.GraphStructure

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def diagrams (n : Nat) (bind : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind a fun b => bind a fun e =>
  Selection.parameters n bind fun s y p t r => bind y (w a b e s y p t r)
def graphOf (n : Nat) (a e s y p t r x : Script) :=
  started a e (fiberT s p x) (Inverses.marked n s y p t r x)
def descendType (n : Nat) := diagrams n piT fun a b e s y p t r x =>
  arr (marked n a b e s y p t r x) (graphOf n a e s y p t r x)

def descendBody (n : Nat) := lam (graphType n) fun k => lam (roundType n) fun l =>
  lam (secondType n) fun d =>
  diagrams n lam fun a b e s y p t r x =>
  lam (marked n a b e s y p t r x) fun w =>
    let z := fiberT s p x
    let f := lhs s p x
    let g := rhs n s y p x
    let h := Vertical.forget s p t r x
    let args := fun i => bin (bin i s y) p x
    let i := app (bin (bin k (Vertical.flagged s p x) z) (rlabel n s y p x) f) g
    let op := bin (bin (bin i (args l) (args d)) (Vertical.vertical s p t r x) h) a b
    bin op e w
def descendInputs (n : Nat) := arr (graphType n) (arr (roundType n) (arr (secondType n) (descendType n)))

theorem descendBodyTyped : Every .empty (descendBody 0).read (descendInputs 0).read :=
  verified (t := descendBody 0) (a := descendInputs 0) 80 (by unfold derivable; decide +kernel)


def descend := app (bin (descendBody 0) graph roundProof) secondProof
theorem descendTyped : Every .empty descend.read (descendType 0).read :=
  ((descendBodyTyped.app graphTyped).app roundTyped).app secondTyped

end Segment
end RSTT.FlatParameters.Derivation
