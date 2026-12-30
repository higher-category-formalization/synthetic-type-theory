import FlatParameters.ConstantPoint
import FlatParameters.ConstantVertical

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def readOut (s p x : Script) := lam (fiberT s p x) fst
def instances (n : Nat) (op : Script → (Script → Script) → Script)
    (k : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script) :=
  Inverses.shapes n op fun a t c f g d h Z =>
  op (Inverses.diagrams a t c f g d h Z) fun R =>
  op a fun b => op a fun e =>
  let s := arr a Z
  op (arr s Z) fun p => op (U n) fun u => op (arr u (Selection.boundary s p)) fun l =>
  op Z fun x =>
  let z := fiberT s p x
  let v := Vertical.vertical s p u l x
  let A := readOut s p x
  let F := Segment.first s p u l x
  let G := Segment.last n s Z p u l x
  op (Inverses.traces a z v) fun r =>
  op (request n a t g d s Z p u l x r) fun j =>
  op (arr v (arr t Z)) fun T =>
  op (compatible a f d v A F G T) fun w => op v fun q =>
  op (good a b e A r F G q) fun i =>
  op (Selection.localAt s p u l (fst (app G q))) (k a t c f g d h Z R b e p u l x r j T w q i)

def criterionType (n : Nat) := instances n piT fun a _ _ _ _ _ _ Z _ _ _ p u l x _ _ _ _ q _ _ =>
  stationary a (fst (app (Segment.last n (arr a Z) Z p u l x) q))
def criterionBody (n : Nat) := lam (pointType n) fun H => lam (Vertical.localType n) fun K =>
  instances n lam fun a t c f g d h Z R b e p u l x r j T w q i y =>
    let s := arr a Z
    let z := fiberT s p x
    let v := Vertical.vertical s p u l x
    let F := Segment.first s p u l x
    let G := Segment.last n s Z p u l x
    let α := bin (bin (bin (bin (bin H a t) c f) g d) h Z) R b
    let β := bin (bin (bin (bin α e z) v (readOut s p x)) r F) G T
    let atY := bin (app (bin (bin K s Z) p u) l) x (app G q)
    let endAt := bin j q (app atY y)
    bin (bin β w q) i endAt
def criterionInputs (n : Nat) := arr (pointType n) (arr (Vertical.localType n) (criterionType n))
theorem criterionBodyTyped : Every .empty (criterionBody 0).read (criterionInputs 0).read :=
  verified (t := criterionBody 0) (a := criterionInputs 0) 80 (by unfold derivable; decide +kernel)

def criterion := bin (criterionBody 0) equality Vertical.localProof
theorem criterionTyped : Every .empty criterion.read (criterionType 0).read :=
  (criterionBodyTyped.app equalityTyped).app Vertical.localTyped
end Constant
end RSTT.FlatParameters.Derivation
