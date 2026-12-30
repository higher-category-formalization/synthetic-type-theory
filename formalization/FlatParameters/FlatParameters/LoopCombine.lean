import FlatParameters.LoopVertical
import FlatParameters.LoopRecord
import FlatParameters.GraphBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def output (n : Nat) (R : Script → Script → Script → Script → Script → Script → Script → Script) :=
  journey n piT fun a m u b l d k q x g => piT a fun e =>
    arr (path (app g b) (start a m b l)) (arr (path (app g e) (finish a m d))
      (shaped n piT a b e (Segment.based a u b x) (vertical a m u b l d k x)
        (follow n a m u b l d k q x g) fun t f j δ _ _ _ =>
          Inverses.tests n a t f j δ e (Segment.sections a u) (app u b) (Segment.point a u b)
            (simplex a m u) (R a m u b l d k) x))
def combinedType (n : Nat) := output n restriction
def combinedBody (n : Nat) := lam (verticalType n) fun V => lam (recordType n) fun P =>
  journey n lam fun a m u b l d k q x g => lam a fun e =>
    lam (path (app g b) (start a m b l)) fun i => lam (path (app g e) (finish a m d)) fun j =>
      let α := bin (bin (bin (bin V a b) e (Segment.sections a u)) (app u b) (Segment.point a u b))
        (simplex a m u) (restriction a m u b l d k)
      let β := bin α x (follow n a m u b l d k q x g)
      app β (bin (app (run P a m u b l d k q x g) e) i j)
def combinedInputs (n : Nat) := arr (verticalType n) (arr (recordType n) (combinedType n))
theorem combinedBodyTyped : Every .empty (combinedBody 0).read (combinedInputs 0).read :=
  verified (t := combinedBody 0) (a := combinedInputs 0) 80 (by unfold derivable; decide +kernel)


def combined := bin (combinedBody 0) verticalData records
theorem combinedTyped : Every .empty combined.read (combinedType 0).read :=
  (combinedBodyTyped.app verticalTyped).app recordsTyped
end Loops
end RSTT.FlatParameters.Derivation
