import FlatParameters.TraceFaces
import FlatParameters.TraceIdentity

/-! Realize all marked triangles by intervals with the correct markings at both ends and supply the constant ones. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def output (n : Nat) := journey n piT fun a m u b l d k _ x g => piT a fun e =>
  arr (path (app g b) (start a m b l)) (arr (path (app g e) (finish a m d))
    (marked n a b e (sections a u) (app u b) (point a u b)
      (simplex a m u) (restriction a m u b l d k) x))

def resultBody (n : Nat) := lam (fromType n) fun i => lam (toType n) fun j =>
  lam (unitType n) fun w =>
  journey n lam fun a m u b l d k q x g => lam a fun e =>
  lam (path (app g b) (start a m b l)) fun α => lam (path (app g e) (finish a m d)) fun β =>
    let z := based a u b x
    let v := vertical a m u b l d k x
    let src := sourceAt a m u b l d k x
    let dst := targetAt n a m u b l d k x
    let r := follow n a m u b l d k q x g
    let act := fun f => run f a m u b l d k q x g
    let tail := prod (piT v fun t => path (bin r t e) (app dst t))
      (piT z (station a v r))
    pair (traced a b e z v src dst) r
      (pair (record a b e z v src dst r) (app (act i) α) (pair tail (bin (act j) e β) (act w)))
def resultInputs (n : Nat) :=
  arr (fromType n) (arr (toType n) (arr (unitType n) (output n)))
theorem resultBodyTyped : Every .empty (resultBody 0).read (resultInputs 0).read :=
  verified (t := resultBody 0) (a := resultInputs 0) 80 (by unfold derivable; decide +kernel)


def packaged := app (bin (resultBody 0) fromProof toProof) unitProof
theorem packagedTyped : Every .empty packaged.read (output 0).read :=
  ((resultBodyTyped.app fromTyped).app toTyped).app unitTyped
end Segment
end RSTT.FlatParameters.Derivation
