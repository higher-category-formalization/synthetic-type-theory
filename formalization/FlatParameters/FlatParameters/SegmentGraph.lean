import FlatParameters.TraceToGraph
import FlatParameters.MeetTrace

/-! Derive a family of interval graphs with the boundary written using evaluation at zero. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def actual (a m u b l d k : Script) := lam (simplex a m u) fun t =>
  let s := sections a u
  let tail := fun f => sig s fun g => path (app f b) (app g b)
  let left := low a b l t
  pair (sig s tail) left (pair (tail left) (high a d t) (common b t l d k))

def obtainType (n : Nat) := lattice n piT fun a m b e l _ d k _ _ u x =>
  graphOf n a e (sections a u) (app u b) (point a u b)
    (simplex a m u) (restriction a m u b l d k) x

def obtainBody (n : Nat) := lam (descendType n) fun f => lam (completeType n) fun g =>
  lattice n lam fun a m b e l h d k c s u x =>
    let first := bin (bin (bin (bin (bin (bin g a m) b e) l h) d k) c s) u x
    let op := bin (bin (bin (bin f a b) e (sections a u)) (app u b) (point a u b))
      (simplex a m u) (restriction a m u b l d k)
    bin op x first
def obtainInputs (n : Nat) := arr (descendType n) (arr (completeType n) (obtainType n))

theorem obtainBodyTyped : Every .empty (obtainBody 0).read (obtainInputs 0).read :=
  verified (t := obtainBody 0) (a := obtainInputs 0) 80 (by unfold derivable; decide +kernel)


def obtainProof := bin (obtainBody 0) descend complete
theorem obtainTyped : Every .empty obtainProof.read (obtainType 0).read :=
  (obtainBodyTyped.app descendTyped).app completeTyped

end Segment
end RSTT.FlatParameters.Derivation
