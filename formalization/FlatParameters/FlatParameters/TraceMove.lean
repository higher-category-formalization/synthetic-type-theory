import FlatParameters.TraceCover

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Trace
open Script Sorting Compose

def moveType (n : Nat) := params n piT fun a b e t f g d z w c v r =>
  piT (U n) fun u => piT (Inverses.traces a w u) fun s =>
  let k := after a v r c
  arr (faithful z c) (arr (covers a v k u s) (arr (covers a u s v k)
    (arr (comp a b e t f g d z v r) (comp a b e t f g d w u s))))
def moveBody (n : Nat) := lam (mappedType n) fun m => lam (changeType n) fun j =>
  params n lam fun a b e t f g d z w c v r =>
    lam (U n) fun u => lam (Inverses.traces a w u) fun s =>
    let k := after a v r c
    lam (faithful z c) fun q => lam (covers a v k u s) fun l =>
    lam (covers a u s v k) fun h => lam (comp a b e t f g d z v r) fun p =>
      let α := bin (args m a b e t f g d z w c v r) q p
      app (bin (args j a b e t f g d w v k u s) l h) α
def moveInputs (n : Nat) := arr (mappedType n) (arr (changeType n) (moveType n))
theorem moveBodyTyped : Every .empty (moveBody 0).read (moveInputs 0).read :=
  verified (t := moveBody 0) (a := moveInputs 0) 80 (by unfold derivable; decide +kernel)


def move := bin (moveBody 0) mapped (changeOfIndex 0)
theorem moveTyped : Every .empty move.read (moveType 0).read :=
  (moveBodyTyped.app mappedTyped).app changeOfIndexTyped
end Trace
end RSTT.FlatParameters.Derivation
