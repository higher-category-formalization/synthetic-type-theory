import FlatParameters.LoopTurn
import FlatParameters.ReturnData

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Loops
open Script Sorting Compose

open Segment

def shaped (n : Nat) (op : Script → (Script → Script) → Script) (a b e z v r : Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script) :=
  op (U n) fun t => op (arr a t) fun f => op (arr a t) fun g => op (arr a t) fun d =>
  op (path (app d b) (app f b)) fun i => op (path (app d e) (app g e)) fun j =>
  op (comp a b e t f g d z v r) (w t f g d i j)

def dataType (n : Nat) := accessGraph n piT fun B z l u w v h a b e r _ =>
  arr (honest B z l u w) (arr (isSource z l u) (arr (coords B z l w)
    (shaped n piT a b e z v r fun t f g d _ _ _ =>
      Inverses.data a t f g d e z (edges z B v h l))))

def toGraph (op B z l u w v h a b e r k : Script) :=
  bin (bin (bin (bin (bin (bin op B z) l u) w v) h a) b e) r k

def dataBody (n : Nat) := lam (srcType n) fun S => lam (topType n) fun E =>
  lam (identityType n) fun I => lam (classifyType n) fun K => lam (turnType n) fun P =>
  accessGraph n lam fun B z l u w v h a b e r k =>
  lam (honest B z l u w) fun L => lam (isSource z l u) fun U' => lam (coords B z l w) fun W =>
  shaped n lam a b e z v r fun t f g d i j c =>
    let use := fun op => toGraph op B z l u w v h a b e r k
    let start := app (use S) U'
    let stop := app (use E) W
    let loops := app (use I) L
    let exactAt := app (use K) L
    let op := bin (bin (bin (bin (bin (bin P a b) e t) f g) d i) j z) v r
    let both := app (bin (bin (bin op c B) h l) exactAt start) stop
    let m := edges z B v h l
    let y := realize z B v h l r
    let tail := prod (Inverses.units a z m y) (Inverses.turning a t f g d z m y)
    let full := prod (Inverses.atTop a e z m y) tail
    pair (Inverses.data a t f g d e z m) y (pair full stop (pair tail loops both))

def dataInputs (n : Nat) := arr (srcType n) (arr (topType n) (arr (identityType n)
  (arr (classifyType n) (arr (turnType n) (dataType n)))))
theorem dataBodyTyped : Every .empty (dataBody 0).read (dataInputs 0).read :=
  verified (t := dataBody 0) (a := dataInputs 0) 80 (by unfold derivable; decide +kernel)


def package := app (bin (bin (dataBody 0) (src 0) (topOp 0)) (identityOp 0) (identify 0)) turn
theorem packageTyped : Every .empty package.read (dataType 0).read :=
  ((((dataBodyTyped.app srcTyped).app topOpTyped).app identityOpTyped).app identifyTyped).app turnTyped
end Loops
end RSTT.FlatParameters.Derivation
