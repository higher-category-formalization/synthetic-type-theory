import FlatParameters.LoopData

/-! Only the target of the selected edge is initial. Consequently just the second return triangle can be collapsed. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment

def pathsTo (f g x y p : Script) :=
  prod (path (app f p) x) (path (app g p) y)
def resolved (a t g d z v r f j q : Script) :=
  let x := app j q
  let y := app f q
  prod (sig v (pathsTo f j x y)) (Inverses.closedFace a t g d z (app r q) x)

def closeType (n : Nat) := piT (U n) fun a => piT (U n) fun t =>
  piT (arr a t) fun f => piT (arr a t) fun g => piT (arr a t) fun d =>
  piT (U n) fun z => piT (Inverses.types n z) fun m => piT (Inverses.draw a z m) fun r =>
  arr (Inverses.units a z m r) (arr (Inverses.turning a t f g d z m r)
    (piT z fun x => piT z fun y => piT (bin m x y) fun p => arr (bin m y x)
      (arr (Inverses.initial z m y) (Inverses.closedFace a t g d z (app (bin r x y) p) y))))

def closeBody (n : Nat) := lam (Inverses.flattenType n) fun H =>
  lam (U n) fun a => lam (U n) fun t =>
  lam (arr a t) fun f => lam (arr a t) fun g => lam (arr a t) fun d =>
  lam (U n) fun z => lam (Inverses.types n z) fun m => lam (Inverses.draw a z m) fun r =>
  lam (Inverses.units a z m r) fun I => lam (Inverses.turning a t f g d z m r) fun C =>
  lam z fun x => lam z fun y => lam (bin m x y) fun p => lam (bin m y x) fun q =>
  lam (Inverses.initial z m y) fun u =>
    let both := bin (bin C x y) p q
    let h := bin (bin (bin (bin H a t) g d) z y) (app (bin r x y) p) (bin m y y)
    bin (bin h (bin r y y) (app I y)) (app u y) (snd both)
def closeInputs (n : Nat) := arr (Inverses.flattenType n) (closeType n)
theorem closeBodyTyped : Every .empty (closeBody 0).read (closeInputs 0).read :=
  verified (t := closeBody 0) (a := closeInputs 0) 80 (by unfold derivable; decide +kernel)

def close := app (closeBody 0) Inverses.flattenProof
theorem closeTyped : Every .empty close.read (closeType 0).read :=
  closeBodyTyped.app Inverses.flattenTyped
end Constant
end RSTT.FlatParameters.Derivation
