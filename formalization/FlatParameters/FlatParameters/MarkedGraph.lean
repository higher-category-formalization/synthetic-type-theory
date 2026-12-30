import FlatParameters.TraceBoundary

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def edges (z _b v h l : Script) := lam z fun x => lam z fun y =>
  fiberT v h (bin l x y)
def realize (z _b v h l draw : Script) := lam z fun x => lam z fun y =>
  lam (fiberT v h (bin l x y)) fun p => app draw (fst p)
def accessGraph (n : Nat) (bind : Script → (Script → Script) → Script)
    (w : Script → Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script) :=
  Segment.signature n bind fun b z l f g =>
  bind (U n) fun v => bind (arr v b) fun h =>
  bind (U n) fun a => bind a fun t => bind a fun e => bind (Inverses.traces a z v) fun r =>
  bind (record a t e z v (lam v fun j => app f (app h j)) (lam v fun j => app g (app h j)) r)
    (w b z l f g v h a t e r)

def topType (n : Nat) := accessGraph n piT fun b z l _ g v h a _ e r _ =>
  arr (coords b z l g) (Inverses.atTop a e z (edges z b v h l) (realize z b v h l r))

def topOp (n : Nat) := accessGraph n lam fun b z l _ g v h _ _ e r k =>
  lam (coords b z l g) fun c => lam z fun x => lam z fun y =>
  lam (fiberT v h (bin l x y)) fun p =>
    let s := bin r (fst p) e
    let m := app g (app h (fst p))
    let d := app g (bin l x y)
    let w := app (fst (snd k)) (fst p)
    let q := joinPath n z m d y (ap g (snd p)) (bin c x y)
    joinPath n z s m y w q

def identityType (n : Nat) := accessGraph n piT fun b z l f g v h a _ _ r _ =>
  arr (honest b z l f g) (Inverses.units a z (edges z b v h l) (realize z b v h l r))
def identityOp (n : Nat) := accessGraph n lam fun b z l f g v h a t e r k =>
  lam (honest b z l f g) fun w => lam z fun x =>
    let u := app (snd (snd k)) x
    let j := fst u
    let start := joinPath n z (app f (app h j)) (bin r j t) x
      (reversePath n z (bin r j t) (app f (app h j)) (app (fst k) j)) (app (snd u) t)
    let stop := joinPath n z (app g (app h j)) (bin r j e) x
      (reversePath n z (bin r j e) (app g (app h j)) (app (fst (snd k)) j)) (app (snd u) e)
    let p := bin (app (bin w (app h j) x) x) start stop
    let m := fiberT v h (bin l x x)
    let q := pair m j p
    pair (Inverses.unitAt a m (bin (realize z b v h l r) x x) x) q (snd u)

theorem topOpTyped : Every .empty (topOp 0).read (topType 0).read :=
  verified (t := topOp 0) (a := topType 0) 80 (by unfold derivable; decide +kernel)

theorem identityOpTyped : Every .empty (identityOp 0).read (identityType 0).read :=
  verified (t := identityOp 0) (a := identityType 0) 80 (by unfold derivable; decide +kernel)



end Segment
end RSTT.FlatParameters.Derivation
