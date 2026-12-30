import FlatParameters.ConstantSides

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

def see (t e read u : Script) := lam t fun j => bin read (app u j) e

def otherType (n : Nat) := piT (U n) fun a => piT (U n) fun t =>
  piT (arr a t) fun g => piT (arr a t) fun d => piT (U n) fun Z =>
  piT (U n) fun z => piT (arr z (arr a Z)) fun read => piT z fun x =>
  piT a fun e => piT (arr a z) fun k =>
    arr (piT a fun i => path (bin read (app k i) e) (bin read x i))
      (arr (Inverses.closedFace a t g d z k x)
        (Inverses.closedFace a t g d Z (app read x) (bin read x e)))

def other (n : Nat) := lam (U n) fun a => lam (U n) fun t =>
  lam (arr a t) fun g => lam (arr a t) fun d => lam (U n) fun Z =>
  lam (U n) fun z => lam (arr z (arr a Z)) fun read => lam z fun x =>
  lam a fun e => lam (arr a z) fun k =>
  lam (piT a fun i => path (bin read (app k i) e) (bin read x i)) fun h =>
  lam (Inverses.closedFace a t g d z k x) fun w =>
    let u := see t e read (fst w)
    let side := lam a fun i => joinPath n Z (app u (app g i)) (bin read (app k i) e)
      (bin read x i) (ap (evalAt z e read) (app (fst (snd w)) i)) (app h i)
    let last := lam a fun i => ap (evalAt z e read) (app (snd (snd w)) i)
    let both := prod (Inverses.agree a g u (app read x)) (Inverses.cap a d u (bin read x e))
    pair (Inverses.closedFace a t g d Z (app read x) (bin read x e)) u (pair both side last)
theorem otherTyped : Every .empty (other 0).read (otherType 0).read :=
  verified (t := other 0) (a := otherType 0) 80 (by unfold derivable; decide +kernel)

end Constant
end RSTT.FlatParameters.Derivation
