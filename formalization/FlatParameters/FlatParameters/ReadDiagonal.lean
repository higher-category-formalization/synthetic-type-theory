import FlatParameters.ReadStart
import FlatParameters.SegmentCut
import FlatParameters.CornerAction

/-! The end marking uses ap of the original curried triangle on the comparison of the two order witnesses. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def order (a m i : Script) := lam a (rel m i)
def down (a m : Script) := lam a (Sorting.fiber a m)
def simplex (a m u : Script) := piT a fun i => piT a fun j => arr (rel m i j) (app u i)
def values (a m t : Script) := lam a fun i => uncurried a (order a m i) (app t i)

def common (b t l d k : Script) :=
  ap (bin t b b) (bin (bin k b b) (app l b) (app d b))
def side (a m t b l : Script) := sample a (values a m t) (start a m b l)
def diag (a m t d : Script) := sample a (values a m t) (finish a m d)
def there (n : Nat) (a m u b t l d k x r : Script) :=
  atPath n a u b (values a m t) (start a m b l) x r (finish a m d) (common b t l d k)

def setup (n : Nat) (bind : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script) :=
  bind (U n) fun a => bind (op a) fun m => bind (arr a (U n)) fun u =>
  bind a fun b => bind (lower a m b) fun l => bind (idem a m) fun d =>
  bind (unique a m) fun k => bind (access b (down a m) (start a m b l)) fun q =>
  bind (simplex a m u) fun t => bind (app u b) fun x =>
  bind (path (app (side a m t b l) b) x) (z a m u b l d k q t x)

def targetType (n : Nat) := setup n piT fun a m u b l d k q t x r =>
  piT (slice a m) fun w => arr (path w (finish a m d))
    (path (read n a u b (values a m t) (start a m b l) x r q w)
      (there n a m u b t l d k x r))

def targetBody (n : Nat) := lam (hitType n) fun h => lam (cornerType n) fun c =>
  setup n lam fun a m u b l d k q t x r =>
  lam (slice a m) fun w => lam (path w (finish a m d)) fun e =>
    let op := bin (bin (bin (bin c a (order a m b)) (app u b) (app t b)) b (app l b)) q (app d b)
    let eq := app op (bin (bin k b b) (app l b) (app d b))
    let j := bin (bin (bin h a u) b (down a m)) (start a m b l) q
    let apply := app (bin j (values a m t) x) r
    bin (app (bin apply w (finish a m d)) e) (common b t l d k) eq

def targetInputs (n : Nat) := arr (hitType n) (arr (cornerType n) (targetType n))
theorem targetBodyTyped : Every .empty (targetBody 0).read (targetInputs 0).read :=
  verified (t := targetBody 0) (a := targetInputs 0) 80 (by unfold derivable; decide +kernel)


def target := bin (targetBody 0) (hit 0) corner
theorem targetTyped : Every .empty target.read (targetType 0).read :=
  (targetBodyTyped.app hitTyped).app cornerTyped

end Segment
end RSTT.FlatParameters.Derivation
