import FlatParameters.MarkedTrace

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def run (f : Script) : Arg := fun a m u b l d k q x g =>
  bin (bin (bin (bin (bin f a m) u b) l d) k q) x g
def fromType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  arr (path (app g b) (start a m b l)) (piT (vertical a m u b l d k x) fun w =>
    path (bin (follow n a m u b l d k q x g) w b) (app (sourceAt a m u b l d k x) w))

def fromBody (n : Nat) := lam (sourceType n) fun h =>
  journey n lam fun a m u b l d k q x g =>
    lam (path (app g b) (start a m b l)) fun e => lam (vertical a m u b l d k x) fun w =>
      let j := bin (bin (bin h a u) b (down a m)) (start a m b l) q
      let apply := app (bin j (values a m (fst w)) x) (snd w)
      bin apply (app g b) e

def toType (n : Nat) := journey n piT fun a m u b l d k q x g =>
  piT a fun e => arr (path (app g e) (finish a m d)) (piT (vertical a m u b l d k x) fun w =>
    path (bin (follow n a m u b l d k q x g) w e) (app (targetAt n a m u b l d k x) w))

def toBody (n : Nat) := lam (hitType n) fun h => lam (cornerType n) fun c =>
  journey n lam fun a m u b l d k q x g =>
    lam a fun e => lam (path (app g e) (finish a m d)) fun p =>
    lam (vertical a m u b l d k x) fun w =>
      let t := fst w
      let op := bin (bin (bin (bin c a (order a m b)) (app u b) (app t b)) b (app l b)) q (app d b)
      let eq := app op (bin (bin k b b) (app l b) (app d b))
      let j := bin (bin (bin h a u) b (down a m)) (start a m b l) q
      let apply := app (bin j (values a m t) x) (snd w)
      bin (app (bin apply (app g e) (finish a m d)) p) (common b t l d k) eq

def fromInputs (n : Nat) := arr (sourceType n) (fromType n)
def toInputs (n : Nat) := arr (hitType n) (arr (cornerType n) (toType n))

theorem fromBodyTyped : Every .empty (fromBody 0).read (fromInputs 0).read :=
  verified (t := fromBody 0) (a := fromInputs 0) 80 (by unfold derivable; decide +kernel)

theorem toBodyTyped : Every .empty (toBody 0).read (toInputs 0).read :=
  verified (t := toBody 0) (a := toInputs 0) 80 (by unfold derivable; decide +kernel)
def fromProof := app (fromBody 0) source
def toProof := bin (toBody 0) (hit 0) corner
theorem fromTyped : Every .empty fromProof.read (fromType 0).read :=
  fromBodyTyped.app sourceTyped
theorem toTyped : Every .empty toProof.read (toType 0).read :=
  (toBodyTyped.app hitTyped).app cornerTyped


end Segment
end RSTT.FlatParameters.Derivation
