import FlatParameters.LocalVertical
import FlatParameters.ReadDiagonal
import FlatParameters.InitialObjects

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

namespace Segment
open Script Sorting

def record (a b e z v src dst draw : Script) :=
  prod (piT v fun m => path (bin draw m b) (app src m))
    (prod (piT v fun m => path (bin draw m e) (app dst m))
      (piT z fun y => sig v fun m => Inverses.constant a (app draw m) y))
def traced (a b e z v src dst : Script) :=
  sig (Inverses.traces a z v) (record a b e z v src dst)

def first (s p t r x : Script) :=
  lam (Vertical.vertical s p t r x) fun m =>
    Vertical.start s p x (app r (fst m)) (snd m)
def last (n : Nat) (s y p t r x : Script) :=
  lam (Vertical.vertical s p t r x) fun m =>
    Vertical.finish n s y p x (app r (fst m)) (snd m)
def marked (n : Nat) (a b e s y p t r x : Script) :=
  traced a b e (fiberT s p x) (Vertical.vertical s p t r x)
    (first s p t r x) (last n s y p t r x)

def low (a b l t : Script) := lam a fun i => app (bin t i b) (app l i)
def high (a d t : Script) := lam a fun i => app (bin t i i) (app d i)
def restriction (a m u b l d k : Script) := lam (simplex a m u) fun t =>
  Selection.sides (sections a u) (point a u b) (low a b l t) (high a d t) (common b t l d k)
def vertical (a m u b l d k x : Script) :=
  Vertical.vertical (sections a u) (point a u b) (simplex a m u) (restriction a m u b l d k) x
def sourceAt (a m u b l d k x : Script) :=
  first (sections a u) (point a u b) (simplex a m u) (restriction a m u b l d k) x
def targetAt (n : Nat) (a m u b l d k x : Script) :=
  last n (sections a u) (app u b) (point a u b) (simplex a m u) (restriction a m u b l d k) x

abbrev Arg := Script → Script → Script → Script → Script → Script → Script → Script → Script → Script → Script
def journey (n : Nat) (bind : Script → (Script → Script) → Script) (body : Arg) :=
  bind (U n) fun a => bind (op a) fun m => bind (arr a (U n)) fun u =>
  bind a fun b => bind (lower a m b) fun l => bind (idem a m) fun d =>
  bind (unique a m) fun k => bind (access b (down a m) (start a m b l)) fun q =>
  bind (app u b) fun x => bind (arr a (slice a m)) (body a m u b l d k q x)
def follow (n : Nat) (a m u b l d k q x g : Script) :=
  lam (vertical a m u b l d k x) fun v => lam a fun i =>
    read n a u b (values a m (fst v)) (start a m b l) x (snd v) q (app g i)
def followType (n : Nat) := journey n piT fun a m u b l d k _ x _ =>
  Inverses.traces a (based a u b x) (vertical a m u b l d k x)
def followOp (n : Nat) := journey n lam (follow n)

theorem followOpTyped : Every .empty (followOp 0).read (followType 0).read :=
  verified (t := followOp 0) (a := followType 0) 80 (by unfold derivable; decide +kernel)



end Segment
end RSTT.FlatParameters.Derivation
