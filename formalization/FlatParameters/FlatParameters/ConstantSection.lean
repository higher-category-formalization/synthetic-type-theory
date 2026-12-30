import FlatParameters.ConstantCriterion

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Constant
open Script Sorting Compose

open Segment

def evalSource (a Z b : Script) := lam (arr a Z) fun s => app s b
def flatTriangle (a m Z : Script) := piT a fun i => piT a fun j => arr (rel m i j) Z
def restriction (a m Z b l d k : Script) := lam (flatTriangle a m Z) fun t =>
  Selection.sides (arr a Z) (evalSource a Z b) (low a b l t) (high a d t) (Segment.common b t l d k)
def mark (a m Z b l d k x : Script) :=
  Vertical.vertical (arr a Z) (evalSource a Z b) (flatTriangle a m Z)
    (Constant.restriction a m Z b l d k) x
def vert (a m s : Script) := lam a fun i => lam a fun j => lam (rel m i j) fun _ => app s j
def element (a m Z b l d k s : Script) :=
  pair (mark a m Z b l d k (app s b)) (vert a m s) (refl (app s b))
def triangleAt (a m Z b l d k x : Script) := lam (mark a m Z b l d k x) fun p =>
  lam (triangle a m) fun t => app (bin (fst p) (fst t) (fst (snd t))) (snd (snd t))
def face (a m b l : Script) := lam a fun i => mk a m i b (app l i)
def topFace (a m e h : Script) := lam a fun i => mk a m e i (app h i)
def diag (a m d : Script) := lam a fun i => mk a m i i (app d i)
def source (a m Z b l d k x : Script) :=
  Segment.first (arr a Z) (evalSource a Z b) (flatTriangle a m Z) (Constant.restriction a m Z b l d k) x
def target (n : Nat) (a m Z b l d k x : Script) :=
  Segment.last n (arr a Z) Z (evalSource a Z b) (flatTriangle a m Z)
    (Constant.restriction a m Z b l d k) x
def reading (a Z b x : Script) := readOut (arr a Z) (evalSource a Z b) x

def header (n : Nat) (bind : Script → (Script → Script) → Script)
    (act : Script → Script → Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (op a) fun m => bind (U n) fun Z => bind a fun b =>
  bind (lower a m b) fun l => bind (idem a m) fun d => bind (unique a m) fun k =>
  bind Z (act a m Z b l d k)
def rules (n : Nat) := header n piT fun a m Z b l d k x =>
  compatible a (face a m b l) (Constant.diag a m d) (mark a m Z b l d k x) (reading a Z b x)
    (source a m Z b l d k x) (target n a m Z b l d k x) (triangleAt a m Z b l d k x)
def observations (n : Nat) := header n lam fun a m Z b l d k x =>
  lam (mark a m Z b l d k x) fun p =>
    let u := app (triangleAt a m Z b l d k x) p
    let s := low a b l (fst p)
    let t := high a d (fst p)
    pair (prod (Inverses.agree a (face a m b l) u s) (Inverses.agree a (Constant.diag a m d) u t))
      (lam a fun i => refl (app s i)) (lam a fun i => refl (app t i))
theorem observationsTyped : Every .empty (observations 0).read (rules 0).read :=
  verified (t := observations 0) (a := rules 0) 80 (by unfold derivable; decide +kernel)

end Constant
end RSTT.FlatParameters.Derivation
