import FlatParameters.MarkedForget

/-! Composition of diagrams on segments from pointwise triangles. The stored edge at i is the diagonal evaluated at the first coordinate of the segment. -/

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000

namespace Compose
open Script Sorting

def shape (n : Nat) (binder : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script → Script → Script → Script) :=
  binder (U n) fun a => binder a fun b => binder a fun e => binder (U n) fun t =>
  binder (arr a t) fun f => binder (arr a t) fun g => binder (arr a t) (z a b e t f g)

def result (a t f g d z v r x y : Script) :=
  sig (arr t z) fun h =>
    prod (Inverses.agree a f h (app r x)) (prod (Inverses.agree a g h (app r y))
      (sig v fun s => Inverses.agree a d h (app r s)))
def comp (a b e t f g d z v r : Script) := piT v fun x => piT v fun y =>
  arr (path (bin r x e) (bin r y b)) (result a t f g d z v r x y)

def carrier (a k p : Script) := piT a fun i => arr (app k i) (app p i)
def positions (a k : Script) := piT a fun i => arr (app k i) a
def sec (a p : Script) := piT a (app p)
def showAt (a k p j : Script) := lam (carrier a k p) fun x => lam a fun s =>
  Segment.sample a x (app j s)
def coincides (a l h x y : Script) :=
  piT a fun i => path (bin x i (app h i)) (bin y i (app l i))
def side (a f j x i u : Script) := piT a fun s => path (app u (app f s)) (bin x i (bin j s i))
def tail (a d j v i u : Script) := piT a fun s =>
  path (app u (app d s)) (app u (app d (bin v i (bin j s i))))
def atPoint (a t f g d j v p x y i : Script) :=
  sig (arr t (app p i)) fun u =>
    prod (side a f j x i u) (prod (side a g j y i u) (tail a d j v i u))
def diagrams (a t f g d j v p x y : Script) := piT a (atPoint a t f g d j v p x y)

def assemble (a t h : Script) := lam t fun w => lam a fun i => app (fst (app h i)) w
def store (a k v d h : Script) := lam a fun i => lam (app k i) fun r =>
  app (fst (app h i)) (app d (bin v i r))
def withSections (n : Nat) (binder : Script → (Script → Script) → Script)
    (z : Script → Script → Script → Script → Script → Script → Script → Script →
      Script → Script → Script → Script → Script → Script → Script) :=
  shape n binder fun a b e t f g d =>
  binder (arr a (U n)) fun k => binder (arr a (sec a k)) fun j =>
  binder (positions a k) fun v => binder (arr a (U n)) fun p =>
  binder (carrier a k p) fun x => binder (carrier a k p) fun y =>
  binder (diagrams a t f g d j v p x y) (z a b e t f g d k j v p x y)

def firstType (n : Nat) := withSections n piT fun a _ _ t f _ _ k j _ p x _ h =>
  Inverses.agree a f (assemble a t h) (app (showAt a k p j) x)
def firstBody (n : Nat) := lam (extType n) fun ext =>
  withSections n lam fun a _ _ t f _ _ k j _ p x _ h =>
    let g := assemble a t h
    let r := showAt a k p j
    lam a fun s => app (bin (bin ext a p) (app g (app f s)) (bin r x s))
      (lam a fun i => app (fst (snd (app h i))) s)
def firstInputs (n : Nat) := arr (extType n) (firstType n)
theorem firstBodyTyped : Every .empty (firstBody 0).read (firstInputs 0).read :=
  verified (t := firstBody 0) (a := firstInputs 0) 80 (by unfold derivable; decide +kernel)


def first := app (firstBody 0) extProof
theorem firstTyped : Every .empty first.read (firstType 0).read := firstBodyTyped.app funext
end Compose
end RSTT.FlatParameters.Derivation
