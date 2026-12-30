import FlatParameters.PointedSection

/-! Fundamental theorem of identity types in the object calculus.
A chosen section of the encoding fibers, normalized at the base,
contracts every fiber by two successive path inductions. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def encodePath (i : Nat) (a p x u y : Script) :=
  lam (path x y) fun r => transport i a p x u y r

def encFiber (i : Nat) (a p x u y v : Script) :=
  fiberT (path x y) (encodePath i a p x u y) v

def encBase (i : Nat) (a p x u : Script) :=
  pair (encFiber i a p x u x u) (refl x) (refl u)

def encFamily (i : Nat) (a p x u : Script) :=
  lam (sig a (app p)) fun z => encFiber i a p x u (fst z) (snd z)

def normal (i : Nat) (a p x u : Script) :=
  let d := sig a (app p)
  pointed d (encFamily i a p x u) (pair d x u) (encBase i a p x u)

def recognized (i : Nat) (a p x u : Script) :=
  piT a fun y => eqv (path x y) (app p y) (encodePath i a p x u y)

def recognizeType (i : Nat) := piT (U i) fun a =>
  piT (arr a (U i)) fun p => piT a fun x => piT (app p x) fun u =>
    arr (normal i a p x u) (recognized i a p x u)

def recognize (i : Nat) := lam (U i) fun a =>
  lam (arr a (U i)) fun p => lam a fun x => lam (app p x) fun u =>
  lam (normal i a p x u) fun c =>
  let d := sig a (app p)
  let b := encFiber i a p x u
  let f := encodePath i a p x u
  let center := fun y v => app (fst c) (pair d y v)
  let link := fun y r v q => path (center y v) (pair (b y v) r q)
  let atImage := fun y r => link y r (app (f y) r) (refl (app (f y) r))
  lam a fun y => lam (app p y) fun v =>
    pair (contr (b y v)) (center y v) (lam (b y v) fun w =>
      split w (lam (b y v) (path (center y v))) (lam (path x y) fun r =>
        lam (path (app (f y) r) v) fun q =>
          let walk := elim i a x (lam a fun t => lam (path x t) (atImage t)) (snd c) y r
          elim i (app p y) (app (f y) r) (lam (app p y) fun t =>
            lam (path (app (f y) r) t) (link y r t)) walk v q))

theorem recognizeTyped :
    Every .empty (recognize 0).read (recognizeType 0).read :=
  verified (t := recognize 0) (a := recognizeType 0) 80 (by unfold derivable; decide +kernel)
end RSTT.FlatParameters.Derivation
