import FlatParameters.QinvRule
import FlatParameters.Funext

/-! Endpoint equivalences for directed gluing. The arguments are
first checked with abstract interval data. -/
namespace RSTT.FlatParameters.Derivation.Directed
open TT Script
set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

def shape (a b f d : Script) := sig b fun y => arr d (fiberT a f y)

def make (a b f back l r q : Script) :=
  pair (equiv a b) f (app (app (app (app (app (app q a) b) f) back) l) r)

def funextAt (ext d v f g h : Script) :=
  app (app (app (app (app ext d) (lam d fun _ => v)) f) g) h

def zero (ext q o set a b f : Script) :=
  let d := path o o
  let p := refl o
  let z := shape a b f d
  let fib := fiberT a f
  let toA := lam z fun u => fst (app (snd u) p)
  let entry := fun y t => pair z y (lam d fun _ => t)
  let back := lam a fun x =>
    entry (app f x) (pair (fib (app f x)) x (refl (app f x)))
  let main := fun y t => path (app back (fst t)) (entry y t)
  let step := fun y t => split t (lam (fib y) (main y))
    (lam a fun x => lam (path (app f x) y) fun w =>
      elim 0 b (app f x)
        (lam b fun y' => lam (path (app f x) y') fun w' =>
          main y' (pair (fib y') x w'))
        (refl (app back x)) y w)
  let ret := fun u => path (app back (app toA u)) u
  let left := lam z fun u => split u (lam z ret)
    (lam b fun y => lam (arr d (fib y)) fun k =>
      let t := app k p
      let constant := lam d fun _ => t
      let toK := funextAt ext d (fib y) constant k
        (lam d fun r => ap k (app (app (app (app set o) o) p) r))
      let final := ap (lam (arr d (fib y)) (pair z y)) toK
      joinPath 0 z (app back (fst t)) (entry y t) (pair z y k) (step y t) final)
  let right := lam a fun x => refl x
  make z a toA back left right q

def one (ext q i o e empty apart emptyRec a b f : Script) :=
  let d := path e o
  let z := shape a b f d
  let fib := fiberT a f
  let absurd := fun r v => app (app emptyRec (lam empty fun _ => v))
    (app apart (reversePath 0 i e o r))
  let forward := lam z fst
  let noneAt := fun y => lam d fun r => absurd r (fib y)
  let back := lam b fun y => pair z y (noneAt y)
  let ret := fun u => path (app back (app forward u)) u
  let left := lam z fun u => split u (lam z ret)
    (lam b fun y => lam (arr d (fib y)) fun k =>
      let toK := funextAt ext d (fib y) (noneAt y) k
        (lam d fun r => absurd r (path (app (noneAt y) r) (app k r)))
      ap (lam (arr d (fib y)) (pair z y)) toK)
  let right := lam b fun y => refl y
  make z b forward back left right q

def intervalSet (i : Script) :=
  piT i fun x => piT i fun y => piT (path x y) fun p => piT (path x y) (path p)
def eliminate (v : Script) :=
  piT (arr v (U 0)) fun k => piT v (app k)

def zeroProof := lam (extType 0) fun ext => lam (qinvType 0) fun q =>
  lam (U 0) fun i => lam i fun o => lam (intervalSet i) fun set =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) (zero ext q o set a b)

def zeroSpec := arr (extType 0) (arr (qinvType 0)
  (piT (U 0) fun i => piT i fun o => arr (intervalSet i)
    (piT (U 0) fun a => piT (U 0) fun b => piT (arr a b) fun f =>
      equiv (shape a b f (path o o)) a)))

def oneProof := lam (extType 0) fun ext => lam (qinvType 0) fun q =>
  lam (U 0) fun i => lam i fun o => lam i fun e => lam (U 0) fun empty =>
  lam (arr (path o e) empty) fun apart => lam (eliminate empty) fun emptyRec =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) (one ext q i o e empty apart emptyRec a b)

def oneSpec := arr (extType 0) (arr (qinvType 0)
  (piT (U 0) fun i => piT i fun o => piT i fun e => piT (U 0) fun empty =>
    arr (arr (path o e) empty) (arr (eliminate empty)
      (piT (U 0) fun a => piT (U 0) fun b => piT (arr a b) fun f =>
        equiv (shape a b f (path e o)) b))))

theorem zeroChecked : Every .empty zeroProof.read zeroSpec.read :=
  verified (t := zeroProof) (a := zeroSpec) 100 (by unfold derivable; decide +kernel)

theorem oneChecked : Every .empty oneProof.read oneSpec.read :=
  verified (t := oneProof) (a := oneSpec) 100 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.Directed
