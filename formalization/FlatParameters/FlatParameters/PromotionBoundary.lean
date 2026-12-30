import FlatParameters.LimitTotal

/-! Preserve the path at the common vertex. A section of evaluation
with a specified homotopy suffices, even without a strict unit. -/

namespace RSTT.FlatParameters.Derivation.Promotion
open TT Script
open Sorting (bin)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def other (g k l y : Script) := sig g fun w => path (app k y) (app l w)
def rim (s g k l : Script) := sig s (other g k l)
def corner (s g k l y w p : Script) :=
  pair (rim s g k l) y (pair (other g k l y) w p)
def head (a k f : Script) := lam a fun i => app k (app f i)
def segment (a k l f w : Script) := fiberT a (head a k f) (app l w)
def pairAt (a k l f w x p : Script) := pair (segment a k l f w) x p
def chosen (s g k l f w z : Script) := corner s g k l (app f (fst z)) w (snd z)
def data (n : Nat) (bind : Script → (Script → Script) → Script)
    (body : Script → Script → Script → Script → Script → Script → Script) :=
  bind (U n) fun a => bind (U n) fun s => bind (U n) fun g =>
  bind (arr s a) fun k => bind (arr g a) fun l => bind (arr a s) (body a s g k l)

def agreeType (n : Nat) := data n piT fun a s g k l f =>
  arr (homId a (head a k f)) (piT g fun w => piT g fun v =>
    arr (path w v) (piT (segment a k l f w) fun z => piT (segment a k l f v) fun t =>
      path (chosen s g k l f w z) (chosen s g k l f v t)))

def agreeBody (n : Nat) := lam (deformType n) fun deformation =>
  data n lam fun a s g k l f =>
  lam (homId a (head a k f)) fun u =>
  lam g fun w => lam g fun v => lam (path w v) fun p =>
    let b := segment a k l f w
    let c := bin (bin deformation a (head a k f)) u (app l w)
    let r := lam b fun y => lam b fun z =>
      let q := joinPath n b y (fst c) z
        (reversePath n b (fst c) y (app (snd c) y)) (app (snd c) z)
      ap (asT (lam b (chosen s g k l f w)) (arr b (rim s g k l))) (asT q (path y z))
    let d := lam g fun j => lam (path w j) fun _ =>
      piT b fun y => piT (segment a k l f j) fun z =>
        path (chosen s g k l f w y) (chosen s g k l f j z)
    elim n g w d r v p
def agreeArgs (n : Nat) := arr (deformType n) (agreeType n)

theorem agreeChecked : Every .empty (agreeBody 0).read (agreeArgs 0).read :=
  verified (t := agreeBody 0) (a := agreeArgs 0) 62 (by unfold derivable; decide +kernel)

def agree := app (agreeBody 0) (deform 0)
theorem agreeReady : Every .empty agree.read (agreeType 0).read :=
  agreeChecked.app deformTyped

end RSTT.FlatParameters.Derivation.Promotion
