import FlatParameters.PromotionFibers
import FlatParameters.PromotionBoundary
import FlatParameters.SelectionTest

/-! Move a chosen extension to any specified local side. The path between the initial vertices is part of the comparison. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Restricted
open TT Script Sorting
set_option maxRecDepth 24000
set_option maxHeartbeats 4300000

def sideLabels (s g k l q : Script) := lam (rim s g k l) fun z => app q (fst z)
def extendAt (s g k l w : Script) := lam (rim s g k l) fun z => app w (fst (snd z))

def uniqueAt (a s k q : Script) := piT a fun x => isProp (Selection.tagged s k q x)
def hypotheses (n : Nat) (bind : Script → (Script → Script) → Script)
    (op : Script → Script → Script → Script → Script → Script → Script → Script →
        Script → Script → Script → Script → Script → Script → Script) :=
  Promotion.data n bind fun a s g k l f =>
    bind (U n) fun t => bind (arr t (rim s g k l)) fun r => bind (arr s (U n)) fun q =>
    bind (mereOver s q) fun h => bind (uniqueAt a s k q) fun u =>
    bind (homId a (head a k f)) fun p =>
    bind (piT a fun x => app q (app f x)) fun v =>
    bind (arr g t) (op a s g k l f t r q h u p v)

def solves (a s g k l f r w : Script) :=
  piT a fun x => piT g fun z => piT (path (app k (app f x)) (app l z)) fun p =>
    path (app r (app w z)) (corner s g k l (app f x) z p)
def allSides (s g k l r q w : Script) :=
  piT s fun y => piT g fun z => piT (path (app k y) (app l z)) fun p =>
    arr (app q y) (path (app r (app w z)) (corner s g k l y z p))

def slide (n : Nat) := hypotheses n lam fun a s g k l f _ r q _ u p v w =>
  lam (solves a s g k l f r w) fun c =>
  lam s fun y => lam g fun z => lam (path (app k y) (app l z)) fun e =>
  lam (app q y) fun d =>
    let x := app l z
    let y' := app f x
    let j := app p x
    let b := Selection.tagged s k q x
    let i := Selection.asTag s k q x y' j (app v x)
    let h := Selection.asTag s k q x y e d
    let get := lam b fun m => corner s g k l (fst m) z (fst (snd m))
    let m := ap get (bin (app u x) i h)
    joinPath n (rim s g k l) (app r (app w z))
      (corner s g k l y' z j) (corner s g k l y z e) (app (bin c x z) j) m
def slideType (n : Nat) := hypotheses n piT fun a s g k l f _ r q _ _ _ _ w =>
  arr (solves a s g k l f r w) (allSides s g k l r q w)

theorem slideChecked : Every .empty (slide 0).read (slideType 0).read :=
  verified (t := slide 0) (a := slideType 0) 100 (by unfold derivable; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Restricted
