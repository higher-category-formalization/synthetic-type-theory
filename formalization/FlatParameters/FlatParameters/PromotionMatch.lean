import FlatParameters.PromotionBoundary

/-! A family of triangles with normalized first side and correct
diagonal gives a section of the full restriction map at every
prescribed path between the two initial objects. -/

namespace RSTT.FlatParameters.Derivation.Promotion
open TT Script
open Sorting (bin)
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def block (op a s g k l f : Script) := bin (bin (bin op a s) g k) l f
def normalize (a k f : Script) := homId a (head a k f)
def comparison (g k l f z : Script) :=
  piT g fun w => path (app k (app f (app l w))) (app l (app z w))
def readBack (s g k l f z p w : Script) :=
  corner s g k l (app f (app l w)) (app z w) (app p w)
def matchType (n : Nat) := data n piT fun a s g k l f =>
  arr (normalize a k f) (piT (arr g g) fun z => arr (homId g z)
    (piT (comparison g k l f z) fun q => piT a fun x => piT g fun w =>
      piT (path (app k (app f x)) (app l w)) fun p =>
        path (readBack s g k l f z q w) (corner s g k l (app f x) w p)))

def matchBody (n : Nat) := lam (agreeType n) fun eq =>
  data n lam fun a s g k l f =>
  lam (normalize a k f) fun u => lam (arr g g) fun z => lam (homId g z) fun v =>
  lam (comparison g k l f z) fun q => lam a fun x => lam g fun w =>
  lam (path (app k (app f x)) (app l w)) fun p =>
    let r := bin (bin (block eq a s g k l f) u (app z w)) w (app v w)
    bin r (pairAt a k l f (app z w) (app l w) (app q w)) (pairAt a k l f w x p)

def matchArgs (n : Nat) := arr (agreeType n) (matchType n)

theorem matchChecked : Every .empty (matchBody 0).read (matchArgs 0).read :=
  verified (t := matchBody 0) (a := matchArgs 0) 60 (by unfold derivable; decide +kernel)

def matchOp := app (matchBody 0) agree
theorem matchReady : Every .empty matchOp.read (matchType 0).read :=
  matchChecked.app agreeReady

end RSTT.FlatParameters.Derivation.Promotion
