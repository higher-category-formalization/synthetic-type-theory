import FlatParameters.Postcompose
import FlatParameters.Projection

/-! Weak funext via the fiber over the identity under postcomposition
by the total projection. The retraction computes on sections by two
applications of J followed by typed Πη. -/
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

open Script

def weakTypeAt (i j : Nat) := piT (U i) fun a => piT (arr a (U j)) fun p =>
  arr (piT a fun x => contr (app p x)) (contr (piT a (app p)))

def transport (i : Nat) (a p x u y q : Script) :=
  elim i a x (lam a fun t => lam (path x t) fun _ => app p t) u y q

def atPoint (i : Nat) (a f g q x : Script) :=
  elim i (arr a a) f (lam (arr a a) fun t => lam (path f t) fun _ =>
    path (app f x) (app t x)) (refl (app f x)) g q

def weakBodyAt (i j : Nat) := lam (postType i) fun map =>
  lam (projectTypeAt i j) fun proj =>
  lam (U i) fun a => lam (arr a (U j)) fun p =>
  lam (piT a fun x => contr (app p x)) fun c =>
  let e := sig a (app p)
  let b := piT a (app p)
  let ef := pair (equiv e a) (projection a p) (app (app (app proj a) p) c)
  let h := app (app (app (app (app map a) e) a) ef) (idF a)
  let act := post a e (fst ef)
  let d := fiberT (arr a e) act (idF a)
  let retract := lam d fun z => lam a fun x =>
    let v := app (fst z) x
    let line := atPoint i a (app act (fst z)) (idF a) (snd z) x
    transport j a p (fst v) (snd v) x line
  let primary := app retract (fst h)
  pair (contr b) primary (lam b fun u =>
    let point := pair d (lam a fun x => pair e x (app u x)) (refl (idF a))
    let first := ap (asT retract (arr d b)) (app (snd h) point)
    joinPath i b primary (app retract point) u first (eta u))

def weakInputsAt (i j : Nat) := arr (postType i) (arr (projectTypeAt i j) (weakTypeAt i j))

def weakType (i : Nat) := weakTypeAt i i
def weakBody (i : Nat) := weakBodyAt i i
def weakInputs (i : Nat) := weakInputsAt i i

theorem weakBodyTyped :
    Every .empty (weakBody 0).read (weakInputs 0).read :=
  verified (t := weakBody 0) (a := weakInputs 0) 80 (by unfold derivable; decide +kernel)

def weakProof := app (app (weakBody 0) postProof) (project 0)

theorem weakFunext : Every .empty weakProof.read (weakType 0).read :=
  (weakBodyTyped.app postTyped).app projectTyped

end RSTT.FlatParameters.Derivation
