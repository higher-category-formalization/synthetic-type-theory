import FlatParameters.RelativeInd

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Convert a commutative square into a path over the base edge.
The only unit computation needed besides J is ap at reflexivity. -/

def comparisonAt (t f g i j p l r : Form) :=
  eq (chain 0 t (app f i) (app g i) (app g j) l (ap g p))
    (chain 0 t (app f i) (app f j) (app g j) (ap f p) r)

def want (a t f g i l j p : Form) :=
  all (eq (app f j) (app g j)) fun r =>
  arr (comparisonAt t f g i j p l r)
    (over 0 a (lam a fun z => eq (app f z) (app g z)) i l j r p)

def fromSquare :=
  lam (U 0) fun a => lam (U 0) fun t => lam (arr a t) fun f => lam (arr a t) fun g =>
  lam a fun i => lam (eq (app f i) (app g i)) fun l =>
  lam a fun j => lam (eq i j) fun p =>
    let x := app f i
    let y := app g i
    let o := eq x y
    let z := lam o fun r =>
      let s := chain 0 t x x y (refl x) r
      lam (eq l s) fun h => chain 0 o l s r h (back 0 o r s (Seam.prepend t x y r))
    induction 0 a i (lam a fun b => lam (eq i b) (want a t f g i l b)) z j p

def fromSquareType :=
  all (U 0) fun a => all (U 0) fun t => all (arr a t) fun f => all (arr a t) fun g =>
  all a fun i => all (eq (app f i) (app g i)) fun l =>
  all a fun j => all (eq i j) (want a t f g i l j)

theorem fromSquareChecked : Every .empty (fromSquare 0) (fromSquareType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Relative
