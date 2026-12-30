import FlatParameters.PromotionTriangleExt

/-! Use vertex detection only after proving the vertex conditions for the interpolation. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Interpolation
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def detection (a b e m d : Form) := all (arr a (pathSystem a m d)) fun k =>
  arr (stationary a b m k b b) (arr (stationary a b m k e b)
    (arr (stationary a b m k e e) (eq (app k b) (app k e))))

def hypotheses (bind : Disjunction.Binder) (a b e m n d u : Form)
    (k : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (Relative.Lattice.absorb a n m) fun z =>
  bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (middleValue a b e m n) fun c => bind (detection a b e m d) fun ext =>
  bind (two d e b) fun x =>
  bind (throughMiddle a b e u v w x) (k z v w c ext x)

def conclude := lam beginType fun startAt => lam endType fun stopAt =>
  lam diagonalType fun diag => lam middleType fun mid => lam compareSpec fun matchEnds =>
  faces lam fun a b e m n r h l t v w d u =>
  hypotheses lam a b e m n d u fun z bot top c ext x q =>
    let instantiate := fun f => app (six (six f a b e m n r) h l t v w d) u
    let k := phase a m n l t u
    let f := first a m r u
    let g := last a m r u
    let left := two (instantiate diag) z b
    let middle := five (instantiate mid) bot top c x q
    let right := two (instantiate diag) z e
    let atEnds := four ext k left middle right
    five (six matchEnds a b e m d k) f g (instantiate startAt) (instantiate stopAt) atEnds

def conclusion (a b e m n r d u : Form) := hypotheses all a b e m n d u fun _ _ _ _ _ _ _ =>
  eq (first a m r u) (last a m r u)
def concludeType := faces all fun a b e m n r _ _ _ _ _ d u => conclusion a b e m n r d u
def concludeArgs := arr beginType (arr endType (arr diagonalType (arr middleType
  (arr compareSpec concludeType))))

theorem concludeChecked : Every .empty (conclude 0) (concludeArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def concludeOp :=
  let k := fun f => app f compareAt 0
  Expr.two .app (evaluate (evaluate (conclude 0) (k beginAt) (k endAt))
    (k diagonalTerm) (k middleTerm)) compareOp

theorem concludeReady : Every .empty concludeOp (concludeType 0) :=
  by
    have a : Every .empty (app beginAt compareAt 0) (beginType 0) := beginChecked.app compareChecked
    have b : Every .empty (app endAt compareAt 0) (endType 0) := endChecked.app compareChecked
    have d : Every .empty (app diagonalTerm compareAt 0) (diagonalType 0) :=
      diagonalChecked.app compareChecked
    have m : Every .empty (app middleTerm compareAt 0) (middleType 0) :=
      middleChecked.app compareChecked
    exact ((((concludeChecked.app a).app b).app d).app m).app compareReady

end RSTT.FlatParameters.Derivation.Promotion.Interpolation
