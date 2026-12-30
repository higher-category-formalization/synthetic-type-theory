import FlatParameters.RelativeClampDiag

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def cutBack :=
  lam thinType fun k =>
  frameArgs lam fun a b e m s v w r d n =>
  lam (bottomJoin a b n) fun low => lam (topMeet a e m) fun high => lam (absorb a n m) fun abs =>
  lam (U 0) fun t => lam (condition a b e m t) fun seg =>
  lam (arr a t) fun f => lam a fun i => lam (tailAt a e n f i) fun h => lam a fun j =>
    let z := six (six (six k a b e m s v) w r d n low high) t seg f i h j
    let x := app f (two n j (two m j i))
    chain 0 t (app f j) x (app f (two m j i))
      (back 0 t x (app f j) (ap f (two abs j i))) z

def clippedFamily (a m f i : Form) :=
  all a fun j => eq (app f j) (app f (two m j i))

def cutType :=
  frameArgs all fun a b e m _ _ _ _ _ n =>
  arr (bottomJoin a b n) (arr (topMeet a e m) (arr (absorb a n m)
  (all (U 0) fun t => arr (condition a b e m t)
    (all (arr a t) fun f => all a fun i => arr (tailAt a e n f i) (clippedFamily a m f i)))))

theorem cutChecked : Every .empty (cutBack 0) (arr thinType cutType 0) :=
  validate (by unfold accepts; decide +kernel)

def cutOp := Expr.two .app (cutBack 0) computed
theorem cutTyped (Γ : Env) : Judges Γ cutOp (cutType 0) := by
  have h : Judges Γ (cutBack 0) (arr thinType cutType 0) := cutChecked.closed 0 Γ
  exact h.app (computedTyped Γ)

def clip := Expr.two .app (evaluate (Lattice.base cutOp) joinB meetH) (.basic .joinAbsorb)
def clipStatement :=
  all (U 0) fun t => arr (TT.segal t)
  (all (arr Form.I t) fun f => all Form.I fun i =>
    arr (tailAt Form.I Form.hi Lattice.join f i) (clippedFamily Form.I meet f i))

theorem clipResult (Γ : Env) : Judges Γ clip (clipStatement 0) := by
  have h := ((((((((cutTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact ((((h.app (.basic .leSelf)).app (.basic .join)).app (joinBTyped Γ)).app (meetHTyped Γ)).app
    (.basic .joinAbsorb)

end RSTT.FlatParameters.Derivation.Relative.Shift
