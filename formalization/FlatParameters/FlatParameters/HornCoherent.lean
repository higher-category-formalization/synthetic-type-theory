import FlatParameters.HornBound

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! A Segal filler for a composable pair with an equality at
the common vertex. A higher equality records how the restriction
paths compare with that chosen equality. -/

def variables (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr a t) fun x => bind (arr a t) fun y =>
  bind (eq (app x e) (app y b)) (body a b e m s v w r t seg x y)

def arrangement (a b e m v w r t x y h : Form) :=
  sum (arr (tri a m) t) (edgePair a b e m v w r t x y h)

def coherent :=
  lam boundType fun k => lam compatibleType fun d =>
  variables lam fun a b e m s v w r t seg x y h =>
    let z := five (five d a b e m s) t seg x y h
    let f := fst z
    let g := six (six (two k a b) e m s v w r) t x y h f (snd z)
    pair (arrangement a b e m v w r t x y h) f g

def coherentType := variables all fun a b e m _ v w r t _ x y h =>
  arrangement a b e m v w r t x y h

def coherentInputs := arr boundType (arr compatibleType coherentType)
theorem coherentChecked : Every .empty (coherent 0) (coherentInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def before := app coherent boundOp
theorem beforeReady : Every .empty (before 0) (arr compatibleType coherentType 0) :=
  coherentChecked.app boundReady

def coherentOp := Expr.two .app (before 0) compatibleOp
theorem coherentTyped (Γ : Env) : Judges Γ coherentOp (coherentType 0) := by
  have h : Judges Γ (before 0) (arr compatibleType coherentType 0) := beforeReady.closed 0 Γ
  exact h.app (compatibleTyped Γ)

def orderVertex (f : Form) := lam (TT.Form.le Form.lo Form.hi) fun q =>
  app f (TT.triangleAt Form.hi Form.lo q)
def compareOrder := four (constant .orderUnique) Form.lo Form.hi
  (app (constant .botLe) Form.hi) (app (constant .leTop) Form.lo)

def comparePaths (a x y h f i j : Form) :=
  eq (chain 0 a (app f (app TT.edge01 Form.hi)) (app x Form.hi) (app y Form.lo) (app i Form.hi) h)
    (chain 0 a (app f (app TT.edge01 Form.hi)) (app f (app TT.edge12 Form.lo)) (app y Form.lo)
      (ap (orderVertex f) compareOrder) (app j Form.lo))

def target (a x y h : Form) :=
  sum (arr TT.simplex a) fun f =>
  sum (Disjunction.agreement Form.I TT.edge01 f x) fun i =>
  sum (Disjunction.agreement Form.I TT.edge12 f y) (comparePaths a x y h f i)

def specification :=
  all (U 0) fun a => arr (TT.segal a)
    (all (arr Form.I a) fun x => all (arr Form.I a) fun y =>
      all (eq (app x Form.hi) (app y Form.lo)) (target a x y))

def fill := Expr.two .app (shapeArgs coherentOp) (.basic .orderUnique)

theorem fillTyped (Γ : Env) : Judges Γ fill (specification 0) :=
  ((((((((coherentTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)

end RSTT.FlatParameters.Derivation.Seam
