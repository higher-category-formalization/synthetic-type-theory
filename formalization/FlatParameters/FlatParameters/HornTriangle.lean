import FlatParameters.HornEdges
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def triangleTerm :=
  lam edgeType fun f => lam facesType fun d =>
  frame lam fun a b e m s => lam (lowerBound a b m) fun v =>
  lam (upperBound a e m) fun w => lam (U 0) fun t =>
  lam (condition a b e m t) fun segal =>
  lam (arr a t) fun x => lam (arr a t) fun y => lam (eq (app x e) (app y b)) fun h =>
    let z := five (five d a b e m s) t segal x y h
    app (five (five f a b e m s) v w t x y) z

def triangleType :=
  frame all fun a b e m _ => all (lowerBound a b m) fun v =>
  all (upperBound a e m) fun w => all (U 0) fun t =>
  arr (condition a b e m t)
    (all (arr a t) fun x => all (arr a t) fun y =>
      arr (eq (app x e) (app y b)) (triangle a b e m v w t x y))

def triangleInputs := arr edgeType (arr facesType triangleType)

theorem triangleChecked : Every .empty (triangleTerm 0) (triangleInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def triangleOp := evaluate (triangleTerm 0) edgeOp facesOp
theorem triangleTyped (Γ : Env) : Judges Γ triangleOp (triangleType 0) := by
  have t : Judges Γ (triangleTerm 0) (triangleInputs 0) := triangleChecked.closed 0 Γ
  exact (t.app (edgeTyped Γ)).app (facesTyped Γ)

def supplied := Form.all (U 0) fun t => arr (TT.segal t)
  (all (arr Form.I t) fun x => all (arr Form.I t) fun y =>
    arr (eq (app x Form.hi) (app y Form.lo))
      (sum (arr TT.simplex t) fun f =>
        Form.prod (agreement Form.I TT.edge01 f x) (agreement Form.I TT.edge12 f y)))

def intervalArgs (h : Expr) :=
  let v := evaluate (evaluate h (.basic .interval) (.basic .lo)) (.basic .hi) (.basic .meet)
  Expr.two .app v (.basic .intervalSet)
def shapeArgs (h : Expr) := evaluate (intervalArgs h) (.basic .botLe) (.basic .leTop)

def fill := shapeArgs triangleOp

theorem fillTyped (Γ : Env) : Judges Γ fill (supplied 0) :=
  (((((((triangleTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)

end RSTT.FlatParameters.Derivation.Horn
