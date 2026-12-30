import FlatParameters.VertexCorner

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def onBoth (a b e m u : Form) :=
  Form.prod (inside a b e m (projection true a u)) (inside a b e m (projection false a u))
def onEdges (a b e m d : Form) :=
  Form.prod (onBoth a b e m (west a b d)) (onBoth a b e m (north a e d))
def atSides (a b e d v w k p q h : Form) :=
  Form.prod (leftK a b e d v k p q) (rightK a b e d w k q h)
def alongSides := lam linkSpec fun linkLine =>
  triInputs lam fun a b e m s t v w _ d k p q h =>
  lam (onEdges a b e m d) fun u =>
    let f := six linkLine a b e m s t
    let l := six f (west a b d) (fst (fst u)) (snd (fst u)) (lowerK a b v k)
      (app p (app v b)) (app q (app v e))
    let z := six f (north a e d) (fst (snd u)) (snd (snd u)) (upperK a e w k)
      (app q (app w b)) (app h (app w e))
    pair (atSides a b e d v w k p q h) l z
def sidesSpec := triInputs all fun a b e m _ _ v w _ d k p q h =>
  arr (onEdges a b e m d) (atSides a b e d v w k p q h)
def alongSidesType := arr linkSpec sidesSpec
theorem alongSidesChecked : Every .empty (alongSides 0) (alongSidesType 0) :=
  validate (by unfold accepts; decide +kernel)

def sidesOp := Expr.two .app (alongSides 0) linkOp
theorem sidesTyped (Γ : Env) : Judges Γ sidesOp (sidesSpec 0) := by
  have v : Judges Γ (alongSides 0) (alongSidesType 0) := alongSidesChecked.closed 0 Γ
  exact v.app (linkTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
