import FlatParameters.VertexPatch
import FlatParameters.VertexReflect

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def combine := lam sidesSpec fun edges => lam hornValues fun cover => lam cancelSpec fun solve =>
  triInputs lam fun a b e m s t v w r d k p q h =>
  lam (inside a b e m d) fun i => lam (onEdges a b e m d) fun z =>
    let applyData := fun f => two (six (six f a b e m s t) v w r d k p) q h
    let u := app (applyData edges) z
    let y := app (applyData cover) u
    three (six solve a b e m d i) (app k b) (app k e) y

def detectSpec := triInputs all fun a b e m _ _ _ _ _ d k _ _ _ =>
  arr (inside a b e m d) (arr (onEdges a b e m d) (eq (app k b) (app k e)))
def combineType := arr sidesSpec (arr hornValues (arr cancelSpec detectSpec))

theorem combineChecked : Every .empty (combine 0) (combineType 0) :=
  validate (by unfold accepts; decide +kernel)

def detectOp := Expr.two .app (evaluate (combine 0) sidesOp patchSides) cancelOp
theorem detectOpTyped (Γ : Env) : Judges Γ detectOp (detectSpec 0) := by
  have v : Judges Γ (combine 0) (combineType 0) := combineChecked.closed 0 Γ
  have u : Judges Γ cancelOp (cancelSpec 0) := cancelReady.closed 0 Γ
  exact ((v.app (sidesTyped Γ)).app (patchSidesTyped Γ)).app u

end RSTT.FlatParameters.Derivation.Promotion.Vertices
