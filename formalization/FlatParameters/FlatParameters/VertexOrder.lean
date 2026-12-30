import FlatParameters.VertexAssembly

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def fourInputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun t =>
  bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w => bind (unique a m) fun r =>
  bind (domain a) fun d => bind (inside a b e m d) fun h =>
  let u := west a b d
  let z := north a e d
  bind (inside a b e m (projection true a u)) fun l =>
  bind (inside a b e m (projection false a u)) fun n =>
  bind (inside a b e m (projection true a z)) fun x =>
  bind (inside a b e m (projection false a z)) fun y =>
  bind (move a m d) fun f =>
  bind (fixedAt a b m f b b) fun p => bind (fixedAt a b m f e b) fun q =>
  bind (fixedAt a b m f e e) (k a b e m s t v w r d h l n x y f p q)

def applyFour := lam detectSpec fun render =>
  fourInputs lam fun a b e m s t v w r d h l n x y f p q u =>
    let k := pair (onBoth a b e m (west a b d)) l n
    let j := pair (onBoth a b e m (north a e d)) x y
    four (six (six render a b e m s t) v w r d f p) q u h (pair (onEdges a b e m d) k j)
def fourSpec := fourInputs all fun _ b e _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ => eq (app f b) (app f e)
def applyFourType := arr detectSpec fourSpec
theorem applyFourChecked : Every .empty (applyFour 0) (applyFourType 0) :=
  validate (by unfold accepts; decide +kernel)
def fourOp := Expr.two .app (applyFour 0) detectOp
theorem fourTyped (Γ : Env) : Judges Γ fourOp (fourSpec 0) := by
  have v : Judges Γ (applyFour 0) (applyFourType 0) := applyFourChecked.closed 0 Γ
  exact v.app (detectOpTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
