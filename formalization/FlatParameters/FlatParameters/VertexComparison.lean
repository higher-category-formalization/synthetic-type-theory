import FlatParameters.VertexEndpoints

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def gridInputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun t =>
  bind (domain a) fun d => bind (inside a b e m d) fun h =>
  bind (square a d) fun f => bind (square a d) fun g =>
  let z := difference a f g
  bind (all a fun i => two z i b) fun l =>
  bind (all a fun j => two z e j) fun r =>
  bind (eq (app r b) (app l e)) fun c =>
    k a b e m s t d h f g l r c

def gridResult := gridInputs all fun a b e _ _ _ _ _ f g l r _ => endpoints a b e f g l r

def draw := lam evaluatedType fun patchLines =>
  lam traceSpec fun liftTrace => lam endsSpec fun extract =>
  gridInputs lam fun a b e m s t d h f g l r c =>
    let v := two (six patchLines a b e (difference a f g) l r) c s
    let z := three (six liftTrace a b e m d h) f g (fst v)
    three (six (six extract a b e m s t) d h f g l r) c v z
def drawType := arr evaluatedType (arr traceSpec (arr endsSpec gridResult))
theorem drawChecked : Every .empty (draw 0) (drawType 0) :=
  validate (by unfold accepts; decide +kernel)

def compareGrid := Expr.two .app (evaluate (draw 0) lineOp traceProof) endsOp
theorem compareGridTyped (Γ : Env) : Judges Γ compareGrid (gridResult 0) := by
  have v : Judges Γ (draw 0) (drawType 0) := drawChecked.closed 0 Γ
  have t : Judges Γ traceProof (traceSpec 0) := traceProofTyped.closed 0 Γ
  exact ((v.app (lineTyped Γ)).app t).app (endsTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
