import FlatParameters.RelativeLaws

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! A boundary-preserving comparison of two triangles in a
small Segal type. The input remembers the given corner square. -/

def comparisonArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (lowerBound a b m) fun v => bind (upperBound a e m) fun w =>
  bind (unique a m) fun r => bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun f => bind (arr (tri a m) t) fun g =>
  bind (rim a (lower a b m v) f g) fun l => bind (rim a (upper a e m w) f g) fun k =>
  bind (corner a b e m v w r t f g l k) (body a b e m s v w r t seg f g l k)

def compare :=
  lam pathPatchType fun d => lam traceType fun u => lam lawType fun c =>
  comparisonArgs lam fun a b e m s v w r t seg f g l k h =>
    let supply := fun z => two (six (six z a b e m s v) w r t f g l) k h
    let q := supply d
    let z := four (six u a b e m s t) seg f g (fst q)
    two (supply c) q z

def compareType := comparisonArgs all fun a b e m _ v w _ _ _ f g l k _ =>
  response a b e m v w f g l k
def compareInputs := arr pathPatchType (arr traceType (arr lawType compareType))

theorem compareChecked : Every .empty (compare 0) (compareInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def compareOp := Expr.two .app (evaluate (compare 0) patchPaths traceOp) lawOp
theorem compareTyped (Γ : Env) : Judges Γ compareOp (compareType 0) := by
  have h : Judges Γ (compare 0) (compareInputs 0) := compareChecked.closed 0 Γ
  have t : Judges Γ traceOp (traceType 0) := traceReady.closed 0 Γ
  exact ((h.app (patchPathsTyped Γ)).app t).app (lawTyped Γ)

def cornerLaw (t f g l k : Form) :=
  let x := app TT.edge01 Form.hi
  let y := app TT.edge12 Form.lo
  eq (chain 0 t (app f x) (app g x) (app g y) (app l Form.hi)
       (ap (Seam.orderVertex g) Seam.compareOrder))
    (chain 0 t (app f x) (app f y) (app g y) (ap (Seam.orderVertex f) Seam.compareOrder)
       (app k Form.lo))

def solutions (f g l k : Form) :=
  sum (links TT.simplex f g) fun h =>
    Form.prod (recovered Form.I TT.edge01 h l) (recovered Form.I TT.edge12 h k)

def statement :=
  all (U 0) fun t => arr (TT.segal t) (all (arr TT.simplex t) fun f =>
  all (arr TT.simplex t) fun g =>
  all (rim Form.I TT.edge01 f g) fun l =>
  all (rim Form.I TT.edge12 f g) fun k =>
  arr (cornerLaw t f g l k) (solutions f g l k))

def solve := Expr.two .app (shapeArgs compareOp) (.basic .orderUnique)

theorem solveTyped (Γ : Env) : Judges Γ solve (statement 0) :=
  ((((((((compareTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)

end RSTT.FlatParameters.Derivation.Relative
