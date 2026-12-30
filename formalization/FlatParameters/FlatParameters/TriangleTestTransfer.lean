import FlatParameters.TriangleOverPlane
import FlatParameters.PromotionTriangleExt

/-! A single path of triangles transports the entire fixed-side test. Both the side and its identification move together. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def flat (i x : Form) := constLine i (constLine i x)
def faces (i m x : Form) := all i fun a => all i fun b => arr (ord m b a) x
def restriction (i m f : Form) := restrictSquare i m f
def directed (i m r d : Form) :=
  lam i fun a => lam i fun b => lam (ord m b a) fun z => app d (three r a b z)

def variables (bind : Disjunction.Binder)
    (j : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun i => bind (op i) fun m => bind (U 0) fun x => bind (faces i m x) fun r =>
  bind (arr i (arr i x)) fun f =>
  bind (Interpolation.equalOn i m r (restriction i m f)) fun e =>
  bind (arr (diagrams i m) (U 0)) fun t => bind (arr x (U 0)) (j i m x r f e t)
def recover := lam Interpolation.triangleExtType fun ext =>
  variables lam fun i m x r f e t d =>
    let y := restriction i m f
    let h := six ext i m (flat i x) r y e
    let w := faces i m x
    let q := lam w fun k => app t (directed i m k d)
    lam (app t (directed i m y d)) fun a => carry 0 w q y a r (back 0 w r y h)
def recoverType := variables all fun i m _ r f _ t d =>
  arr (app t (directed i m (restriction i m f) d)) (app t (directed i m r d))

theorem recoverChecked : Every .empty (recover 0) (arr Interpolation.triangleExtType recoverType 0) :=
  validate (by unfold accepts; decide +kernel)
def recoverOp := Expr.two .app (recover 0) Interpolation.extOp
theorem recoverReady : Every .empty recoverOp (recoverType 0) :=
  recoverChecked.app Interpolation.extReady

end RSTT.FlatParameters.Derivation.Promotion.Triangular
