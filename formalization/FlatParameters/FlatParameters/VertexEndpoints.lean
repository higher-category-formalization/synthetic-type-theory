import FlatParameters.VertexGrid

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def diagonalLinks (a f g : Form) := all a fun i => eq (two f i i) (two g i i)
def endpoints (a b e f g l r : Form) :=
  sum (diagonalLinks a f g) fun p =>
    Form.prod (eq (app p b) (app l b)) (eq (app p e) (app r e))

def endArgs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun t =>
  bind (domain a) fun d => bind (inside a b e m d) fun h =>
  bind (square a d) fun f => bind (square a d) fun g =>
  let z := difference a f g
  bind (all a fun i => two z i b) fun l =>
  bind (all a fun j => two z e j) fun r =>
  bind (eq (app r b) (app l e)) fun c =>
  bind (bounded a b e z l r) fun v =>
  bind (traceAt a b e m f g (fst v)) (k a b e m s t d h f g l r c v)

def ends := lam (introType 0) fun ins =>
  endArgs lam fun a b e m _ t _ _ f g l r _ v u =>
    let p := lam a fun i => app (fst u) (Horn.atPoint a m i i (app t i))
    let z := fst v
    let x := app (snd (two ins (eq b e) (eq b b))) (refl b)
    let y := app (fst (two ins (eq e e) (eq e b))) (refl e)
    let q := app (snd u) (atHorn a b e m b b (app t b) x)
    let w := app (snd u) (atHorn a b e m e e (app t e) y)
    let α := chain 0 (eq (two f b b) (two g b b)) (app p b) (three z b b x) (app l b)
      q (two (fst (snd v)) b x)
    let β := chain 0 (eq (two f e e) (two g e e)) (app p e) (three z e e y) (app r e)
      w (two (snd (snd v)) e y)
    pair (endpoints a b e f g l r) p
      (pair (Form.prod (eq (app p b) (app l b)) (eq (app p e) (app r e))) α β)
def endsSpec := endArgs all fun a b e _ _ _ _ _ f g l r _ _ _ => endpoints a b e f g l r
def endsType := arr (introType 0) endsSpec
theorem endsChecked : Every .empty (ends 0) (endsType 0) :=
  validate (by unfold accepts; decide +kernel)

def endsOp := Expr.two .app (ends 0) (introOp 0)
theorem endsTyped (Γ : Env) : Judges Γ endsOp (endsSpec 0) :=
  (endsChecked.closed 0 Γ).app (introTyped Γ 0)
end RSTT.FlatParameters.Derivation.Promotion.Vertices
