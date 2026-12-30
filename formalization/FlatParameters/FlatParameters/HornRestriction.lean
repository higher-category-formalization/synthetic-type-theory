import FlatParameters.HornSquare
import TriangulatedSyntax.Shapes

/-! Segal extension, recorded at every horn point. -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def condition (a b e m t : Form) :=
  let s := tri a m
  let w := shape a b e m
  TT.restrictAt w s (lam w fst) t

def allFaces (a b e m t x y : Form) :=
  let w := shape a b e m
  sum (arr (tri a m) t) fun f =>
    let k := lam w fun z => app f (fst z)
    Form.prod (botPath a b e m x k) (topPath a b e m y k)

def request (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  frame bind fun a b e m s => bind (U 0) fun t =>
  bind (condition a b e m t) fun segal =>
  bind (arr a t) fun x => bind (arr a t) fun y =>
  bind (eq (app x e) (app y b)) (body a b e m s t segal x y)

def onFaces :=
  lam mapType fun d =>
  request lam fun a b e m s t segal x y h =>
    let u := shape a b e m
    let v := four (five d a b e m s) t x y h
    let k := fst v
    let z := fst (app segal k)
    let f := fst z
    let k' := lam u fun i => app f (fst i)
    let w := fun i => ap (lam (arr u t) fun l => app l i) (snd z)
    let alongBot := lam u fun i => lam (bot b (fst i)) fun p =>
      chain 0 t (app k' i) (app k i) (app x (fst (fst i)))
        (w i) (two (fst (snd v)) i p)
    let alongTop := lam u fun i => lam (top e (fst i)) fun p =>
      chain 0 t (app k' i) (app k i) (app y (fst (snd (fst i))))
        (w i) (two (snd (snd v)) i p)
    pair (allFaces a b e m t x y) f
      (pair (Form.prod (botPath a b e m x k') (topPath a b e m y k')) alongBot alongTop)

def facesType :=
  request all fun a b e m _ t _ x y _ => allFaces a b e m t x y

theorem facesChecked : Every .empty (onFaces 0) (arr mapType facesType 0) :=
  validate (by unfold accepts; decide +kernel)

def facesOp := Expr.two .app (onFaces 0) mapOp

theorem facesTyped (Γ : Env) : Judges Γ facesOp (facesType 0) := by
  have v : Judges Γ (onFaces 0) (arr mapType facesType 0) := facesChecked.closed 0 Γ
  exact v.app (mapTyped Γ)

end RSTT.FlatParameters.Derivation.Horn
