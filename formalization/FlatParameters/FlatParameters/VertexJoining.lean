import FlatParameters.VertexHalves

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def linkResult (a b e u f p q : Form) :=
  sum (all a fun i => eq (two f b i) (two f e i)) fun k =>
    Form.prod (eq (app k b) (cornerPath u f b b e p)) (eq (app k e) (cornerPath u f e b e q))
def composeAlong :=
  lam unitPathType fun unit => lam moveBothType fun adjust =>
  lam (U 0) fun a => lam a fun b => lam a fun e => lam (arr a (U 0)) fun u =>
  lam (Diagonal.square a u) fun f =>
  lam (stable a b f b) fun p => lam (stable a b f e) fun q =>
  lam (endpoints a b e (beginAt a b f) (turned a f) (fixed a b f) (leaving a u b e f q)) fun l =>
  lam (endpoints a b e f (rightAt a e f) (arriving a u b e f p) (fixed a e f)) fun r =>
    let k := lam a fun i =>
      chain 0 (app u i) (two f b i) (two f i i) (two f e i) (app (fst l) i) (app (fst r) i)
    let x := cornerPath u f b b e p
    let y := cornerPath u f e b e q
    let t := two f b b
    let g := two f e b
    let j := four (six adjust (app u b) t t g (app (fst l) b) (app (fst r) b))
      (refl t) x (fst (snd l)) (fst (snd r))
    let v := chain 0 (eq t g) (app k b) (chain 0 (app u b) t t g (refl t) x)
      x j (four unit (app u b) t g x)
    let h := four (six adjust (app u e) (two f b e) (two f e e) (two f e e)
      (app (fst l) e) (app (fst r) e)) y (refl (two f e e)) (snd (snd l)) (snd (snd r))
    pair (linkResult a b e u f p q) k
      (pair (Form.prod (eq (app k b) x) (eq (app k e) y)) v h)
def joinSpec :=
  all (U 0) fun a => all a fun b => all a fun e => all (arr a (U 0)) fun u =>
  all (Diagonal.square a u) fun f =>
  all (stable a b f b) fun p => all (stable a b f e) fun q =>
  arr (endpoints a b e (beginAt a b f) (turned a f) (fixed a b f) (leaving a u b e f q))
  (arr (endpoints a b e f (rightAt a e f) (arriving a u b e f p) (fixed a e f))
    (linkResult a b e u f p q))
def composeAlongType := arr unitPathType (arr moveBothType joinSpec)
theorem composeAlongChecked : Every .empty (composeAlong 0) (composeAlongType 0) :=
  validate (by unfold accepts; decide +kernel)

def joined := evaluate (composeAlong 0) (unitPath 0) (moveBoth 0)
theorem joinedReady : Every .empty joined (joinSpec 0) :=
  (composeAlongChecked.app unitPathChecked).app moveBothChecked

end RSTT.FlatParameters.Derivation.Promotion.Vertices
