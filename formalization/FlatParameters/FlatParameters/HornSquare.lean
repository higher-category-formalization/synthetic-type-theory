import FlatParameters.DisjunctionRule

/-! A function on the inner horn. Along the two faces use the
supplied arrows. At their intersection compare y(j) and x(i)
via the given path x(1) = y(0). -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

abbrev Corners := Form → Form → Form → Form → Form → Form
abbrev Arrows := Form → Form → Form → Form → Form

def frame (bind : Disjunction.Binder) (body : Corners) :=
  bind (U 0) fun a => bind a fun b => bind a fun e =>
  bind (arr a (arr a a)) fun m =>
  bind (all a fun i => all a fun j => mere (eq i j)) (body a b e m)

def arrows (bind : Disjunction.Binder) (a b e : Form) (body : Arrows) :=
  bind (U 0) fun t => bind (arr a t) fun x => bind (arr a t) fun y =>
    bind (eq (app x e) (app y b)) (body t x y)

def ord (m i j : Form) := eq (two m i j) i
def tri (a m : Form) := sum a fun i => sum a fun j => ord m j i
def bot (b u : Form) := eq (fst (snd u)) b
def top (e u : Form) := eq (fst u) e
def shape (a b e m : Form) :=
  sum (tri a m) fun u => either (top e u) (bot b u)
def leftValue (e y u : Form) := const (top e u) (app y (fst (snd u)))
def rightValue (b x u : Form) := const (bot b u) (app x (fst u))

def corner (b e t x y h u : Form) :=
  let v := app y (fst (snd u))
  let w := app x (fst u)
  let y₀ := app y b
  let x₁ := app x e
  lam (top e u) fun p => lam (bot b u) fun q =>
    chain 0 t v y₀ w (ap y q)
      (back 0 t w y₀ (chain 0 t w x₁ y₀ (ap x p) h))

def blend (d b e s t x y h u : Form) :=
  let v := four d (top e u) (bot b u) (two s (fst u) e) (two s (fst (snd u)) b)
  four v t (leftValue e y u) (rightValue b x u) (corner b e t x y h u)

def boundary (b e t x y u : Form) :=
  answer (top e u) (bot b u) t (leftValue e y u) (rightValue b x u)

def blendTerm :=
  lam (logicalType 0) fun d => frame lam fun a b e m s =>
  arrows lam a b e fun t x y h => lam (tri a m) (blend d b e s t x y h)
def blendType := frame all fun a b e m _ =>
  arrows all a b e fun t x y _ => all (tri a m) (boundary b e t x y)

theorem blendChecked :
    Every .empty (blendTerm 0) (arr (logicalType 0) blendType 0) :=
  validate (by unfold accepts; decide +kernel)

def topPath (a b e m y k : Form) :=
  all (shape a b e m) fun z =>
    arr (top e (fst z)) (eq (app k z) (app y (fst (snd (fst z)))))
def botPath (a b e m x k : Form) :=
  all (shape a b e m) fun z =>
    arr (bot b (fst z)) (eq (app k z) (app x (fst (fst z))))
def boundaryMap (a b e m t x y : Form) :=
  sum (arr (shape a b e m) t) fun k =>
    Form.prod (botPath a b e m x k) (topPath a b e m y k)

def mapTerm :=
  lam blendType fun d => frame lam fun a b e m s =>
  arrows lam a b e fun t x y h =>
  let v := four (five d a b e m s) t x y h
  let z := shape a b e m
  let k := lam z fun w => app (fst (app v (fst w))) (snd w)
  let f := lam z fun w => lam (bot b (fst w)) fun p =>
    two (snd (snd (app v (fst w)))) p (snd w)
  let g := lam z fun w => lam (top e (fst w)) fun p =>
    two (fst (snd (app v (fst w)))) p (snd w)
  pair (boundaryMap a b e m t x y) k
    (pair (Form.prod (botPath a b e m x k) (topPath a b e m y k)) f g)

def mapType := frame all fun a b e m _ =>
  arrows all a b e fun t x y _ => boundaryMap a b e m t x y

theorem mapChecked : Every .empty (mapTerm 0) (arr blendType mapType 0) :=
  validate (by unfold accepts; decide +kernel)

def mapOp := Expr.two .app (mapTerm 0) (.two .app (blendTerm 0) (eliminate 0))

theorem mapTyped (Γ : Env) : Judges Γ mapOp (mapType 0) := by
  have t : Judges Γ (mapTerm 0) (arr blendType mapType 0) := mapChecked.closed 0 Γ
  have u : Judges Γ (blendTerm 0) (arr (logicalType 0) blendType 0) := blendChecked.closed 0 Γ
  exact t.app (u.app (eliminateTyped Γ 0))

end RSTT.FlatParameters.Derivation.Horn
