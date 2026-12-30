import FlatParameters.HornTriangle

/-! The diagonal as a composite. At the two vertices the proofs of
the order relation may differ. Apply order uniqueness before reading
the corresponding side of the filler. -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def diagonalPaths (a b e m s x y f : Form) :=
  let k := compose a f (thin a m s)
  Form.prod (eq (app k b) (app x b)) (eq (app k e) (app y e))

def diagram (a b e m v w s t x y : Form) :=
  sum (arr (tri a m) t) fun f =>
    Form.prod (sides a b e m v w t x y f) (diagonalPaths a b e m s x y f)

def reflexive (a m : Form) := all a fun i => ord m i i
def unique (a m : Form) := all a fun i => all a fun j => mere (ord m i j)

def diagonalTerm :=
  frame lam fun a b e m _ => lam (lowerBound a b m) fun v =>
  lam (upperBound a e m) fun w => lam (reflexive a m) fun s => lam (unique a m) fun u =>
  lam (U 0) fun t => lam (arr a t) fun x => lam (arr a t) fun y =>
  lam (triangle a b e m v w t x y) fun z =>
    let f := fst z
    let g := snd z
    let k := compose a f (thin a m s)
    let move := fun i h =>
      ap (lam (ord m i i) fun p => app f (atPoint a m i i p))
        (four u i i (app s i) (app h i))
    let l := chain 0 t (app k b) (app f (app (lower a b m v) b)) (app x b)
      (move b v) (app (fst g) b)
    let r := chain 0 t (app k e) (app f (app (upper a e m w) e)) (app y e)
      (move e w) (app (snd g) e)
    let d := diagonalPaths a b e m s x y f
    pair (diagram a b e m v w s t x y) f
      (pair (Form.prod (sides a b e m v w t x y f) d) g (pair d l r))

def diagonalType :=
  frame all fun a b e m _ => all (lowerBound a b m) fun v =>
  all (upperBound a e m) fun w => all (reflexive a m) fun s => arr (unique a m)
  (all (U 0) fun t => all (arr a t) fun x => all (arr a t) fun y =>
    arr (triangle a b e m v w t x y) (diagram a b e m v w s t x y))

theorem diagonalChecked : Every .empty (diagonalTerm 0) (diagonalType 0) :=
  validate (by unfold accepts; decide +kernel)

def diagramTerm :=
  lam triangleType fun h => lam diagonalType fun d =>
  frame lam fun a b e m s => lam (lowerBound a b m) fun v =>
  lam (upperBound a e m) fun w => lam (reflexive a m) fun k => lam (unique a m) fun u =>
  lam (U 0) fun t => lam (condition a b e m t) fun segal =>
  lam (arr a t) fun x => lam (arr a t) fun y => lam (eq (app x e) (app y b)) fun p =>
    let z := five (two (five h a b e m s) v w) t segal x y p
    four (four (five d a b e m s) v w k u) t x y z

def diagramType :=
  frame all fun a b e m _ => all (lowerBound a b m) fun v =>
  all (upperBound a e m) fun w => all (reflexive a m) fun k => arr (unique a m)
  (all (U 0) fun t => arr (condition a b e m t)
    (all (arr a t) fun x => all (arr a t) fun y =>
      arr (eq (app x e) (app y b)) (diagram a b e m v w k t x y)))

def diagramInputs := arr triangleType (arr diagonalType diagramType)

theorem diagramChecked : Every .empty (diagramTerm 0) (diagramInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def diagramOp := evaluate (diagramTerm 0) triangleOp (diagonalTerm 0)
theorem diagramTyped (Γ : Env) : Judges Γ diagramOp (diagramType 0) := by
  have h : Judges Γ (diagramTerm 0) (diagramInputs 0) := diagramChecked.closed 0 Γ
  have k : Judges Γ (diagonalTerm 0) (diagonalType 0) := diagonalChecked.closed 0 Γ
  exact (h.app (triangleTyped Γ)).app k

def output (t x y : Form) :=
  sum (arr TT.simplex t) fun f =>
    let k := compose Form.I f TT.diagonal
    Form.prod (Form.prod (agreement Form.I TT.edge01 f x) (agreement Form.I TT.edge12 f y))
      (Form.prod (eq (app k Form.lo) (app x Form.lo)) (eq (app k Form.hi) (app y Form.hi)))

def suppliedWithDiagonal :=
  all (U 0) fun t => arr (TT.segal t)
    (all (arr Form.I t) fun x => all (arr Form.I t) fun y =>
      arr (eq (app x Form.hi) (app y Form.lo)) (output t x y))

def fillWithDiagonal := evaluate (shapeArgs diagramOp) (.basic .leSelf) (.basic .orderUnique)
theorem fillWithDiagonalTyped (Γ : Env) : Judges Γ fillWithDiagonal (suppliedWithDiagonal 0) :=
  (((((((((diagramTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .leSelf)).app (.basic .orderUnique)

end RSTT.FlatParameters.Derivation.Horn
