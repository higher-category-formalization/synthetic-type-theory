import FlatParameters.GluingDenseCut

/-! A fiber need only be local at the two inequalities at that
particular point. No uniform witness of either bound is used. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000

def bounds (t m e j f : Form) := lam t fun i => twoBounds m (app j i) (app f i) e

def data (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind (op a) fun m => bind (lowerBound a b m) fun u =>
  bind (symmetric a m) fun s => bind (U 0) fun t => bind (arr t (U 0)) fun h =>
  bind a fun e => bind (arr t a) fun j => bind (arr t a) fun f =>
  bind (bottom t h b j) (body a b m u s t h e j f)

def upperRule := data all fun _ b m _ _ t _ e j f _ =>
  top t (zero t b f) (bounds t m e j f) (eq e b)

def upperTerm := lam boundType fun low =>
  data lam fun a b m u s t _ e j f _ => lam t fun i =>
  lam (twoBounds m (app j i) (app f i) e) fun p =>
    three (five low a b m u s) (app f i) e (snd p)

def lowerRule := data all fun _ b m _ _ t h e j f _ =>
  onTest t h (zero t b f) (bounds t m e j f) (eq e b) (compared t m e j)

def lowerTerm := lam boundType fun low => lam moveEither fun move =>
  data lam fun a b m u s t h₀ e j f d => lam t fun i =>
  lam (twoBounds m (app j i) (app f i) e) fun z => lam (eq (app f i) b) fun p =>
    let x := app j i
    let y := two m e x
    let v := four (five low a b m u s) y (app f i) (fst z) p
    let l := lam (ord m e x) fun h => chain 0 a e y b (back 0 a y e h) v
    let r := lam (ord m x e) fun h =>
      let k := chain 0 a y (two m x e) x (two s e x) h
      two d i (chain 0 a x y b (back 0 a y x k) v)
    six move (ord m e x) (ord m x e) (eq e b) (app h₀ i) l r

def condition (t a m w : Form) := all (arr t (U 0)) fun d =>
  arr (simpleOn t a m d) (localTest t w d)

def rule := data all fun a b m _ _ t h e j f _ =>
  arr (set a) (arr (predProp t h) (arr (condition t a m (bounds t m e j f))
    (all (arr t (U 0)) fun d => arr (simpleOn t a m d) (arr (orthogonal t h d)
      (orthogonal t h (cutAt t (zero t b f) d))))))

def term := lam denseRule fun cut => lam upperRule fun up => lam lowerRule fun down =>
  data lam fun a b m u s t h e j f g =>
  lam (set a) fun p => lam (predProp t h) fun v =>
  lam (condition t a m (bounds t m e j f)) fun w =>
  lam (arr t (U 0)) fun d => lam (simpleOn t a m d) fun simpleD =>
    let act := fun z => five (six z a b m u s t) h e j f g
    let r := lam t fun i => two p (app f i) b
    let l := lam t fun i => three simpleD i e (app j i)
    let k := six cut t h (zero t b f) d (bounds t m e j f) (compared t m e j)
    app (six k (eq e b) v r (two w d simpleD) l (act up)) (act down)

def args := arr denseRule (arr upperRule (arr lowerRule rule))

theorem upperChecked : Every .empty (upperTerm 0) (arr boundType upperRule 0) :=
  validate (by unfold accepts; decide +kernel)

theorem lowerChecked : Every .empty (lowerTerm 0) (arr boundType (arr moveEither lowerRule) 0) :=
  validate (by unfold accepts; decide +kernel)

theorem checked : Every .empty (term 0) (args 0) :=
  validate (by unfold accepts; decide +kernel)

def estimates := Expr.two .app
    (evaluate (term 0) dense (.two .app (upperTerm 0) (bound 0)))
    (evaluate (lowerTerm 0) (bound 0) moveOp)

theorem typed (Γ : Env) : Judges Γ estimates (rule 0) := by
  have t : Judges Γ (term 0) (args 0) := checked.closed 0 Γ
  have l : Judges Γ (.two .app (lowerTerm 0) (bound 0)) (arr moveEither lowerRule 0) :=
    (lowerChecked.app boundChecked).closed 0 Γ
  have u := (upperChecked.app boundChecked).closed 0 Γ
  exact ((t.app (denseTyped Γ)).app u).app (l.app (moveTyped Γ))

end RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
