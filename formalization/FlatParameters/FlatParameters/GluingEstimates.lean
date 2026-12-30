import FlatParameters.GluingBound
import FlatParameters.GluingCutClosure

/-! The two estimates on the interval component give the local
cover, without assuming that interval points are comparable. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def zero (t b f : Form) := lam t fun i => eq (app f i) b
def compared (t m e j : Form) := lam t fun i =>
  either (ord m e (app j i)) (ord m (app j i) e)
def lower (t m e j f : Form) := all t fun i => ord m (two m e (app j i)) (app f i)
def upper (t m e f : Form) := all t fun i => ord m (app f i) e
def bottom (t h b j : Form) := all t fun i => arr (eq (app j i) b) (app h i)
def range (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind (op a) fun m => bind (lowerBound a b m) fun u =>
  bind (symmetric a m) fun s => bind (U 0) fun t => bind (arr t (U 0)) fun h =>
  bind a fun e => bind (arr t a) fun j => bind (arr t a) fun f =>
  bind (bottom t h b j) fun d => bind (lower t m e j f) fun l =>
  bind (upper t m e f) (body a b m u s t h e j f d l)

def toCover := lam boundType fun low => lam moveEither fun move =>
  range lam fun a b m u s t h e j f d l r =>
  lam t fun i => lam (eq (app f i) b) fun p =>
    let a₀ := app j i
    let y := two m e a₀
    let get := five low a b m u s
    let v := four get y (app f i) (app l i) p
    let left := lam (ord m e a₀) fun h₀ =>
      let g := chain 0 a e y b (back 0 a y e h₀) v
      lam t fun x => four get (app f x) e (app r x) g
    let right := lam (ord m a₀ e) fun h₁ =>
      let k := chain 0 a y (two m a₀ e) a₀ (two s e a₀) h₁
      two d i (chain 0 a a₀ y b (back 0 a y a₀ k) v)
    six move (ord m e a₀) (ord m a₀ e) (everywhere t (zero t b f)) (app h i) left right

def coverType := range all fun _ b m _ _ t h e j f _ _ _ =>
  covered t h (zero t b f) (compared t m e j)

theorem coverChecked : Every .empty (toCover 0) (arr boundType (arr moveEither coverType) 0) :=
  validate (by unfold accepts; decide +kernel)

def coverOp := evaluate (toCover 0) (bound 0) moveOp
theorem coverTyped (Γ : Env) : Judges Γ coverOp (coverType 0) := by
  have v : Judges Γ (.two .app (toCover 0) (bound 0)) (arr moveEither coverType 0) :=
    (coverChecked.app boundChecked).closed 0 Γ
  exact v.app (moveTyped Γ)

def simple (a m d : Form) := all a fun u => all a fun v =>
  TT.localAt (either (ord m u v) (ord m v u)) d
def simpleOn (t a m d : Form) := all t fun i => simple a m (app d i)
def set (a : Form) := all a fun x => all a fun y => mere (eq x y)

def estimateType := range all fun a b m _ _ t h _ _ f _ _ _ =>
  arr (set a) (arr (predProp t h) (all (arr t (U 0)) fun d =>
    arr (simpleOn t a m d) (arr (orthogonal t h d)
      (orthogonal t h (cutAt t (zero t b f) d)))))

def estimateTerm := lam cutRule fun cut => lam coverType fun cov =>
  range lam fun a b m u s t h e j f d l r =>
  lam (set a) fun g => lam (predProp t h) fun p =>
  lam (arr t (U 0)) fun z => lam (simpleOn t a m z) fun simp =>
    let choice := app (six (six cov a b m u s t) h e j f d l) r
    let qa := lam t fun i => two g (app f i) b
    let locality := lam t fun i => three simp i e (app j i)
    three (six cut t h (zero t b f) z (compared t m e j) p) qa choice locality

theorem estimateChecked : Every .empty (estimateTerm 0) (arr cutRule (arr coverType estimateType) 0) :=
  validate (by unfold accepts; decide +kernel)

def estimate := evaluate (estimateTerm 0) cutOp coverOp
theorem estimateTyped (Γ : Env) : Judges Γ estimate (estimateType 0) := by
  have h : Judges Γ (estimateTerm 0) (arr cutRule (arr coverType estimateType) 0) :=
    estimateChecked.closed 0 Γ
  have x := (h.app (cutTyped Γ)).app (coverTyped Γ)
  exact x

end RSTT.FlatParameters.Derivation.GluingHorn
