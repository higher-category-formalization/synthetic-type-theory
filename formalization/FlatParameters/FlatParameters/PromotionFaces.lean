import FlatParameters.RelativeAdjust
import FlatParameters.PromotionRows

/-! The parameter of a square of sections can be moved to the terminal
endpoint on the horn. Its initial edge need only be propositionally constant. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Diagonal
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 22000
set_option maxHeartbeats 3700000

def sectionsOf (a u : Form) := all a (app u)
def square (a u : Form) := arr a (sectionsOf a u)
def starts (a b f x : Form) := all a fun i => eq (two f i b) x
def sameStart (a b e f : Form) := starts a b f (two f e b)
def onFrame (a b e f : Form) := all a fun i => all a fun j =>
  arr (Relative.cut b e i j) (eq (two f i j) (two f e j))

def data (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind (Relative.isSet a) fun s =>
  bind (arr a (U 0)) fun u => bind (square a u) fun f =>
  bind (app u b) fun x => bind (starts a b f x) (k a b e s u f x)

def align := data lam fun a b e _ u f x h =>
  lam a fun i =>
    chain 0 (app u b) (two f i b) x (two f e b)
      (app h i) (back 0 (app u b) (two f e b) x (app h e))
def alignType := data all fun a b e _ _ f _ _ => sameStart a b e f

def faces := lam Relative.evaluatedType fun grid =>
  lam Relative.normalizeType fun normalize =>
  lam alignType fun beginAt =>
  data lam fun a b e s u f x h =>
    let v := two (six beginAt a b e s u f) x h
    let y := two f e b
    let row := lam a fun i => two f i b
    let l := app (six normalize a e (app u b) row y v) (refl y)
    let d := lam a fun i => lam a fun j => eq (two f i j) (two f e j)
    let r := lam a fun j => refl (two f e j)
    let c := back 0 (eq y y) (app (fst l) e) (refl y) (snd l)
    fst (two (six grid a b e d (fst l) r) c s)

def faceType := data all fun a b e _ _ f _ _ => onFrame a b e f
def faceArgs := arr Relative.evaluatedType (arr Relative.normalizeType (arr alignType faceType))

theorem alignChecked : Every .empty (align 0) (alignType 0) :=
  validate (by unfold accepts; decide +kernel)

theorem facesChecked : Every .empty (faces 0) (faceArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def facesOp := Expr.two .app (evaluate (faces 0) Relative.lineOp (Relative.normalized 0)) (align 0)
theorem facesTyped (Γ : Env) : Judges Γ facesOp (faceType 0) := by
  have v : Judges Γ (faces 0) (faceArgs 0) := facesChecked.closed 0 Γ
  have q : Judges Γ (Relative.normalized 0) (Relative.normalizeType 0) :=
    Relative.normalizedReady.closed 0 Γ
  exact ((v.app (Relative.lineTyped Γ)).app q).app (alignChecked.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Diagonal
