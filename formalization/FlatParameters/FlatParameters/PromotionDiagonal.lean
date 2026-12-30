import FlatParameters.PromotionRestriction

/-! A square of sections of a single line with constant start.
Its diagonal and its terminal column agree, pointwise. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Diagonal
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

def inputs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form) :=
  frame bind fun a b e m s => bind (reflexive a m) fun r =>
  bind (arr a (U 0)) fun u => bind (required a b e m u) fun h =>
  bind (square a u) fun f => bind (app u b) fun x =>
  bind (starts a b f x) (k a b e m s r u h f x)

def compare := lam faceType fun sides => lam liftType fun solve =>
  inputs lam fun a b e m s r u h f x q =>
    let k := two (six sides a b e s u f) x q
    let z := two (six solve a b e m u h) f k
    lam a fun j => ap (lam (source a m u) fun w => app w (Horn.atPoint a m j j (app r j))) z

def statement (a e f : Form) := all a fun j => eq (two f j j) (two f e j)
def compareType := inputs all fun a _ e _ _ _ _ _ f _ _ => statement a e f
def compareInputs := arr faceType (arr liftType compareType)

theorem compareChecked : Every .empty (compare 0) (compareInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def op := evaluate (compare 0) facesOp liftOp
theorem compareTyped (Γ : Env) : Judges Γ op (compareType 0) := by
  have v : Judges Γ (compare 0) (compareInputs 0) := compareChecked.closed 0 Γ
  exact (v.app (facesTyped Γ)).app (liftReady.closed 0 Γ)

def result := all (arr I (U 0)) fun u => arr (required I lo hi meet u)
  (all (square I u) fun f => all (app u lo) fun x => arr (starts I lo f x) (statement I hi f))
def actual := Expr.two .app (intervalArgs op) (.basic .leSelf)

theorem actualTyped (Γ : Env) : Judges Γ actual (result 0) :=
  ((((((compareTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .leSelf)

end RSTT.FlatParameters.Derivation.Promotion.Diagonal
