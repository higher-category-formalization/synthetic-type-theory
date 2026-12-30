import FlatParameters.PromotionClose

/-! Transport at every initial segment determines the original section. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def setup (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
       Form → Form → Form → Form → Form → Form → Form) :=
  Horn.frame bind fun a b e o s => bind (reflexive a o) fun α =>
  bind (op a) fun m => bind (op a) fun n => bind (reflexive a n) fun r =>
  bind (beginAt a b m) fun p => bind (endAt a e m) fun q =>
  bind (first a m n) fun f => bind (last a m n) fun g =>
  bind (eq (app m b) (constLine a b)) fun c => bind (Relative.Lattice.topJoin a e n) fun tr =>
  bind (eq (app m e) (ident a)) (k a b e o s α m n r p q f g c tr)

def inputs (bind : Disjunction.Binder) (a b e o : Form)
    (k : Form → Form → Form → Form → Form → Form → Form) :=
  bind (arr a (U 0)) fun u => bind (Diagonal.required a b e o u) fun h =>
  bind (app u b) fun x => bind (valueType a b u) fun t =>
  bind (begins a b t x) fun y => bind (fixed a b t x) (k u h x t y)

def assembly :=
  lam closeType fun finish => lam leftLaw fun l => lam rightLaw fun k =>
  lam identityLaw fun idLaw => lam lengthLaw fun ends => lam agreeType fun diag =>
  setup lam fun a b e o s α m n r p q f g c tr d =>
  inputs lam a b e o fun u h x t y z =>
    let atData := fun v => five (six v a b s m n r) p f g u t
    let head := fun v => four (atData v) c x y z
    let tailAt := fun v => four (atData v) e tr d q
    let w := six (six finish a b e o s α) u h x (left a m n p f t) (right a m n p g t) (head l)
    six w (head k) (atData diag) (lam a (endpoint e m p q t)) (lam a (sectionAt a b t))
      (tailAt idLaw) (tailAt ends)

def result (a b e o m p q : Form) := inputs all a b e o fun _ _ _ t _ _ =>
  eq (lam a (endpoint e m p q t)) (lam a (sectionAt a b t))
def assemblyType := setup all fun a b e o _ _ m _ _ p q _ _ _ _ _ => result a b e o m p q
def assemblyArgs := arr closeType (arr leftLaw (arr rightLaw
  (arr identityLaw (arr lengthLaw (arr agreeType assemblyType)))))

theorem assemblyChecked : Every .empty (assembly 0) (assemblyArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def assemblyOp := evaluate (evaluate (evaluate (assembly 0) closeOp (leftStart 0))
  (rightOp 0) (identityOp 0)) (lengthOp 0) (commonOp 0)
theorem assemblyTyped (Γ : Env) : Judges Γ assemblyOp (assemblyType 0) := by
  have h : Judges Γ (assembly 0) (assemblyArgs 0) := assemblyChecked.closed 0 Γ
  have t := (h.app (closeTyped Γ)).app (leftChecked.closed 0 Γ)
  have v := (t.app (rightReady.closed 0 Γ)).app (identityReady.closed 0 Γ)
  exact (v.app (lengthReady.closed 0 Γ)).app (commonReady.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Corners
