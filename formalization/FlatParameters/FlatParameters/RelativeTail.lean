import FlatParameters.RelativeDiagonal
import FlatParameters.RelativeClipping

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! The right edge and the diagonal have the same values above i.
The tail condition on the right edge therefore descends to the
diagonal itself, with comparison at 1 supplied by the same lemma. -/

def laws (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form) :=
  frameArgs bind fun a b e m s v w r d n =>
  bind (above a m n) fun u => bind (topJoin a e n) fun high => bind (repeatJoin a n) fun rep =>
  bind (bottomJoin a b n) fun low => bind (topMeet a e m) fun mh =>
  bind (absorb a n m) (body a b e m s v w r d n u high rep low mh)

def longArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  laws bind fun a b e m s v w r d n u high rep low mh abs =>
  bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr (tri a m) t) fun h => bind a fun i =>
  bind (tail a e n (lower a b m v) h i) fun l => bind (tail a e n (upper a e m w) h i)
    (body a b e m s v w r d n u high rep low mh abs t seg h i l)

def inherited :=
  lam segmentType fun p =>
  longArgs lam fun a b e m s v w r d n u high rep _ _ _ t seg h i l k => lam a fun j =>
    let compare := five (six (six p a b e m s v) w r d n u high) t seg h i l
    let x := two n j i
    let left := fun z => app h (app (thin a m d) z)
    let right := fun z => app h (app (upper a e m w) z)
    let q := two compare x (two rep j i)
    let z := two compare e (app high i)
    chain 0 t (left x) (right x) (left e) q
      (chain 0 t (right x) (right e) (left e) (app k j) (back 0 t (left e) (right e) z))

def inheritedType :=
  longArgs all fun a _ e m _ _ _ _ d n _ _ _ _ _ _ _ _ h i _ _ =>
    tail a e n (thin a m d) h i

theorem inheritedChecked : Every .empty (inherited 0) (arr segmentType inheritedType 0) :=
  validate (by unfold accepts; decide +kernel)

def inheritOp := Expr.two .app (inherited 0) segmentOp

theorem inheritTyped (Γ : Env) : Judges Γ inheritOp (inheritedType 0) := by
  have h : Judges Γ (inherited 0) (arr segmentType inheritedType 0) :=
    inheritedChecked.closed 0 Γ
  exact h.app (segmentTyped Γ)

end RSTT.FlatParameters.Derivation.Relative.Shift
