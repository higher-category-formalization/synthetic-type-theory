import FlatParameters.RelativeLongInterval

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

/-! Transfer a tail condition along a specified boundary homotopy. -/

def transfer :=
  lam (U 0) fun a => lam a fun e => lam (op a) fun n =>
  lam (U 0) fun b => lam (U 0) fun t => lam (arr a b) fun k => lam (arr b t) fun f =>
  lam (arr a t) fun x => lam a fun i =>
  lam (Disjunction.agreement a k f x) fun d => lam (tailAt a e n x i) fun s =>
  lam a fun j =>
    let u := two n j i
    let left := app f (app k u)
    let right := app f (app k e)
    chain 0 t left (app x u) right (app d u)
      (chain 0 t (app x u) (app x e) right (app s j) (back 0 t right (app x e) (app d e)))

def transferType :=
  all (U 0) fun a => all a fun e => all (op a) fun n =>
  all (U 0) fun b => all (U 0) fun t => all (arr a b) fun k => all (arr b t) fun f =>
  all (arr a t) fun x => all a fun i =>
  arr (Disjunction.agreement a k f x) (arr (tailAt a e n x i) (tail a e n k f i))

theorem transferChecked : Every .empty (transfer 0) (transferType 0) :=
  validate (by unfold accepts; decide +kernel)

def pairArgs (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form) :=
  laws bind fun a b e m s v w r d n u high rep low mh abs =>
  bind (U 0) fun t => bind (condition a b e m t) fun seg =>
  bind (arr a t) fun x => bind (arr a t) fun y =>
  bind (eq (app x e) (app y b)) fun p => bind a fun i =>
  bind (tailAt a e n x i) fun l => bind (tailAt a e n y i)
    (body a b e m s v w r d n u high rep low mh abs t seg x y p i l)

def augmented (a b e m v w r d t x y p i : Form) :=
  sum (Seam.arrangement a b e m v w r t x y p) fun z =>
    clippedEdge a m (thin a m d) (fst z) i

def attach :=
  lam transferType fun transferLaw => lam diagonalType fun k =>
  pairArgs lam fun a b e m s v w r d n u high rep low mh abs t seg x y p i l g =>
  lam (Seam.arrangement a b e m v w r t x y p) fun z =>
    let f := fst z
    let left := five (six transferLaw a e n (tri a m) t (lower a b m v)) f x i (fst (snd z)) l
    let right := five (six transferLaw a e n (tri a m) t (upper a e m w)) f y i (fst (snd (snd z))) g
    let step := four (six (six k a b e m s v) w r d n u high) rep low mh abs
    let h := six step t seg f i left right
    pair (augmented a b e m v w r d t x y p i) z h

def attachType := pairArgs all fun a b e m _ v w r d _ _ _ _ _ _ _ t _ x y p i _ _ =>
  arr (Seam.arrangement a b e m v w r t x y p) (augmented a b e m v w r d t x y p i)

def attachInputs := arr transferType (arr diagonalType attachType)
theorem attachChecked : Every .empty (attach 0) (attachInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def attachOp := evaluate (attach 0) (transfer 0) longOp

theorem attachTyped (Γ : Env) : Judges Γ attachOp (attachType 0) := by
  have h : Judges Γ (attach 0) (attachInputs 0) := attachChecked.closed 0 Γ
  have u : Judges Γ (transfer 0) (transferType 0) := transferChecked.closed 0 Γ
  exact (h.app u).app (longTyped Γ)

end RSTT.FlatParameters.Derivation.Relative.Shift
