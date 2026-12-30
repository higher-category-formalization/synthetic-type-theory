import FlatParameters.PromotionOutputs

/-! Two applications of the dependent diagonal lemma. No cocartesian composition law occurs. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def axes (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form → Form → Form → Form → Form → Form → Form → Form) :=
  Horn.frame bind fun a b e m s => bind (reflexive a m) fun r =>
  bind (arr a (U 0)) fun u => bind (Diagonal.required a b e m u) fun h =>
  bind (app u b) fun x => bind (Diagonal.square a u) fun f => bind (Diagonal.square a u) fun g =>
  bind (Diagonal.starts a b f x) fun p => bind (Diagonal.starts a b g x) fun q =>
  bind (all a fun j => eq (two f j j) (two g j j)) fun l =>
  bind (Diagonal.sectionsOf a u) fun y => bind (Diagonal.sectionsOf a u) fun z =>
  bind (all a fun j => eq (two f e j) (app z j)) fun c =>
  bind (all a fun j => eq (app y j) (two g e j)) (k a b e m s r u h x f g p q l y z c)

def close := lam Diagonal.compareType fun diag => lam GluingHorn.fe fun ext =>
  axes lam fun a b e m s r u h x f g p q l y z c d =>
    let pass := two (six diag a b e m s r) u h
    let path := lam a fun j =>
      let t := app u j
      let v := two g j j
      let w := two f j j
      let y₁ := two g e j
      let z₁ := two f e j
      let i := back 0 t v y₁ (four pass g x q j)
      let k := chain 0 t (app y j) y₁ v (app d j) i
      let n := chain 0 t (app y j) v w k (back 0 t w v (app l j))
      let o := chain 0 t w z₁ (app z j) (four pass f x p j) (app c j)
      chain 0 t (app y j) w (app z j) n o
    five ext a u y z path

def closeType := axes all fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ y z _ _ => eq y z
def closeArgs := arr Diagonal.compareType (arr GluingHorn.fe closeType)

theorem closeChecked : Every .empty (close 0) (closeArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def closeOp := evaluate (close 0) Diagonal.op extProof.read
theorem closeTyped (Γ : Env) : Judges Γ closeOp (closeType 0) := by
  have v : Judges Γ (close 0) (closeArgs 0) := closeChecked.closed 0 Γ
  exact (v.app (Diagonal.compareTyped Γ)).app (GluingHorn.feTyped.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Corners
