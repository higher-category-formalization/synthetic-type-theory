import FlatParameters.RelativeTrace

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Compute along both edges by evaluating the trace at the
corresponding horn points and then using the section laws. -/

def recovered (a u h l : Form) := all a fun i => eq (app h (app u i)) (app l i)

def response (a b e m v w f g l k : Form) :=
  sum (links (tri a m) f g) fun h =>
    Form.prod (recovered a (lower a b m v) h l) (recovered a (upper a e m w) h k)

def lawTerm :=
  lam (introType 0) fun ins =>
  pathArgs lam fun a b e m _ v w _ _ f g l k _ =>
  lam (patch a b e m v w (equality a m f g) l k) fun z =>
  lam (trace a b e m f g (fst z)) fun u =>
    let h := fst u
    let p := lam a fun i =>
      let q := app (snd (two ins (eq i e) (eq b b))) (refl b)
      let s := app (lower a b m v) i
      let r := atHorn a b e m i b (app v i) q
      chain 0 (eq (app f s) (app g s)) (app h s) (app (fst z) r) (app l i)
        (app (snd u) r) (two (fst (snd z)) i q)
    let j := lam a fun i =>
      let q := app (fst (two ins (eq e e) (eq i b))) (refl e)
      let s := app (upper a e m w) i
      let r := atHorn a b e m e i (app w i) q
      chain 0 (eq (app f s) (app g s)) (app h s) (app (fst z) r) (app k i)
        (app (snd u) r) (two (snd (snd z)) i q)
    pair (response a b e m v w f g l k) h
      (pair (Form.prod (recovered a (lower a b m v) h l) (recovered a (upper a e m w) h k)) p j)

def lawType :=
  pathArgs all fun a b e m _ v w _ _ f g l k _ =>
  all (patch a b e m v w (equality a m f g) l k) fun z =>
  arr (trace a b e m f g (fst z)) (response a b e m v w f g l k)

theorem lawChecked : Every .empty (lawTerm 0) (arr (introType 0) lawType 0) :=
  validate (by unfold accepts; decide +kernel)

def lawOp := Expr.two .app (lawTerm 0) (introOp 0)

theorem lawTyped (Γ : Env) : Judges Γ lawOp (lawType 0) := by
  have h : Judges Γ (lawTerm 0) (arr (introType 0) lawType 0) := lawChecked.closed 0 Γ
  exact h.app (introTyped Γ 0)

end RSTT.FlatParameters.Derivation.Relative
