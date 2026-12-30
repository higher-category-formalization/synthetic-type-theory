import FlatParameters.MatchingInversion
import FlatParameters.PromotionRowEquality

/-! Cancel an equivalence on the target side of a homotopy
triangle. The inverse and equality lifting are taken from the
specified contractible fibers. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

open Promotion.Interpolation (cancelType)
def injectivity := all (U 0) fun a => all (U 0) fun b => all (arr a b) fun f =>
  arr (isEquiv a b f) (separation a f)
def cancelBody := lam cancelType fun c =>
  lam (U 0) fun a => lam (U 0) fun b => lam (arr a b) fun f =>
  lam (isEquiv a b f) fun h => lam a fun x => lam a fun y =>
    six c a b f x y (app h (app f y))
theorem cancelChecked : Every .empty (cancelBody 0) (arr cancelType injectivity 0) :=
  validate (by unfold accepts; decide +kernel)
def cancelOp := app cancelBody (app Promotion.Interpolation.cancel Promotion.Interpolation.allEqual)
theorem cancelReady : Every .empty (cancelOp 0) (injectivity 0) :=
  cancelChecked.app (Promotion.Interpolation.cancelChecked.app Promotion.Interpolation.centerChecked)

def triple (k : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  k (U 0) fun a => k (U 0) fun b => k (U 0) fun c => k (arr a b) fun f =>
  k (arr b c) fun g => k (arr a c) fun h =>
  k (isEquiv b c g) fun e => k (isEquiv a c h) fun d =>
  k (all a fun x => eq (app g (app f x)) (app h x)) (body a b c f g h e d)

def post := lam equivalence fun inv => lam injectivity fun inj =>
  triple lam fun a b c f g h e d p =>
    let atF := fun x => app g (app f x)
    let l := lam a fun x => lam a fun y => lam (eq (app f x) (app f y)) fun q =>
      let s := chain 0 c (atF x) (atF y) (app h y) (ap g q) (app p y)
      let r := chain 0 c (app h x) (atF x) (app h y)
        (back 0 c (atF x) (app h x) (app p x)) s
      three (four inj a c h d) x y r
    let r := lam b fun y =>
      let t := fst (app d (app g y))
      let x := fst t
      let s := chain 0 c (atF x) (app h x) (app g y) (app p x) (snd t)
      pair (Form.fiber a f y) x (three (four inj b c g e) (app f x) y s)
    five inv a b f l r

def postType := triple all fun a b _ f _ _ _ _ _ => isEquiv a b f
def postArgs := arr equivalence (arr injectivity postType)
theorem postChecked : Every .empty (post 0) (postArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def postOp := evaluate (post 0) invOp (cancelOp 0)
theorem postTyped (Γ : Env) : Judges Γ postOp (postType 0) := by
  have k : Judges Γ (post 0) (postArgs 0) := postChecked.closed 0 Γ
  have h : Judges Γ (cancelOp 0) (injectivity 0) := cancelReady.closed 0 Γ
  exact (k.app (invTyped Γ)).app h

end RSTT.FlatParameters.Derivation.Matching
