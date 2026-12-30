import FlatParameters.PromotionInputs

/-! The terminal columns evaluate the lifted identity and the initial segments. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def givenEnd (bind : Disjunction.Binder) (a m n : Form)
    (k : Form → Form → Form → Form → Form) :=
  bind a fun e => bind (Relative.Lattice.topJoin a e n) fun tr =>
  bind (eq (app m e) (ident a)) fun d => bind (endAt a e m) (k e tr d)

def identityTerm := lam fullType fun h => points lam fun a b s m n _ p f _ u t =>
  givenEnd lam a m n fun e tr d _ =>
    lam a fun j =>
      let z := two n e j
      let r := chain 0 (arr a a) (app m z) (app m e) (ident a) (ap m (app tr j)) d
      let k := six (six h a b s u t j) (app m z) j (ident a) r j (refl j)
      four k (app p z) (two f e j) (refl b) (refl j)

def lengthTerm := lam fullType fun h => points lam fun a b s m n _ p _ g u t =>
  givenEnd lam a m n fun e tr _ q =>
    lam a fun j =>
      let z := two n e j
      let r := back 0 a z e (app tr j)
      let k := six (six h a b s u t j) (app m j) e (app m j) (refl (app m j)) z r
      four k (app p j) (app q j) (app p j) (two g e j)

def identityLaw := points all fun a b _ m n _ p f _ _ t =>
  givenEnd all a m n fun e _ _ _ =>
    all a fun j => eq (two (left a m n p f t) e j) (app (lam a (sectionAt a b t)) j)
def lengthLaw := points all fun a _ _ m n _ p _ g _ t =>
  givenEnd all a m n fun e _ _ q =>
    all a fun j => eq (app (lam a (endpoint e m p q t)) j) (two (right a m n p g t) e j)

theorem identityChecked : Every .empty (identityTerm 0) (arr fullType identityLaw 0) :=
  validate (by unfold accepts; decide +kernel)
theorem lengthChecked : Every .empty (lengthTerm 0) (arr fullType lengthLaw 0) :=
  validate (by unfold accepts; decide +kernel)

def identityOp := app identityTerm change
def lengthOp := app lengthTerm change
theorem identityReady : Every .empty (identityOp 0) (identityLaw 0) :=
  identityChecked.app changeReady
theorem lengthReady : Every .empty (lengthOp 0) (lengthLaw 0) :=
  lengthChecked.app changeReady

end RSTT.FlatParameters.Derivation.Promotion.Corners
