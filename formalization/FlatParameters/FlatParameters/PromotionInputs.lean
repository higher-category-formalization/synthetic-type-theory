import FlatParameters.PromotionFacesAgree

/-! The two parameterizations start at the same prescribed point. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def begins (a b t x : Form) :=
  all (arr a a) fun l => markings all b l b b fun p q => eq (five t l b b p q) x
def fixed (a b t x : Form) := all a fun i =>
  eq (five t (constLine a b) i b (refl b) (refl b)) x

def givenStart (bind : Disjunction.Binder) (a b m u t : Form)
    (k : Form → Form → Form → Form → Form) :=
  bind (eq (app m b) (constLine a b)) fun c => bind (app u b) fun x =>
  bind (begins a b t x) fun y => bind (fixed a b t x) (k c x y)

def leftStart := points lam fun a b _ m n _ p f _ u t =>
  givenStart lam a b m u t fun _ _ y _ =>
    lam a fun i => three y (app m (two n i b)) (app p (two n i b)) (two f i b)
def rightStart := lam fullType fun h => points lam fun a b s m n _ p _ g u t =>
  givenStart lam a b m u t fun c x _ d =>
    lam a fun i =>
      let r := two n i b
      let k := six (six h a b s u t b) (app m b) r (constLine a b) c r (refl r)
      let cmp := four k (app p b) (two g i b) (refl b) (refl b)
      let z := five t (constLine a b) r b (refl b) (refl b)
      chain 0 (app u b) (two (right a m n p g t) i b) z x cmp (app d r)

def leftLaw := points all fun a b _ m n _ p f _ u t =>
  givenStart all a b m u t fun _ x _ _ => Diagonal.starts a b (left a m n p f t) x
def rightLaw := points all fun a b _ m n _ p _ g u t =>
  givenStart all a b m u t fun _ x _ _ => Diagonal.starts a b (right a m n p g t) x

theorem leftChecked : Every .empty (leftStart 0) (leftLaw 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightChecked : Every .empty (rightStart 0) (arr fullType rightLaw 0) :=
  validate (by unfold accepts; decide +kernel)

def rightOp := app rightStart change
theorem rightReady : Every .empty (rightOp 0) (rightLaw 0) :=
  rightChecked.app changeReady

end RSTT.FlatParameters.Derivation.Promotion.Corners
