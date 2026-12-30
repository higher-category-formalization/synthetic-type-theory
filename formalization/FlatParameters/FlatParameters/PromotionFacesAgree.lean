import FlatParameters.PromotionMarkPaths

/-! The two parameterizations of an initial segment. At (i,j)
we can vary its length to i ∨ j or its argument to i ∨ j. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Corners
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 4900000

def beginAt (a b m : Form) := all a fun i => eq b (two m i b)
def endAt (a e m : Form) := all a fun i => eq (two m i e) i
def first (a m n : Form) := all a fun i => all a fun j => eq (two m (two n i j) j) j
def last (a m n : Form) := all a fun i => all a fun j => eq (two m j (two n i j)) j
def ident (a : Form) := lam a id

def left (a m n p f t : Form) := lam a fun i => lam a fun j =>
  five t (app m (two n i j)) j j (app p (two n i j)) (two f i j)
def right (a m n p g t : Form) := lam a fun i => lam a fun j =>
  five t (app m j) (two n i j) j (app p j) (two g i j)
def sectionAt (a b t j : Form) := five t (ident a) j j (refl b) (refl j)
def endpoint (e m p q t j : Form) := five t (app m j) e j (app p j) (app q j)
def via (a m n p f g t : Form) :=
  all a fun j => eq (two (left a m n p f t) j j) (two (right a m n p g t) j j)

def values (a b m n : Form) (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form) :=
  bind (beginAt a b m) fun p => bind (first a m n) fun f => bind (last a m n) fun g =>
  bind (arr a (U 0)) fun u => bind (valueType a b u) (k p f g u)
def points (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form →
      Form) :=
  bind (U 0) fun a => bind a fun b => bind (Relative.isSet a) fun s =>
  bind (op a) fun m => bind (op a) fun n => bind (reflexive a n) fun r =>
  values a b m n bind (k a b s m n r)

def agree := lam fullType fun h => points lam fun a b s m n r p f g u t =>
  lam a fun j =>
    let z := two n j j
    let w := six h a b s u t j
    let v := six w (app m z) j (app m j) (ap m (app r j)) z (back 0 a z j (app r j))
    four v (app p z) (two f j j) (app p j) (two g j j)

def agreeType := points all fun a _ _ m n _ p f g _ t => via a m n p f g t

theorem agreeChecked : Every .empty (agree 0) (arr fullType agreeType 0) :=
  validate (by unfold accepts; decide +kernel)

def commonOp := app agree change
theorem commonReady : Every .empty (commonOp 0) (agreeType 0) :=
  agreeChecked.app changeReady

end RSTT.FlatParameters.Derivation.Promotion.Corners
