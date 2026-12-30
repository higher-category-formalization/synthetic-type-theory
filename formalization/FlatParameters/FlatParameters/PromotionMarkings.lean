import FlatParameters.PromotionCurves
import FlatParameters.GluingCone

/-! End markings on a constant line. The line and its two marking
paths all vary. The only uniqueness used here is for interval paths. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

def constLine (a x : Form) := lam a fun _ => x
def ends (bind : Disjunction.Binder) (b e x l : Form) (k : Form → Form → Form) :=
  bind (eq x (app l b)) fun p => bind (eq (app l e) x) (k p)
def endCase (a b e x : Form) :=
  all (arr a a) fun l => ends all b e x l fun _ _ => U 0
def allCases (b e x d l : Form) := ends all b e x l (two (app d l))
def baseCase (a x d : Form) := three d (constLine a x) (refl x) (refl x)

def markArgs (bind : Disjunction.Binder)
    (k : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun a => bind a fun b => bind a fun e => bind a fun x =>
  bind (Relative.isSet a) fun s => bind (endCase a b e x) fun d =>
  bind (baseCase a x d) (k a b e x s d)

def base := markArgs lam fun a b e x s d v =>
  let l := constLine a x
  let u := refl x
  ends lam b e x l fun p q =>
    let z := eq x x
    let w := carry 0 z (lam z fun y => three d l y u) u v p (four s x x u p)
    carry 0 z (two d l p) u w q (four s x x u q)

def baseSpec := markArgs all fun a b e x _ d _ => allCases b e x d (constLine a x)
theorem baseChecked : Every .empty (base 0) (baseSpec 0) :=
  validate (by unfold accepts; decide +kernel)

def markedCase := lam baseSpec fun init => lam GluingHorn.fe fun ext =>
  markArgs lam fun a b e x s d v =>
  lam (arr a a) fun l => lam (all a fun i => eq (app l i) x) fun h =>
    let y := constLine a x
    let p := five ext a (constLine a a) l y h
    let r := back 0 (arr a a) l y p
    let k := app (six init a b e x s d) v
    carry 0 (arr a a) (lam (arr a a) (allCases b e x d)) y k l r

def markType := markArgs all fun a b e x _ d _ =>
  all (arr a a) fun l => arr (all a fun i => eq (app l i) x) (allCases b e x d l)
def markedArgs := arr baseSpec (arr GluingHorn.fe markType)
theorem markedChecked : Every .empty (markedCase 0) (markedArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def markOp := evaluate (markedCase 0) (base 0) extProof.read
theorem markReady : Every .empty markOp (markType 0) :=
  (markedChecked.app baseChecked).app GluingHorn.feTyped

end RSTT.FlatParameters.Derivation.Promotion.Geometry
