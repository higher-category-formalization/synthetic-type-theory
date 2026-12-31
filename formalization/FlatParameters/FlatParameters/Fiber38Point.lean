import FlatParameters.Fiber38Cover

/-! Extension in two propositional indices with a specified value
at one pair. Normalize each path chosen by propositionality before
transport to make both base computations available. -/
namespace RSTT.FlatParameters.Derivation.Fiber38
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 36000
set_option maxHeartbeats 6400000
set_option pp.maxSteps 2000

def normalize (x a u b : Form) :=
  chain 1 x a a b (back 1 x a a (two u a a)) (two u a b)
def place (x y d a b e s t p q : Form) :=
  let mid := carry 1 x (lam x fun z => two d z b) a e s p
  carry 1 y (app d s) b mid t q

def extension (x y d a b e : Form) :=
  Form.sum (all x fun s => all y (two d s)) fun w => eq (two w a b) e
def point (bind : Disjunction.Binder) (k : Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 1) fun x => bind (U 1) fun y => bind (arr x (arr y (U 1))) fun d =>
  bind x fun a => bind y fun b => bind (two d a b) (k x y d a b)
def extend := point all fun x y d a b e =>
  arr (unique x) (arr (unique y) (extension x y d a b e))
def base := point all fun x y d a b e =>
  all (eq a a) fun p => all (eq b b) fun q => arr (eq p (refl a)) (arr (eq q (refl b))
    (eq (place x y d a b e a b p q) e))
def baseProof := point lam fun x y d a b e =>
  lam (eq a a) fun p => lam (eq b b) fun q => lam (eq p (refl a)) fun u => lam (eq q (refl b)) fun v =>
    let m := fun p q => eq (place x y d a b e a b p q) e
    let s := fun z r => carry 1 (eq z z) r (refl z)
    let step := s b (lam (eq b b) (m (refl a))) (refl e) q (back 1 (eq b b) q (refl b) v)
    s a (lam (eq a a) fun r => m r q) step p (back 1 (eq a a) p (refl a) u)

def extendProof := lam base fun beta => point lam fun x y d a b e =>
  lam (unique x) fun u => lam (unique y) fun v =>
    let f := lam x fun s => lam y fun t =>
      place x y d a b e s t (normalize x a u s) (normalize y b v t)
    let h := two (two (six beta x y d a b e) (normalize x a u a) (normalize y b v b))
      (Disjunction.undo 1 x a a (two u a a)) (Disjunction.undo 1 y b b (two v b b))
    pair (extension x y d a b e) f h

theorem baseChecked : Every .empty (baseProof 0) (base 0) :=
  validate (by unfold accepts; decide +kernel)
theorem extendChecked : Every .empty (extendProof 0) (arr base extend 0) :=
  validate (by unfold accepts; decide +kernel)
def extendOp := Expr.two .app (extendProof 0) (baseProof 0)
theorem extendTyped : Every .empty extendOp (extend 0) := extendChecked.app baseChecked
end RSTT.FlatParameters.Derivation.Fiber38
