import FlatParameters.PushOperation
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction


/-! Conversion of ordinary agreement into a path over the seam uses J.
The motive is constant, but its transport only computes at reflexivity. -/
def ordinary (i : Nat) (t z a b x y p q : Form) :=
  let d := lam t fun _ => z
  app (induction i t a (lam t fun u => lam (eq a u) fun w =>
    arr (eq x y) (over i t d a x u y w)) (lam (eq x y) id) b p) q

def agreement (a f g u v : Form) :=
  all a fun x => eq (app u (app f x)) (app v (app g x))

def span (i : Nat) (b : Bind)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  b (pushout i) fun p => b (U i) fun a => b (U i) fun l => b (U i) fun r =>
    b (arr a l) fun f => b (arr a r) fun g => b (U i) fun z =>
    b (arr l z) fun u => b (arr r z) fun v =>
      b (agreement a f g u v) (body p a l r f g z u v)

def constFamily (f g z : Form) := lam (binary .pushout f g) fun _ => z
def boundary (i : Nat) (p a l r f g z u v q : Form) :=
  let t := binary .pushout f g
  let d := constFamily f g z
  let e := along p a l r f g
  let h := lam a fun x =>
    ordinary i t z (app (binary .left f g) (app f x)) (app (binary .right f g) (app g x))
      (app u (app f x)) (app v (app g x)) (app e x) (app q x)
  pair (datum i a l r f g e d) u (pair (ends i a r f g e d u) v h)

def boundaryTerm (i : Nat) := span i lam (boundary i)
def boundaryType (i : Nat) := span i all fun p a l r f g z _ _ _ =>
  inputs i p a l r f g (constFamily f g z)
theorem boundaryTermChecked :
    Every .empty (boundaryTerm 0 0) (boundaryType 0 0) :=
  validate (by unfold accepts; decide +kernel)
end Push
end RSTT.FlatParameters.Derivation
