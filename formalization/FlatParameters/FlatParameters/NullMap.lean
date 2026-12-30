import FlatParameters.JoinSpan
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction


/-! A locality witness contracts every map from the shape. -/
def constantMap (t z : Form) := lam z fun y => lam t fun _ => y
def locality (t z : Form) := isEquiv z (arr t z) (constantMap t z)
def null (t _z w : Form) := all t fun a => all t fun b => eq (app w a) (app w b)
def nullity (t z : Form) := all (arr t z) (null t z)
def atArg (t z p a : Form) := binary .ap (lam (arr t z) fun f => app f a) p
def refl (x : Form) := unary .refl x
def rev (i : Nat) (a x y p : Form) :=
  induction i a x (lam a fun t => lam (eq x t) fun _ => eq t x) (refl x) y p
def chain (i : Nat) (a x y z p q : Form) :=
  induction i a y (lam a fun t => lam (eq y t) fun _ => eq x t) p z q

def constantType (i : Nat) := all (U i) fun t => all (U i) fun z =>
  arr (locality t z) (nullity t z)
def constantTerm (i : Nat) := lam (U i) fun t => lam (U i) fun z =>
  lam (locality t z) fun k => lam (arr t z) fun w => lam t fun a => lam t fun b =>
    let c := fst (app k w)
    let p := snd c
    chain i z (app w a) (fst c) (app w b)
      (rev i z (fst c) (app w a) (atArg t z p a)) (atArg t z p b)

def backType (i : Nat) := all (U i) fun t => all (U i) fun s => all (U i) fun z =>
  all (arr t s) fun e => all (arr s z) fun w => all (arr t z) fun v =>
    arr (eq (restrictTo t e w) v) (arr (null s z w) (null t z v))

def back (i : Nat) := lam (U i) fun t => lam (U i) fun s => lam (U i) fun z =>
  lam (arr t s) fun e => lam (arr s z) fun w => lam (arr t z) fun v =>
  let u := restrictTo t e w
  lam (eq u v) fun p => lam (null s z w) fun k =>
    carry i (arr t z) (lam (arr t z) (null t z)) u
      (lam t fun a => lam t fun b => app (app k (app e a)) (app e b)) v p
theorem constantTermChecked :
    Every .empty (constantTerm 0 0) (constantType 0 0) :=
  validate (by unfold accepts; decide +kernel)

theorem backChecked :
    Every .empty (back 0 0) (backType 0 0) :=
  validate (by unfold accepts; decide +kernel)



end Push
end RSTT.FlatParameters.Derivation
