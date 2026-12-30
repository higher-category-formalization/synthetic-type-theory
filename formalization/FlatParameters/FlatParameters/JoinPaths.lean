import FlatParameters.JoinBoundary

/-! Choose paths from one injection to the whole join. Normalize
the paths along that same injection so their value at the center
is identified with reflexivity, without assuming UIP in the join. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def refl := unary .refl
def ap := binary .ap
def back (i : Nat) (t x y p : Form) :=
  induction i t x (lam t fun u => lam (eq x u) fun _ => eq u x) (refl x) y p
def chain (i : Nat) (t x y z p q : Form) :=
  induction i t y (lam t fun u => lam (eq y u) fun _ => eq x u) p z q

def based (t x : Form) := lam t (eq x)
def edge (p q g x y : Form) := app g (pair (Form.prod p q) x y)

def paths (i : Nat) (t p l h x : Form) := lam p fun y =>
  let b := app l x
  chain i t b b (app l y) (back i t b b (ap l (two h x x))) (ap l (two h x y))

def undo (i : Nat) (t x y k : Form) :=
  induction i t x (lam t fun u => lam (eq x u) fun p =>
    eq (chain i t u x u (back i t x u p) p) (refl u))
    (refl (refl x)) y k

def here (i : Nat) (t l h x : Form) := undo i t (app l x) (app l x) (ap l (two h x x))

def leftBaseType (i : Nat) := all (U i) fun t => all t fun x =>
  all (eq x x) fun u => arr (eq u (refl x)) (all t fun y => all (eq x y) fun k =>
    eq (carry i t (based t x) x u y k) k)

def leftBase (i : Nat) := lam (U i) fun t => lam t fun x =>
  lam (eq x x) fun u => lam (eq u (refl x)) fun c =>
  lam t fun y => lam (eq x y) fun k =>
    let m := lam t fun y => lam (eq x y) fun k => eq (carry i t (based t x) x u y k) k
    induction i t x m c y k

def rightBaseType (i : Nat) := all (U i) fun t => all t fun x =>
  all t fun y => all (eq x y) fun k =>
  all (eq y y) fun v => arr (eq v (refl y))
    (eq (carry i t (based t y) x (back i t x y k) y k) v)

def rightBase (i : Nat) := lam (U i) fun t => lam t fun x =>
  lam t fun y => lam (eq x y) fun k =>
  lam (eq y y) fun v => lam (eq v (refl y)) fun c =>
    chain i (eq y y) (chain i t y x y (back i t x y k) k) (refl y) v
      (undo i t x y k) (back i (eq y y) v (refl y) c)

theorem leftBaseChecked : Every .empty (leftBase 0 0) (leftBaseType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightBaseChecked : Every .empty (rightBase 0 0) (rightBaseType 0 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Disjunction
