import FlatParameters.JoinNatural

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Transport the whole cone, including its square, along the
identification of restricted data provided by the pushout. -/

def commute (p q a u v w z b c : Form) :=
  all p fun x => all q fun y =>
    square a z (app u x) (app v y) (app b x) (app c y) (two w x y)
def cone (p q a u v w z : Form) :=
  sum (leg p z u) fun b => sum (leg q z v) (commute p q a u v w z b)
def pointed (p q a u v w : Form) := sum a (cone p q a u v w)

def packCone (p q a u v w z b c d : Form) :=
  pair (cone p q a u v w z) b (pair (sum (leg q z v) (commute p q a u v w z b)) c d)

def descent :=
  lam (U 0) fun x => lam (U 0) fun y => lam (arr x y) fun f =>
  lam (isEquiv x y f) fun e => lam (arr y (U 0)) fun m =>
  lam (all x fun i => app m (app f i)) fun h => lam y fun j =>
    let z := fst (app e j)
    carry 0 y m (app f (fst z)) (app h (fst z)) j (snd z)

def descentType :=
  all (U 0) fun x => all (U 0) fun y => all (arr x y) fun f =>
  arr (isEquiv x y f) (all (arr y (U 0)) fun m =>
  arr (all x fun i => app m (app f i)) (all y (app m)))

theorem descentChecked : Every .empty (descent 0) (descentType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Seam
