import FlatParameters.Cocone
namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Push
open TT.Form TT.Induction


def compatible (l r f g _z u v h : Form) :=
  prod (eq (restrictTo l (binary .left f g) h) u) (eq (restrictTo r (binary .right f g) h) v)
def glued (l r f g z u v : Form) :=
  sum (arr (binary .pushout f g) z) (compatible l r f g z u v)
def joinTerm (i : Nat) := span i lam fun p a l r f g z u v q =>
  let d := constFamily f g z
  let c := boundary i p a l r f g z u v q
  let w := inputs i p a l r f g d
  let h := induced p a l r f g d c
  let b := computes p a l r f g d c
  let left := binary .ap (lam w fst) b
  let right := binary .ap (lam w fun x => fst (snd x)) b
  pair (glued l r f g z u v) h (pair (compatible l r f g z u v h) left right)

def joinType (i : Nat) := span i all fun _ _ l r f g z u v _ => glued l r f g z u v
theorem joinTermChecked :
    Every .empty (joinTerm 0 0) (joinType 0 0) :=
  validate (by unfold accepts; decide +kernel)

end Push
end RSTT.FlatParameters.Derivation
