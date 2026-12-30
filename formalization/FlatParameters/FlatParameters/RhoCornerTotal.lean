import FlatParameters.RhoCornerCode

/-! The first code records the two paths of projections after applying the ordinary horn map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

namespace Joint
def leftValue (n : Nat) (x a f l r q : Form) :=
  pairCode n x a (app f l) (app f r) (ap f q)
def left (n : Nat) (s m p x a f l r q u k : Form) :=
  let c := leftValue n x a f l r q
  let e := five s x a (app f l) (app f r) (ap f q)
  let v := action x a f q
  let w := projected p f q
  let j := three (four m p x a f) l r q
  let op := Literal.motion n u (app k (fst c)) (app k v) (ap k e) (app k w)
  let pathMap := arr (eq (app k v) (app k w)) (eq (app k (fst c)) (app k w))
  let h := app (app (lam pathMap id) op) (ap k j)
  pair (span p x a f l r q k) c h

def leftTerm (n : Nat) := lam (pathType n) fun s => lam (law n) fun m =>
  inputs n lam fun p x a f l r q =>
    lam (U n) fun u => lam (arr (sameAt f l r) u) (left n s m p x a f l r q u)
def leftType (n : Nat) := arr (pathType n) (arr (law n) (family n))
theorem leftChecked0 : Every .empty (leftTerm 0 0) (leftType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem leftChecked1 : Every .empty (leftTerm 1 0) (leftType 1 0) :=
  validate (by unfold accepts; decide +kernel)
def fromTotal (n : Nat) := two (leftTerm n) (pathProof n) (map n)
theorem fromTotalTyped0 : Every .empty (fromTotal 0 0) (family 0 0) :=
  (leftChecked0.app pathChecked0).app mapChecked0
theorem fromTotalTyped1 : Every .empty (fromTotal 1 0) (family 1 0) :=
  (leftChecked1.app pathChecked1).app mapChecked1
end Joint
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
