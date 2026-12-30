import FlatParameters.RhoCornerTotal

/-! The displayed code records the change in transport for the common vertex of two faces. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

namespace Joint
def sectionAt (p f : Form) := lam p fun t => snd (app f t)
def rightValue (t z p x a f l r q : Form) :=
  let g := curve p f
  let d := compose p a g
  let y := snd (app f l)
  let w := five t p d l r q
  let q' := projected p f q
  let op := app (fst w) y
  let α := four (four z p x a g) l r q y
  let β := app (snd w) (sectionAt p f)
  let c := app (Literal.motion 0 (app d r)
    (Pullback.turn x a g l r q y) op α (snd (app f r))) β
  pair (code x a f l r) q' c
def right (t z p x a f l r q k : Form) :=
  pair (span p x a f l r q k) (rightValue t z p x a f l r q)
    (refl (app k (projected p f q)))

def rightTerm (n : Nat) := lam Triangular.compareType fun t => lam (Pullback.turnType n t) fun z =>
  inputs n lam fun p x a f l r q =>
    lam (U n) fun u => lam (arr (sameAt f l r) u) (right t z p x a f l r q)
def rightType (n : Nat) := all Triangular.compareType fun t => arr (Pullback.turnType n t) (family n)
theorem rightChecked0 : Every .empty (rightTerm 0 0) (rightType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem rightChecked1 : Every .empty (rightTerm 1 0) (rightType 1 0) :=
  validate (by unfold accepts; decide +kernel)
def fromSections (n : Nat) := two (rightTerm n) Triangular.compareTerm (Pullback.turnOp n)
theorem fromSectionsTyped0 : Every .empty (fromSections 0 0) (family 0 0) :=
  (rightChecked0.app Triangular.compareChecked).app Pullback.turnReady0
theorem fromSectionsTyped1 : Every .empty (fromSections 1 0) (family 1 0) :=
  (rightChecked1.app Triangular.compareChecked).app Pullback.turnReady1
end Joint
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
