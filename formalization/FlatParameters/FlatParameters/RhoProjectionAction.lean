import FlatParameters.RhoOuterPullback

/-! Projection of a horn acts on the same path of order witnesses. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

def inputs (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U n) fun x => bind (arr x (U 0)) fun a =>
  bind (arr p (PairPaths.total x a)) fun f =>
  bind p fun l => bind p fun r => bind (eq l r) (body p x a f l r)
def curve (p f : Form) := lam p fun v => fst (app f v)
def action (x a f q : Form) := ap (PairPaths.project x a) (ap f q)
def projected (p f q : Form) := ap (curve p f) q
def exactAt (p x a f q : Form) := eq (action x a f q) (projected p f q)
def law (n : Nat) := inputs n all fun p x a f _ _ q => exactAt p x a f q
def map (n : Nat) := inputs n lam fun p x a f l r q =>
  induction n p l (lam p fun y => lam (eq l y) (exactAt p x a f))
    (refl (refl (fst (app f l)))) r q
theorem mapChecked0 : Every .empty (map 0 0) (law 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem mapChecked1 : Every .empty (map 1 0) (law 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
