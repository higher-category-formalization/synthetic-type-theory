import FlatParameters.RhoCornerDisplayed

/-! Reflexivity of the common-vertex code with its equality in the projection pullback. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

namespace Joint

def variables (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U n) fun x => bind (arr x (U 0)) fun a =>
  bind (arr p (PairPaths.total x a)) fun f => bind p fun l =>
  bind (U n) fun u => bind (arr (sameAt f l l) u) (body p x a f l u)
def center (p x a f l k : Form) :=
  let v := app f l
  pair (span p x a f l l (refl l) k) (PairPaths.root x a (fst v) (snd v))
    (refl (app k (refl (fst v))))
def atStart (n : Nat) := variables n lam fun p x a f l _ k =>
  refl (center p x a f l k)
def trivial (n : Nat) := variables n all fun p x a f l _ k =>
  let root := center p x a f l k
  eq root root
def goal (n : Nat) := base n (fromTotal n) (fromSections n)
theorem startChecked0 : Every .empty (atStart 0 0) (trivial 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem startChecked1 : Every .empty (atStart 1 0) (trivial 1 0) :=
  validate (by unfold accepts; decide +kernel)
theorem startBeta0 : Conv (trivial 0 0) (goal 0 0) :=
  ((conversion _ _ 140).get (by decide +kernel)).down
theorem startBeta1 : Conv (trivial 1 0) (goal 1 0) :=
  ((conversion _ _ 140).get (by decide +kernel)).down
end Joint
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
