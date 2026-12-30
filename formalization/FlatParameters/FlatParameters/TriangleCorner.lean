import FlatParameters.FixedHorn

/-! Compare initial values in the dependent family over the two proofs of the order at the common vertex. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def identityLine (a : Form) := lam a fun x => x

def compatible (p d l r t : Form) :=
  all (all p (app d)) fun f => eq (app t (app f l)) (app f r)
def matching (p d l r : Form) :=
  Form.sum (arr (app d l) (app d r)) (compatible p d l r)
def together (p d l : Form) :=
  pair (matching p d l l) (identityLine (app d l)) (lam (all p (app d)) fun f => refl (app f l))
def compare (p d l r u : Form) :=
  carry 0 p (lam p (matching p d l)) l (together p d l) r u
def compareTerm := lam (U 0) fun p => lam (arr p (U 0)) fun d =>
  lam p fun l => lam p fun r => lam (eq l r) (compare p d l r)
def compareType := all (U 0) fun p => all (arr p (U 0)) fun d =>
  all p fun l => all p fun r => arr (eq l r) (matching p d l r)
theorem compareChecked : Every .empty (compareTerm 0) (compareType 0) :=
  validate (by unfold accepts; decide +kernel)

def plain (p a l r u : Form) :=
  pair (matching p (constLine p a) l r) (identityLine a) (lam (arr p a) fun f => ap f u)
def computes (p a l r u : Form) :=
  eq (compare p (constLine p a) l r u) (plain p a l r u)

def computation := lam (U 0) fun p => lam (U 0) fun a =>
  lam p fun l => lam p fun r => lam (eq l r) fun u =>
  let motive := lam p fun y => lam (eq l y) fun e => computes p a l y e
  induction 0 p l motive (refl (together p (constLine p a) l)) r u
def computationType := all (U 0) fun p => all (U 0) fun a =>
  all p fun l => all p fun r => all (eq l r) (computes p a l r)

theorem computationChecked : Every .empty (computation 0) (computationType 0) :=
  validate (by unfold accepts; decide +kernel)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
