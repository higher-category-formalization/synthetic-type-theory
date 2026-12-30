import FlatParameters.RhoCancel

/-! A type of common-vertex codes carrying the equality required by the homotopy pullback. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

namespace Joint
def sameAt (f l r : Form) := eq (fst (app f l)) (fst (app f r))
def code (x a f l r : Form) :=
  PairPaths.code x a (fst (app f l)) (fst (app f r)) (snd (app f l)) (snd (app f r))
def span (p x a f l r q k : Form) := Form.sum (code x a f l r) fun z =>
  eq (app k (fst z)) (app k (projected p f q))

def family (n : Nat) := inputs n all fun p x a f l r q =>
  all (U n) fun u => all (arr (sameAt f l r) u) (span p x a f l r q)
def specialize (v p x a f l r q u k : Form) :=
  three (six v p x a f l r) q u k
def statement (n : Nat) (v w p x a f l r q : Form) :=
  all (U n) fun u => all (arr (sameAt f l r) u) fun k =>
  eq (specialize v p x a f l r q u k) (specialize w p x a f l r q u k)
def base (n : Nat) (v w : Form) :=
  all (U 0) fun p => all (U n) fun x => all (arr x (U 0)) fun a =>
  all (arr p (PairPaths.total x a)) fun f => all p fun l =>
  statement n v w p x a f l l (refl l)
def derive (n : Nat) := lam (family n) fun v => lam (family n) fun w =>
  lam (base n v w) fun root => inputs n lam fun p x a f l r q =>
    let motive := lam p fun y => lam (eq l y) (statement n v w p x a f l y)
    induction (n+1) p l motive (five root p x a f l) r q
def result (n : Nat) := all (family n) fun v => all (family n) fun w =>
  arr (base n v w) (inputs n all (statement n v w))
theorem deriveChecked0 : Every .empty (derive 0 0) (result 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem deriveChecked1 : Every .empty (derive 1 0) (result 1 0) :=
  validate (by unfold accepts; decide +kernel)
end Joint
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
