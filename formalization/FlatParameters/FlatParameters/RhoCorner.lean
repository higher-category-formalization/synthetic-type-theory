import FlatParameters.RhoPullback

/-! At the common vertex the transported section value agrees with transport over the base horn. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback

def turn (x a f l r q v : Form) :=
  TT.Induction.carry 0 x a (app f l) v (app f r) (ap f q)
def baseCase (k : Form) := all (U 0) fun p => all (arr p (U 0)) fun d =>
  all p fun l => all (app d l) fun v => eq v (app (fst (five k p d l l (refl l))) v)
def origin := lam (U 0) fun p => lam (arr p (U 0)) fun d =>
  lam p fun l => lam (app d l) fun v => refl v
def sameOrigin := all (U 0) fun p => all (arr p (U 0)) fun d =>
  all p fun l => all (app d l) fun v => eq v v
def baseScope := Scope.empty.bind (Triangular.compareType 0)
theorem baseChecked : Every .empty (origin 0) (sameOrigin 0) :=
  validate (by unfold accepts; decide +kernel)
theorem baseCodeChecked : Every baseScope.env (baseCase (free 0) 1) (.univ 1) := by
  have h := ((check (search 90) baseScope (embed (baseCase (free 0) 1)) (.univ 1)).get
    (by decide +kernel)).down
  rw [raw_embed] at h
  exact h
theorem baseBeta : Conv (sameOrigin 0) (baseCase Triangular.compareTerm 0) :=
  ((conversion _ _ 65).get (by decide +kernel)).down
theorem start : Every .empty (origin 0) (baseCase Triangular.compareTerm 0) :=
  baseChecked.conv (instantiate (i:=1) baseCodeChecked Triangular.compareChecked) baseBeta

def cornerComparison (k p x a f l r q v : Form) :=
  eq (turn x a f l r q v) (app (fst (five k p (compose p a f) l r q)) v)
def cornerData (n : Nat) (bind : Disjunction.Binder)
    (body : Form → Form → Form → Form → Form → Form → Form → Form → Form) :=
  bind (U 0) fun p => bind (U n) fun x => bind (arr x (U 0)) fun a =>
  bind (arr p x) fun f => bind p fun l => bind p fun r => bind (eq l r) fun q =>
  bind (app a (app f l)) (body p x a f l r q)
def turnType (n : Nat) (k : Form) := cornerData n all (cornerComparison k)
def changeType (n : Nat) := all Triangular.compareType fun k => arr (baseCase k) (turnType n k)
def change (n : Nat) := lam Triangular.compareType fun k => lam (baseCase k) fun h =>
  cornerData n lam fun p x a f l r q v =>
  induction 0 p l (lam p fun y => lam (eq l y) fun e =>
    cornerComparison k p x a f l y e v) (four h p (compose p a f) l v) r q
theorem changeChecked0 : Every .empty (change 0 0) (changeType 0 0) :=
  validate (by unfold accepts; decide +kernel)
theorem changeChecked1 : Every .empty (change 1 0) (changeType 1 0) :=
  validate (by unfold accepts; decide +kernel)
def turnOp (n : Nat) := two (change n) Triangular.compareTerm origin
theorem turnReady0 : Every .empty (turnOp 0 0) (turnType 0 Triangular.compareTerm 0) :=
  (changeChecked0.app Triangular.compareChecked).app start
theorem turnReady1 : Every .empty (turnOp 1 0) (turnType 1 Triangular.compareTerm 0) :=
  (changeChecked1.app Triangular.compareChecked).app start

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
