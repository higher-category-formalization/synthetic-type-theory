import FlatParameters.HornSeparation

/-! Read the two sides of the triangle along the prescribed edges. -/
namespace RSTT.FlatParameters.Derivation.Horn
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def edgeType :=
  frame all fun a b e m _ => all (lowerBound a b m) fun v =>
  all (upperBound a e m) fun w => all (U 0) fun t =>
  all (arr a t) fun x => all (arr a t) fun y =>
  arr (allFaces a b e m t x y) (triangle a b e m v w t x y)

def edgeTerm :=
  lam divideType fun k =>
  frame lam fun a b e m s => lam (lowerBound a b m) fun v =>
  lam (upperBound a e m) fun w => lam (U 0) fun t =>
  lam (arr a t) fun x => lam (arr a t) fun y =>
  lam (allFaces a b e m t x y) fun z =>
    let d := four (five k a b e m s) t x y z
    let l := lam a fun i => two (fst (snd d)) (app (lower a b m v) i) (refl b)
    let r := lam a fun j => two (snd (snd d)) (app (upper a e m w) j) (refl e)
    pair (triangle a b e m v w t x y) (fst d) (pair (sides a b e m v w t x y (fst d)) l r)

def edgeInputs := arr divideType edgeType

theorem edgeChecked : Every .empty (edgeTerm 0) (edgeInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def edgeOp := Expr.two .app (edgeTerm 0) divided
theorem edgeTyped (Γ : Env) : Judges Γ edgeOp (edgeType 0) := by
  have t : Judges Γ (edgeTerm 0) (edgeInputs 0) := edgeChecked.closed 0 Γ
  exact t.app (dividedTyped Γ)

end RSTT.FlatParameters.Derivation.Horn
