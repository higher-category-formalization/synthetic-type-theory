import FlatParameters.JoinInduction

/-! Currying the dependent matching datum uses Σ elimination. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def pairRule (i : Nat) := all (U i) fun p => all (U i) fun q =>
  all (arr (Form.prod p q) (U i)) fun m =>
  arr (all p fun x => all q fun y => app m (pair (Form.prod p q) x y))
    (all (Form.prod p q) (app m))

def pairRuleProof (i : Nat) : Script :=
  Script.lam (Script.U i) fun p => Script.lam (Script.U i) fun q =>
  let t := Derivation.prod p q
  Script.lam (Script.arr t (Script.U i)) fun d =>
  Script.lam (Script.piT p fun x => Script.piT q fun y =>
    Script.app d (Script.pair t x y)) fun h => Script.lam t fun z => Script.split z d h

theorem pairRuleChecked : Every .empty (pairRuleProof 0).read (pairRule 0 0) :=
  certified (t:=(pairRuleProof 0) 0) (g:=.empty) 80 (by decide +kernel)

def seam (i : Nat) (p q t l r g d u v : Form) :=
  all p fun x => all q fun y =>
    over i t d (app l x) (app u x) (app r y) (app v y) (app g (pair (Form.prod p q) x y))

def extend (i : Nat) (p q t l r g : Form) :=
  all (arr t (U i)) fun d =>
  all (side p l d) fun u => all (side q r d) fun v =>
    arr (seam i p q t l r g d u v) (completed p q t l r d u v)

def curryTerm (i : Nat) :=
  lam (pairRule i) fun split =>
  span i lam fun p q t l r g => lam (response i p q t l r g) fun h =>
  lam (arr t (U i)) fun d =>
  lam (side p l d) fun u => lam (side q r d) fun v =>
  lam (seam i p q t l r g d u v) fun m =>
    let w := lam (Form.prod p q) (matching i p q t l r g d u v)
    let b := sum (side q r d) fun v => all (Form.prod p q) (matching i p q t l r g d u v)
    two h d (pair (dataAt i p q t l r g d) u (pair b v (four split p q w m)))

def curryType (i : Nat) := arr (pairRule i) (span i all fun p q t l r g =>
  arr (response i p q t l r g) (extend i p q t l r g))

theorem curryChecked : Every .empty (curryTerm 0 0) (curryType 0 0) :=
  validate (by unfold accepts; decide +kernel)

def curried := Expr.two .app (curryTerm 0 0) (pairRuleProof 0).read
def curriedType (i : Nat) := span i all fun p q t l r g =>
  arr (response i p q t l r g) (extend i p q t l r g)

theorem curriedChecked : Every .empty curried (curriedType 0 0) :=
  curryChecked.app pairRuleChecked

end RSTT.FlatParameters.Derivation.Disjunction
