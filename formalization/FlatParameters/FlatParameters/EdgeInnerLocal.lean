import FlatParameters.EdgeInnerPoint

/-! On the union of faces, the marked family is local for the right face. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Inner
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (orth rows slice)
open MarkDistribution (mark)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000


open Promotion.DiagramTest (eqvProp)
def localRule := all (U 0) fun r => all (U 0) fun q => all (U 0) fun a => all a fun x =>
  arr (mere r) (arr (mere q) (arr (either r q) (TT.localAt r (mark q a x))))

def localBody := lam trueRule fun inc => lam trivialRule fun erase => lam contractRule fun pin =>
  lam eqvProp fun prop => lam (Disjunction.result 0) fun recursor =>
  lam (U 0) fun r => lam (U 0) fun q => lam (U 0) fun a => lam a fun x =>
  lam (mere r) fun u => lam (mere q) fun v =>
    let t := mark q a x
    let m := three prop t (arr r t) (lam t (const r))
    let l := three inc r t u
    let s := lam q fun y => three erase r t (five pin q a x v y)
    two (five recursor r q (TT.localAt r t) l s) (const r m) (const q m)
def localArgs := arr trueRule (arr trivialRule (arr contractRule
  (arr eqvProp (arr (Disjunction.result 0) localRule))))
theorem localChecked : Every .empty (localBody 0) (localArgs 0) :=
  validate (by unfold accepts; decide +kernel)
def localOp := Expr.two .app (evaluate (evaluate (localBody 0) trueOp trivialOp)
  contractionOp Promotion.DiagramTest.proof) (Disjunction.choice 0)
theorem localTyped (Γ : Env) : Judges Γ localOp (localRule 0) := by
  have k : Judges Γ (localBody 0) (localArgs 0) := localChecked.closed 0 Γ
  have j := (k.app (trueTyped Γ)).app (trivialTyped Γ)
  exact ((j.app (contractionReady.closed 0 Γ)).app (Promotion.DiagramTest.proofTyped Γ)).app
    (Disjunction.choiceTyped Γ 0)

end RSTT.FlatParameters.Derivation.EdgeComposition.Inner
