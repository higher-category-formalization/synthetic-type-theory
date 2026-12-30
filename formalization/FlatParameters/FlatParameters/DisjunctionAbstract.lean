import FlatParameters.DisjunctionLaws

/-! Substitute the two contracting homotopies and the ordinary
join recursor into the transfer construction. -/
namespace RSTT.FlatParameters.Derivation.Disjunction
open TT TT.Form TT.Induction
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def useJoin (i : Nat) :=
  lam (leftPropType i) fun h => lam (rightPropType i) fun k =>
  lam (recursionType i) fun recOp => lam (transferType i) fun u =>
  span i lam fun p q t l r g => lam (extend i p q t l r g) fun e =>
  lam (mere p) fun hp => lam (mere q) fun hq =>
  maps i lam p q fun a f s z =>
    let lp := two (six h p q t l r g) e hp
    let rp := two (six k p q t l r g) e hq
    let v := five (six recOp p q t l r g) e a f s z
    four (two (five u p q t l r) lp rp) a f s v

def viaType (i : Nat) := span i all fun p q t l r g =>
  arr (extend i p q t l r g) (solution i p q)

def useJoinInputs (i : Nat) := arr (leftPropType i) (arr (rightPropType i)
  (arr (recursionType i) (arr (transferType i) (viaType i))))

theorem useJoinChecked : Every .empty (useJoin 0 0) (useJoinInputs 0 0) :=
  validate (by unfold accepts; decide +kernel)

def prepared := three (useJoin 0) fromLeft fromRight recursor
def preparedType (i : Nat) := arr (transferType i) (viaType i)
theorem preparedChecked : Every .empty (prepared 0) (preparedType 0 0) :=
  ((useJoinChecked.app fromLeftChecked).app fromRightChecked).app recursorChecked

def via (i : Nat) := Expr.two .app (shift i (prepared 0)) (transferable i)

theorem viaTyped (Γ : Env) (i : Nat) :
    Judges Γ (via i) (viaType i 0) := by
  have v : Judges Γ (shift i (prepared 0)) (preparedType i 0) := preparedChecked.closed i Γ
  exact v.app (transferableTyped Γ i)

end RSTT.FlatParameters.Derivation.Disjunction
