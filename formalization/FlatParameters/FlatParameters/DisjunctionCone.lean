import FlatParameters.JoinRecover
import FlatParameters.JoinCenter

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! At every proof of the disjunction we obtain a point, two
families of paths from it, and the triangle on their overlap. -/

def coneChoice (p q : Form) :=
  arr (mere p) (arr (mere q) (arr (either p q) (coneRule p q)))

def joinType := span 0 all fun p q t l r g =>
  arr (rule 0 p q t l r g) (coneChoice p q)

def useCone :=
  lam combineType fun k => lam (abstractType 0) fun e =>
  lam centerType fun c =>
  span 0 lam fun p q t l r g => lam (rule 0 p q t l r g) fun h =>
  lam (mere p) fun hp => lam (mere q) fun hq => lam (either p q) fun w =>
    let f := app (six e p q t l r g) h
    let m := four (six c p q t l r g) f hp hq w
    three (six k p q t l r g) h (fst m) (snd m)

def joinInputs := arr combineType (arr (abstractType 0) (arr centerType joinType))

theorem useConeChecked : Every .empty (useCone 0) (joinInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def prepare := evaluate (useCone 0) (combined 0) abstractProof
def preparedInputs := arr centerType joinType
theorem preparedConeChecked : Every .empty prepare (preparedInputs 0) :=
  (useConeChecked.app combinedChecked).app abstractTyped

def joined := Expr.two .app (shift 0 prepare) centerOp
theorem joinedTyped (Γ : Env) : Judges Γ joined (joinType 0) := by
  have t : Judges Γ (shift 0 prepare) (preparedInputs 0) := preparedConeChecked.closed 0 Γ
  exact t.app (centerOpTyped Γ)

def atJoin :=
  lam joinType fun k =>
  lam (pushout 0) fun s => lam (U 0) fun p => lam (U 0) fun q =>
    let f := Push.applied s (Form.prod p q) p q (first p q) (second p q)
    app (six k p q (join p q) (Disjunction.inl p q) (Disjunction.inr p q) (fst f)) (snd f)

def logical := all (U 0) fun p => all (U 0) (coneChoice p)
def logicalInputs := arr joinType (arr (pushout 0) logical)

theorem atJoinChecked : Every .empty (atJoin 0) (logicalInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def operation := evaluate (atJoin 0) joined (.basic (.pushElim 0))

theorem operationTyped (Γ : Env) : Judges Γ operation (logical 0) := by
  have h : Judges Γ (atJoin 0) (logicalInputs 0) := atJoinChecked.closed 0 Γ
  exact (h.app (joinedTyped Γ)).app (.basic (.pushElim 0))

end RSTT.FlatParameters.Derivation.Seam
