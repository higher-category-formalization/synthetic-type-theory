import FlatParameters.JoinCone

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! Obtain a point and a single contraction of the join on each
witness of P ∨ Q. The contraction is shared by both legs. -/

def centerType := span 0 all fun p q t l r g =>
  arr (extend 0 p q t l r g)
    (arr (mere p) (arr (mere q) (arr (either p q) (Form.prod t (mere t)))))

def centerTerm :=
  lam (leftPropType 0) fun b => lam (rightPropType 0) fun c =>
  lam (result 0) fun d => lam (selfType 0) fun ss =>
  span 0 lam fun p q t l r g => lam (extend 0 p q t l r g) fun f =>
  lam (mere p) fun hp => lam (mere q) fun hq => lam (either p q) fun w =>
    let u := two (six b p q t l r g) f hp
    let v := two (six c p q t l r g) f hq
    let z := three (five d p q t l r) u v w
    let prop := three (five d p q (mere t) u v) (const p (app ss t)) (const q (app ss t)) w
    pair (Form.prod t (mere t)) z prop

def centerArgs := arr (result 0) (arr (selfType 0) centerType)
def centerInputs := arr (leftPropType 0) (arr (rightPropType 0) centerArgs)

theorem centerTermChecked : Every .empty (centerTerm 0) (centerInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def centerProof := two centerTerm Disjunction.fromLeft Disjunction.fromRight
theorem centerProofChecked : Every .empty (centerProof 0) (centerArgs 0) :=
  (centerTermChecked.app fromLeftChecked).app fromRightChecked

def centerOp := evaluate (centerProof 0) (Disjunction.choice 0) Selection.selfProof.read
theorem centerOpTyped (Γ : Env) : Judges Γ centerOp (centerType 0) := by
  have t : Judges Γ (centerProof 0) (centerArgs 0) := centerProofChecked.closed 0 Γ
  have ss : Judges Γ Selection.selfProof.read (selfType 0 0) := Selection.selfTyped.closed 0 Γ
  exact (t.app (Disjunction.choiceTyped Γ 0)).app ss

end RSTT.FlatParameters.Derivation.Seam
