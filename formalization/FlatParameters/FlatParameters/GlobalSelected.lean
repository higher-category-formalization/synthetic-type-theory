import FlatParameters.GlobalBeta

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000
open Squares
variable (Γ : Env)

theorem stepPromoted : Judges (assumptions Γ) stepOp (step 4) := by
  have k : Judges (assumptions Γ) stepOp stepType :=
    .lam (choicesTyped Γ 1) (.lam (planeTyped Γ 1) (overEdgeTyped Γ 1))
  have h : Judges (assumptions Γ) (step 4) (.univ 1) :=
    ((stepTyped Γ).wk completeness).wk innerness
  exact k.conv h betaStep

theorem compareTyped : Judges (assumptions Γ) promote (equivType underlying (G 4)) := by
  have v := (opTyped (assumptions Γ)).app (((Squares.pointTyped Γ 1).wk completeness).wk innerness)
  have s := v.app (((familyTyped Γ 1).wkFn completeness).wkFn innerness)
  have p : Judges (assumptions Γ) promote (equivType (L 4) (G 4)) := s.applyFn (a:=step 4) (b:=equivType (L 4) (G 4)) (stepPromoted Γ)
  have h : Judges (assumptions Γ) (G 4) (.univ 1) := ((gTyped Γ).wk completeness).wk innerness
  exact p.conv (equivTyped (choicesTyped Γ 1) h) (equivCongr betaLocal (.refl _))

def closedComparison := Expr.bind .lam (.univ 1) (.bind .lam parameter
  (.bind .lam completeness (.bind .lam innerness promote)))
def closedStatement := Expr.bind .pi (.univ 1) (.bind .pi parameter
  (.bind .pi completeness (.bind .pi innerness (equivType underlying (G 4)))))
theorem closedComparisonTyped : Judges Γ closedComparison closedStatement :=
  .lam (.typeU 1) (.lam (Judges.fn Judges.here (.typeU 0))
    (.lam (completenessTyped Γ 1) (.lam (innernessTyped Γ 1) (compareTyped Γ))))

end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
