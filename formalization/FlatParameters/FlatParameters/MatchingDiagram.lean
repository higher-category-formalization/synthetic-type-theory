import FlatParameters.MatchingDiagramRaw

/-! The two degeneracy witnesses determine the same restriction at the origin. -/

namespace RSTT.FlatParameters.Derivation.Matching
open TT TT.Form TT.Induction Disjunction
set_option maxRecDepth 26000
set_option maxHeartbeats 6400000

def atOrderTarget := atOrderWith transportBody
theorem atOrderSort : Every .empty (atOrderTarget 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem orderBeta : Conv (atOrderType 0) (atOrderTarget 0) :=
  ((conversion _ _ 70).get (by decide +kernel)).down
def applyOrder := two liftOrder transportBody atOrder
theorem applyOrderTyped : Every .empty (applyOrder 0) (liftOrderType transportBody 0) :=
  (liftOrderChecked.app transportChecked).app (atOrderChecked.conv atOrderSort orderBeta)

def plug (x y : Expr) : Expr :=
  match x with
  | .bind .pi _ b => Expr.subst 0 y b
  | t => t
def diagramOp := evaluate actualTerm (transportBody 0) (applyOrder 0)
def diagramResult := plug (plug actualType (transportBody 0)) (applyOrder 0)
theorem diagramReady (Γ : Env) : Judges (env Γ) diagramOp diagramResult :=
  ((rawDiagramChecked Γ).app (transportChecked.closed 0 (env Γ))).app
    (applyOrderTyped.closed 0 (env Γ))
theorem diagramBeta : Conv diagramResult (commutes X v w r q) :=
  ((conversion _ _ 80).get (by decide +kernel)).down
theorem diagramTyped (Γ : Env) : Judges (env Γ) diagramOp (commutes X v w r q) :=
  (diagramReady Γ).conv (commutesSort (xTyped Γ) (FixedEdge.codomainTyped Γ)
    (vTyped Γ) (wTyped Γ) (rTyped Γ) (qTyped Γ)) diagramBeta

end RSTT.FlatParameters.Derivation.Matching
