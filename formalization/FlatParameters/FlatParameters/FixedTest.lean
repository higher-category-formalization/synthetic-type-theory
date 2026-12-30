import FlatParameters.FixedTypes

namespace RSTT.FlatParameters.Derivation.FixedEdge
open TT TT.Form TT.Induction Disjunction LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def useMap (k : Expr) := Expr.bind .lam edge
  (Expr.two .app (evaluate (evaluate k (LocalSelection.sections 1) (base 1))
    (evaluateAtZero 1) (LocalSelection.triangles 1)) (restriction 1))
def fixedOp := useMap Slice.toFront
def localOp := useMap Slice.ofFront
def first := Expr.bind .pi edge (.bind .pi (LocalSelection.sections 1) (rawLocal.fn rawTest))
def second := Expr.bind .pi edge (.bind .pi (LocalSelection.sections 1) (rawTest.fn rawLocal))

theorem firstTyped (Γ : Env) : Judges Γ fixedOp first := by
  have k := Slice.toFrontTyped (Γ.bind edge)
  have w := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((w.app (trianglesTyped Γ)).app (restrictionTyped Γ))

theorem secondTyped (Γ : Env) : Judges Γ localOp second := by
  have k := Slice.ofFrontTyped (Γ.bind edge)
  have w := ((k.app (sectionsTyped Γ)).app (baseTyped Γ)).app (evalTyped Γ)
  exact .lam (edgeTyped Γ) ((w.app (trianglesTyped Γ)).app (restrictionTyped Γ))

theorem fixedBeta : Conv first (fixedRule 0) :=
  .bind (.refl _) (.bind (.refl _) (.bind edgeBeta (convWk testBeta)))
theorem localBeta : Conv second (localRule 0) :=
  .bind (.refl _) (.bind (.refl _) (.bind testBeta (convWk edgeBeta)))

theorem fixedTyped (Γ : Env) : Judges Γ fixedOp (fixedRule 0) :=
  (firstTyped Γ).conv (.pi (edgeTyped Γ) (.pi (sectionsTyped Γ)
    ((locTyped Γ).fn (testTyped Γ)))) fixedBeta
theorem localTyped (Γ : Env) : Judges Γ localOp (localRule 0) :=
  (secondTyped Γ).conv (.pi (edgeTyped Γ) (.pi (sectionsTyped Γ)
    ((testTyped Γ).fn (locTyped Γ)))) localBeta

end RSTT.FlatParameters.Derivation.FixedEdge
