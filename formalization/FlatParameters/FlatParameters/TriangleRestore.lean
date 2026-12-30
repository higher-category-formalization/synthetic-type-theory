import FlatParameters.TriangleSortedSquare

/-! Restore the actual triangle from the sorted square and retain its local predicate. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def squareFamily := directed I meet restrictionAt pulled
def initial := app code squareFamily
def result := app code (directed I meet triangle pulled)
def restoreAt := Expr.two .app device (pulled 6)
def overTriangle := Expr.two .app restoreAt squareProof

def sourceSort := arr I (arr I TT.simplex) 0
def squareVariable := directed I meet (restriction I meet (free 0)) (free 1)

theorem fragment (Γ : Env) :
    Judges ((Γ.bind sourceSort).bind (small 0)) (squareVariable 2) (diagram 0) :=
  ofOld (g:=[small 0, sourceSort]) (TT.checked 95 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)

theorem sortedBeta : Conv (active Y 6) (initial 6) :=
  .two (.refl _) ((conversion _ _ 80).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem initialTyped : Judges (context Γ n) (initial 6) (.univ 0) := by
  let Δ := context Γ n
  have t : Judges Δ (squareFamily 6) (diagram 0) :=
    ((fragment Δ).inst ((pulledTyped Γ n).wk sourceSort)).inst (Triangle.orderingTyped Δ)
  have k : Expr.two .app (code 0) (squareFamily 6) = initial 6 := by decide +kernel
  exact Eq.mp (congrArg (fun z => Judges Δ z (.univ 0)) k) ((codeTyped Δ).app t)

theorem restoreAtTyped : Judges (context Γ n) restoreAt ((initial 6).fn (result 6)) := by
  have h : Expr.subst 0 (pulled 6) (forFamily code D 1) = (initial 6).fn (result 6) :=
    by decide +kernel
  exact Eq.mp (congrArg (Judges (context Γ n) restoreAt) h)
    ((deviceTyped (context Γ n)).app (pulledTyped Γ n))

theorem overTriangleTyped : Judges (context Γ n) overTriangle (result 6) :=
  (restoreAtTyped Γ n).applyFn (b:=result 6)
    ((squareTyped Γ n).conv (initialTyped Γ n) sortedBeta)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
