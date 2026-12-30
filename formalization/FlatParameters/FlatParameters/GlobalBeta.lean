import FlatParameters.GlobalFamily

namespace RSTT.FlatParameters.Derivation.Promotion.DiagramTest
open TT TT.Form TT.Induction Disjunction Horn Geometry Extension
set_option maxRecDepth 32000
set_option maxHeartbeats 9400000

open Squares
def assumptions (Γ : Env) := ((base Γ 1).bind completeness).bind innerness
def underlying := Categories.coherent (X 4) (A 4)
def stepOp := Expr.bind .lam choices (.bind .lam plane overEdge)
def stepType := Expr.bind .pi choices (.bind .pi plane (FixedHorn.allFixed Y 6))
def promote := Expr.two .app (evaluate DiagramTest.op (X 4) (A 4)) stepOp

theorem betaLocal : Conv (L 4) underlying := by
  let e := all (arr I X) fun u => TT.hasLocal (perLine I A u)
  refine Conv.trans (y:=e 4) ?_ ?_
  · iterate 4 apply Conv.bind (.refl _)
    exact .trans (.two .beta (.refl _)) (.trans (.two .beta (.refl _)) .beta)
  · apply Conv.bind (.refl _)
    exact .symm (.trans (.two (.refl _) .beta) .beta)
theorem betaStep : Conv stepType (step 4) := by
  apply Conv.bind betaLocal.symm
  apply Conv.bind (.refl _)
  apply Conv.bind (.refl _)
  apply Conv.bind
  · exact .symm (.two .beta (.refl _))
  · exact .symm (.trans (.two .beta (.refl _)) .beta)


end RSTT.FlatParameters.Derivation.Promotion.DiagramTest
