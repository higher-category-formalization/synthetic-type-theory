import FlatParameters.EdgeComposition

namespace RSTT.FlatParameters.CompositionExamples
open TT Derivation Derivation.EdgeComposition
open Derivation.Promotion.DiagramTest (P)
open Derivation.EdgeComposition.Goal (d t)
set_option maxHeartbeats 540000
set_option maxRecDepth 28000
set_option pp.maxSteps 700

-- The open context contains the family tests, a triangle and a section.
def onTriangle := evaluate (((Goal.applyAt 1).wk 0).wk 0) (.var 1) (.var 0)
def bottom := onEdge TT.Form.I TT.edge01 P d t 7
def right := onEdge TT.Form.I TT.edge12 P d t 7
def diagonal := onEdge TT.Form.I TT.diagonal P d t 7
theorem onTriangleTyped (Γ : Env) :
    Judges (Goal.under Γ 1) onTriangle (bottom.fn (Matching.result right diagonal)) := by
  have h := Goal.applied (Total.stepTyped Total.restore1 Total.trimmed1) Γ
  have m : Judges (Goal.under Γ 1) (.var 1) (Triangle.shape.fn (Promotion.Squares.X 7)) :=
    (Judges.here (Γ:=Promotion.Squares.stage Γ 1) (a:=Goal.face)).wk Goal.fiber
  exact ((((h.wk Goal.face).wk Goal.fiber).app m).app (Judges.here (a:=Goal.fiber)))

-- Both directions use exactly the same bottom edge.
example {Γ : Env} {b r : Expr} (hb : Judges (Goal.under Γ 1) b bottom)
    (hr : Judges (Goal.under Γ 1) r right) :
    Judges (Goal.under Γ 1)
      (.two .app (.one .fst (.two .app onTriangle b)) r) diagonal :=
  (Matching.forward ((onTriangleTyped Γ).applyFn hb)).applyFn hr

example {Γ : Env} {b z : Expr} (hb : Judges (Goal.under Γ 1) b bottom)
    (hz : Judges (Goal.under Γ 1) z diagonal) :
    Judges (Goal.under Γ 1)
      (.two .app (.one .snd (.two .app onTriangle b)) z) right :=
  (Matching.reverse ((onTriangleTyped Γ).applyFn hb)).applyFn hz

example : Judges .empty (composition 0) (rule 0) := compositionTyped0 _
example (n : Nat) : Judges .empty (overSquares n) (squareStatement n) := squaresTyped _ _

end RSTT.FlatParameters.CompositionExamples
