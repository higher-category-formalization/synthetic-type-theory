import FlatParameters.EdgeCriteria
import FlatParameters.PromotionTheorem

/-! A bottom local edge makes locality of the right and long edges equivalent. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Promotion.DiagramTest (P)
open Promotion.Squares (parameter completeness innerness choices)
def statement (d : Form) := all (rows TT.simplex d) fun t =>
  arr (onEdge I TT.edge01 P d t) (conclusion d t)
def problem (x a : Form) := all (arr TT.simplex x) fun f =>
  statement (lam TT.simplex fun z => app a (app f z))
def closeRule (n : Nat) (t : Expr) := Expr.bind .pi (.univ n)
  (.bind .pi Promotion.Squares.parameter (.bind .pi completeness (.bind .pi innerness (.bind .pi choices t))))
def rule (n : Nat) := closeRule n (problem Promotion.Squares.X Promotion.Squares.A 5)

end RSTT.FlatParameters.Derivation.EdgeComposition
