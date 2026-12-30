import FlatParameters.PromotionAllPoints

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def stationaryRows (d w : Form) := all I fun p => all I fun q =>
  all (two d p q) fun x => all I fun r =>
    eq (app (fst (three w q (constLine I p) x)) r) x
def atEveryPoint := Expr.bind .lam (I 0) (.bind .lam (I 0)
  (evaluate (evaluate Stationary.onLifts (yAt 8) sgPoint) rzPoint (rowData 8)))
theorem atEveryPointTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) atEveryPoint (stationaryRows Y selected 6) := by
  have p := (Stationary.ruleTyped (pairStage Γ n)).app (yAtTyped Γ n)
  have q := ((p.app (sgPointTyped Γ n)).app (rzPointTyped Γ n)).app (selectedAt Γ n)
  exact .lam (.basic .interval) (.lam (.basic .interval) q)
theorem stationaryRowsTyped (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n atEveryPoint) (atSquares n (stationaryRows Y selected 6)) :=
  underInputs (atEveryPointTyped Γ n)

end RSTT.FlatParameters.Derivation.Promotion.Squares
