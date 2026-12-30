import FlatParameters.PromotionAllRows

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def prepare := evaluate (evaluate Extension.criterionOp (Y 6) (selected 6))
  (.bind .lam (I 0) rzBot) (.bind .lam (I 0) sgBot)
def conditional := Expr.two .app (evaluate prepare (fill 6) (applyTo (close atBase)))
  (applyTo (close Computation.atTop))

def recovery := Extension.reconstruction Y selected
def conclusion := Extension.allLocal Y

theorem conditionalTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) conditional (arr recovery conclusion 6) := by
  have v := ((Extension.squareRuleTyped (context Γ n)).app (yTyped Γ n)).app (rowsTyped Γ n)
  have t := ((v.app (onRezk Γ n)).app (onSegal Γ n)).app (fillTyped Γ n)
  exact (t.app (baseTyped Γ n)).app (topTyped Γ n)

theorem remaining (Γ : Env) (n : Nat) :
    Judges Γ (bindInputs n conditional) (atSquares n (arr recovery conclusion 6)) :=
  underInputs (conditionalTyped Γ n)

theorem fromRecovery {Γ : Env} {n : Nat} {p : Expr}
    (h : Judges (context Γ n) p (recovery 6)) :
    Judges Γ (bindInputs n (.two .app conditional p)) (atSquares n (conclusion 6)) :=
  underInputs ((conditionalTyped Γ n).applyFn (b:=conclusion 6) h)

end RSTT.FlatParameters.Derivation.Promotion.Squares
