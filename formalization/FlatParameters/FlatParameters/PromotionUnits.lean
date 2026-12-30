import FlatParameters.PromotionConstants

namespace RSTT.FlatParameters.Derivation.Promotion.Computation
open TT TT.Form TT.Induction Disjunction Horn Geometry Corners.Trace
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def computation (i : Form) :=
  all (atDiag D i) fun x => all I fun r =>
    eq (app (fst (three H i (constLine I i) x)) r) x
def constantLift := evaluate (evaluate Stationary.onLifts (fiberAt 5)
  (.two .app (.var 2) (.var 0))) (.two .app (.var 1) (.var 0)) (chosen 5)

theorem constantLiftTyped (Γ : Env) :
    Judges ((data Γ).bind (I 0)) constantLift (computation index 5) := by
  have f := ((Judges.here (Γ:=Input.stage Γ) (a:=segments)).wk complete).wk (I 0)
  have g := (Judges.here (Γ:=(Input.stage Γ).bind segments) (a:=complete)).wk (I 0)
  have p := (Stationary.ruleTyped ((data Γ).bind (I 0))).app (fiberTyped Γ)
  exact ((p.app (f.app .here)).app (g.app .here)).app (chosenTyped Γ)

def atBase := Expr.two .app (.bind .lam (I 0) constantLift) (lo 0)
theorem baseBeta : Conv (computation lo 4) (Rows.C 4) :=
  ((conversion _ _ 45).get (by decide +kernel)).down
theorem atBaseTyped (Γ : Env) : Judges (data Γ) atBase (Rows.C 4) := by
  have v : Judges (data Γ) atBase (computation lo 4) :=
    (Judges.lam (.basic .interval) (constantLiftTyped Γ)).app (.basic .lo)
  have t := ((Rows.constantTyped Γ).wk segments).wk complete
  exact v.conv t baseBeta

def atTop := Expr.bind .lam (I 0) (.bind .lam (fiberAt 5)
  (evaluate (constantLift.wk 0) (.var 0) (hi 0)))
def endpoint := all I fun i => all (atDiag D i) fun x =>
  eq (app (fst (three H i (constLine I i) x)) hi) x
theorem endpointBeta : Conv (endpoint 4) (literalUnit D H 4) :=
  ((conversion _ _ 50).get (by decide +kernel)).down
theorem atTopTyped (Γ : Env) : Judges (data Γ) atTop (literalUnit D H 4) := by
  have v := (constantLiftTyped Γ).wk (fiberAt 5)
  have z : Judges (data Γ) atTop (endpoint 4) :=
    .lam (.basic .interval) (.lam (fiberTyped Γ) ((v.app .here).app (.basic .hi)))
  have t := ((Input.unitTyped Γ).wk segments).wk complete
  exact z.conv t endpointBeta

end RSTT.FlatParameters.Derivation.Promotion.Computation
