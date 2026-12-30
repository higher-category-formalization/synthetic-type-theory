import FlatParameters.Glue36Components
import FlatParameters.Glue36Interval

/-! Transfer the endpoint computations to the product context. Both are about the same coherent assignment of lifts. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Closing
open Transport35.Product
open Motion (mapStage atStage)
open GluingHorn.LocalCut (localUnary)
def title := sub atStage (Open.Components.throughTest 3)
def throughAt (n : Nat) := Expr.two .app
  (evaluate (sub atStage Open.through) (R 5) (V 5)) (Motion.term n true)
def condition := Categories.pointSimp (B 6) (A 6)
def stageWith (Γ : Env) (n : Nat) := ((stage Γ n).bind (localUnary 0)).bind condition
def move (e : Expr) := (e.wk 0).wk 0

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
theorem wk {t b : Expr} (h : Judges (stage Γ n) t b) :
    Judges (stageWith Γ n) (move t) (move b) := (h.wk _).wk _

theorem conditionSort :
    Judges ((stage Γ n).bind (localUnary 0)) condition (.univ (max n 0)) :=
  Display.sectionsTyped ((variableB Γ n).wk _) (Categories.simplicialTyped _) ((variableA Γ n).wkFn _)

include hn
theorem carry {t b : Expr} (h : Judges (Open.context .empty n) t b) :
    Judges (stageWith Γ n) (move (sub atStage t)) (move (sub atStage b)) :=
  wk Γ n (mapStage Γ n hn h)

theorem throughTyped : Judges (stage Γ n) (throughAt n) title := by
  have t : Judges (stage Γ n) (sub atStage Open.through)
      ((Categories.pointRezk (B 5) (A 5)).fn ((Triangle.inner (B 5) (A 5)).fn
        ((shiftLaw X A W 5).fn (throughLaw X A W 5)))) :=
    mapStage Γ n hn (Open.throughTyped .empty n)
  have u := (t.applyFn (variableR Γ n)).applyFn (variableV Γ n)
  have d := u.applyFn (Motion.shiftTyped Γ n hn)
  have k : Judges (stage Γ n) title (.univ n) :=
    mapStage Γ n hn (Open.Components.throughSort .empty n)
  exact d.conv k (Open.Components.throughBeta.subst atStage)
end Closing

end RSTT.FlatParameters.Derivation.Glue36
