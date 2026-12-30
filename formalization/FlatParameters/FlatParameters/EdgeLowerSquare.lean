import FlatParameters.EdgeDiagonal
import FlatParameters.EdgeTest

/-! From the comparison with the fixed bottom edge, obtain both implications on an arbitrary square of types. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Promotion.DiagramTest (P)
open ShortEdges (Frame)
def botOf (x : Form) := edge ShortEdges.actual x
def applies := app (Extension.Q A) (botOf X) 2
def lower := onEdge I TT.edge01 P triangle traceOf 2
def upper := conclusion triangle traceOf 2
def horns := orth TT.horn TT.simplex TT.incl triangle 2
def tested := Total.given triangle traceOf 2
theorem lowerSort (Γ : Env) : Judges (env Γ) lower (.univ 0) :=
  (Total.lowerTyped .empty).replace (assigned Γ)
theorem upperSort (Γ : Env) : Judges (env Γ) upper (.univ 0) :=
  (targetSort .empty).replace (assigned Γ)
theorem hornsSort (Γ : Env) : Judges (env Γ) horns (.univ 0) :=
  (Inner.premiseSorted .empty).replace (assigned Γ)
theorem lowerBetaA :
    Conv (slice I TT.edge01 (onShape ShortEdges.actual A) 2) (botOf A 2) :=
  .bind (.refl _) (.trans (.two (.refl _) .beta) (.trans .beta
    (.two (.two (.refl _) .fst) (.trans (.one .snd) .fst))))
theorem lowerBetaX :
    Conv (slice I TT.edge01 (onShape ShortEdges.actual X) 2) (botOf X 2) :=
  .bind (.refl _) (.trans (.two (.refl _) .beta) (.trans .beta
    (.two (.two (.refl _) .fst) (.trans (.one .snd) .fst))))
theorem lowerInput : Conv lower applies :=
  .trans (.two (.two (.refl _) lowerBetaA) lowerBetaX) (.two .beta (.refl _))
def application := evaluate criteriaOp (triangle 2) (traceOf 2)
theorem resultTyped (Γ : Env) :
    Judges (env Γ) application (horns.fn (conversionGoal.fn upper)) :=
  ((criteriaTyped (env Γ)).app (triangleTyped Γ)).app (sectionTyped Γ)
def stepType := lower.fn boundary
def step := Expr.bind .lam horns (.bind .lam (stepType.wk 0) (.bind .lam (lower.wk 0 |>.wk 0)
  (Expr.two .app (Expr.two .app (((application.wk 0).wk 0).wk 0) (.var 2))
    (.two .app (((diagonalOp.wk 0).wk 0).wk 0) (.two .app (.var 1) (.var 0))))))
theorem stepTyped (Γ : Env) : Judges (env Γ) step (horns.fn (stepType.fn tested)) := by
  have c := lowerSort Γ
  have r := (c.fn (Cocart.inputTyped Γ)).wk horns
  have s := ((resultTyped Γ).wkFn horns).applyFn .here
  rw [wk_fn] at s
  have y := (s.wkFn (stepType.wk 0)).wkFn ((lower.wk 0).wk 0)
  have m := (((markedTyped Γ).wkFn horns).wkFn (stepType.wk 0)).wkFn ((lower.wk 0).wk 0)
  have z : Judges (((env Γ).bind horns).bind (stepType.wk 0)) (.var 0)
      (((lower.wk 0).wk 0).fn ((boundary.wk 0).wk 0)) := by
    have b := Judges.here (Γ:=(env Γ).bind horns) (a:=stepType.wk 0)
    unfold stepType at b
    rw [wk_fn,wk_fn] at b
    exact b
  have k := (z.wkFn ((lower.wk 0).wk 0)).applyFn .here
  have h := Judges.lam ((c.wk horns).wk (stepType.wk 0)) (y.applyFn (m.applyFn k))
  have e := Judges.lam r h
  apply Judges.lam (hornsSort Γ)
  change Judges _ _ ((stepType.fn (lower.fn upper)).wk 0)
  rw [wk_fn,wk_fn]
  exact e

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
