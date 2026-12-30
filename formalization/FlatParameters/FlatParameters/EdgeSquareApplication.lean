import FlatParameters.EdgeLowerSquare

/-! Apply the two implications to the literal bottom test and the square cut by both coordinate projections. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 650000
set_option pp.maxSteps 600

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

open Inner (T)
def cutOn (x : Form) := Total.cut T Total.row height x
def answer (a x : Form) := two Total.marks (cutOn a) (cutOn x)
def result (a x : Form) := arr (orth TT.horn T TT.incl (onShape ShortEdges.actual a))
  (arr (arr (app (Extension.Q a) (botOf x))
    (FixedHorn.cocartAt I lo Promotion.meet low same uniq a (botOf x))) (answer a x))
theorem inputSort (Γ : Env) : Judges (env Γ) applies (.univ 0) :=
  ((FixedHorn.qTyped Γ).wk F).app (Cocart.edgeReady Γ)
theorem cutTyped (Γ : Env) : Judges (env Γ) (cutOn A 2) (arrow T 2) := by
  let Δ := (env Γ).bind Triangle.shape
  have t := Judges.here (Γ:=env Γ) (a:=Triangle.shape)
  have l := (MarkedRows.rowTyped Δ).app t
  have r := (heightTyped Δ).app t
  exact .lam (Triangle.shapeTyped _) ((((aVar Γ).wk Triangle.shape).app l).app r)
theorem cutSection (Γ : Env) : Judges (env Γ) (cutOn X 2) (rows T (cutOn A) 2) := by
  let Δ := (env Γ).bind Triangle.shape
  have t := Judges.here (Γ:=env Γ) (a:=Triangle.shape)
  have l := (MarkedRows.rowTyped Δ).app t
  have r := (heightTyped Δ).app t
  have a : Judges Δ (app (cutOn A) (free 2) 3) (.univ 0) :=
    ((cutTyped Γ).wk Triangle.shape).app t
  have v := (((xVar Γ).wk Triangle.shape).app l).app r
  exact .lam (Triangle.shapeTyped _) (v.conv a (.symm .beta))
theorem answerSort (Γ : Env) : Judges (env Γ) (answer A X 2) (.univ 0) :=
  by
    have v : Judges (env Γ) (Total.marks 2) (Total.test T 2) := by
      rw [show Total.marks 2 = Total.marks 0 from by decide +kernel]
      exact Total.marksTyped (env Γ)
    have r : Judges (env Γ) (app Total.marks (cutOn A) 2) ((rows T (cutOn A) 2).fn (.univ 0)) :=
      v.app (cutTyped Γ)
    exact r.applyFn (cutSection Γ)
theorem answerBeta : Conv (answer A X 2) tested :=
  .trans (.two (.two (.refl _) (.bind (.refl _) (.two (.two (.refl _) .beta) .beta)))
    (.bind (.refl _) (.two (.two (.refl _) .beta) .beta))) (.trans (.two .beta (.refl _)) .beta)
theorem converted (Γ : Env) : Judges (env Γ) step (result A X 2) := by
  have a := (inputSort Γ).fn (Cocart.inputTyped Γ)
  have b := (hornsSort Γ).fn (a.fn (answerSort Γ))
  exact (stepTyped Γ).conv b
    (.bind (.refl _) (convWk (.bind (.bind lowerInput (.refl _)) (convWk answerBeta.symm))))
def squareRule := all (Geometry.domain I) fun a => all (square ShortEdges.actual a) (result a)
def squareOp := Expr.bind .lam B (.bind .lam F step)
theorem bSorted (Γ : Env) : Judges Γ B (.univ 1) :=
  .fn (.basic .interval) (.fn (.basic .interval) (.typeU 0))
theorem fSorted (Γ : Env) : Judges (Γ.bind B) F (.univ 0) := by
  have u : Judges ((Γ.bind B).bind (I 0)) (.var 1) B :=
    (Judges.here (Γ:=Γ) (a:=B)).wk (I 0)
  exact .pi (.basic .interval) (.pi (.basic .interval)
    (((u.wk (I 0)).app (Judges.here.wk _)).app .here))
theorem squareTyped (Γ : Env) : Judges Γ squareOp (squareRule 0) :=
  .lam (bSorted Γ) (.lam (fSorted Γ) (converted Γ))

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
