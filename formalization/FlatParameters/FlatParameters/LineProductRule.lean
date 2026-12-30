import FlatParameters.LineDataCodes

namespace RSTT.FlatParameters.Derivation.LineInduction
open TT TT.Form TT.Induction Disjunction
open SectionProduct (column product lifts sends eachColumn transformation mapRow liftAll)
open RelativeGluing (rows arrow familyMap graph)
open GluingHorn (mapTo)
open ProductLine (inputs output endMap acts passage compareRule bridge test)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000

open ProductLine (low lowTyped)
open Promotion.DiagramTest (P pTyped)
open RelativeGluing (specialize rezkCode)
open GluingHorn (segalCode)
open GlueLift (chosenLine compares)
def useTests (v : Expr) :=
  evaluate (evaluate (evaluate v (I 0) (P 0)) Categories.rezk Realization.segalCode)
    Categories.lifts (low 0)
def collect := evaluate (evaluate (useTests (collected 0)) ProductLine.passageOp
  LocalSelection.obligation) ProductLine.comparison SectionProduct.sendAllOp
def rule := Expr.two .app (useTests (.two .app (grouping 0) (group 0))) collect

theorem collectTyped (Γ : Env) :
    Judges Γ collect (partialData I P rezkCode segalCode chosenLine low 0) := by
  have a := ((specialize collectedChecked Γ).app (.basic .interval)).app (pTyped Γ)
  have t := ((a.app (Categories.rezkTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.liftsTyped Γ)
  have b := ((t.app (lowTyped Γ)).app (ProductLine.passageTyped Γ)).app
    (LocalSelection.obligationTyped Γ)
  exact (b.app (ProductLine.comparisonTyped Γ)).app (SectionProduct.sendAllTyped Γ)

theorem ruleDirect (Γ : Env) :
    Judges Γ rule (direct I P rezkCode segalCode chosenLine low 0) := by
  have a := ((specialize (groupingChecked.app groupChecked) Γ).app (.basic .interval)).app (pTyped Γ)
  have t := ((a.app (Categories.rezkTyped Γ)).app (Realization.codeTyped Γ)).app
    (Categories.liftsTyped Γ)
  exact (t.app (lowTyped Γ)).app (collectTyped Γ)

theorem comparing : Conv (close I data 0) (direct I P rezkCode segalCode chosenLine low 0) := by
  iterate 4 apply Conv.bind (.refl _)
  apply Conv.bind
  · apply Conv.bind (.refl _)
    exact .trans (.two (.two .beta (.refl _)) (.refl _)) (.trans (.two .beta (.refl _)) .beta)
  · exact .trans (.two (.two .beta (.refl _)) (.refl _)) (.trans (.two .beta (.refl _)) .beta)

theorem ruleTyped (Γ : Env) : Judges Γ rule (close I data 0) :=
  (ruleDirect Γ).conv (i:=1) (closeTyped (dataTyped Γ)) comparing.symm

end RSTT.FlatParameters.Derivation.LineInduction
