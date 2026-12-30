import FlatParameters.Glue36BaseStage

/-! Stationarity of the actual chosen lift over a constant vertical line. -/
namespace RSTT.FlatParameters.Derivation.Glue36.Open
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap family glued)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

namespace Boundary
open GluingHorn (mapTo)
def height (j : Bool) := ty (bound j)
def fixed (j : Bool) := const I (bound j)
def onBase (j : Bool) := overLine x y (fixed j)
def fixedCurve (j : Bool) := mapTo I a (onBase j)
def fixedTarget (j : Bool) := const I (height j)
def choice (j : Bool) := app w (onBase j)
def station (j : Bool) :=
  evaluate (evaluate Stationary.onLifts (height j 6) (seg (bound j) 6))
    (complete (bound j) 6) (choice j 6)
def law (j : Bool) := all (height j) fun z => all I fun i =>
  eq (app (fst (app (choice j) z)) i) z

variable (Γ : Env) (n : Nat) (j : Bool)
theorem heightTyped : Judges (fiberAt Γ n) (height j 6) (.univ 0) :=
  (locTyped Γ n).app (endsTyped Γ n j)
theorem choiceTyped : Judges (fiberAt Γ n) (choice j 6) (TT.hasLocal (fixedTarget j) 6) := by
  let Δ := fiberAt Γ n
  have b := (productTyped Γ n).wk (I 6)
  have k : Judges Δ (onBase j 6) (arr I base 6) := by
    have t : Judges Δ (y 6) (x 6) := .here
    have v := ((endsTyped Γ n j).wk (I 6)).wk (I 7)
    cases j <;> exact .lam (.basic .interval) (.pack b (t.wk (I 6))
      ((Judges.lam (Judges.basic .interval) v).app .here))
  have h : Judges (Δ.bind LocalSelection.edge) (TT.hasLocal (free 0) 1) (.univ 0) :=
    ofOld (g:=[LocalSelection.edge]) (TT.checked 95 (by decide +kernel)) (Extends.empty.bind _)
  have t : Judges Δ (fixedTarget j 6) LocalSelection.edge := by
    have u := (heightTyped Γ n j).wk (I 6)
    cases j <;> exact .lam (.basic .interval) u
  have v : Conv (fixedCurve j 6) (fixedTarget j 6) := by
    cases j <;> exact ((conversion _ _ 45).get (by decide +kernel)).down
  have q := (raised Γ n ((wReady Γ n).wk (x 3))).app k
  cases j <;> exact q.conv (h.inst t)
    (convSub (s:=replaceAt 0 _) (t:=replaceAt 0 _)
      (by intro i; cases i with
          | zero => exact v
          | succ i => exact .refl _) (TT.hasLocal (free 0) 1))

theorem stationary : Judges (fiberAt Γ n) (station j) (law j 6) := by
  have t := (Stationary.ruleTyped (fiberAt Γ n)).app (heightTyped Γ n j)
  have s := segalReady Γ n j
  have r := rezkReady Γ n j
  have w := choiceTyped Γ n j
  cases j <;> exact ((t.app s).app r).app w
end Boundary

end RSTT.FlatParameters.Derivation.Glue36.Open
