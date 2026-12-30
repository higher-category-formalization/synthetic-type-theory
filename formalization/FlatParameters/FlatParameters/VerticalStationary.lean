import FlatParameters.VerticalLaw

/-! Stationarity on the constant target, specialized to the actual tests. -/
namespace RSTT.FlatParameters.Derivation.VerticalTransport
open TT TT.Form TT.Induction Disjunction
open GlueLift (atLines markMap mapType select pullBack)
open RelativeGluing (atEach graph product family glued)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

def stable (i m s r : Form) :=
  all (U 0) fun c => arr (app s c) (arr (app r c) (constantAt i m c))
def segalCode := lam (U 0) TT.segal
def stableType := stable I P segalCode RelativeGluing.rezkCode

def stableScope := (((Scope.empty.bind (.univ 0)).bind (mapType (free 0) 1)).bind
  ((Expr.univ 0).fn (.univ 0))).bind ((Expr.univ 0).fn (.univ 0))
def stableOpen := stable (free 0) (free 1) (free 2) (free 3) 4
theorem stableChecked : Every stableScope.env stableOpen (.univ 1) :=
  MarkedRows.Variables.checkOpen (σ:=stableScope) (by unfold MarkedRows.Variables.valid; decide +kernel)
theorem stableSorted (Γ : Env) : Judges Γ (stableType 0) (.univ 1) := by
  let v := MarkedRows.fourArgs (I 0) (P 0) Realization.segalCode Categories.rezk
  have h : SubOK stableScope.env Γ v := by
    unfold stableScope v MarkedRows.fourArgs
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Categories.rezkTyped Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Realization.codeTyped Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact Promotion.DiagramTest.pTyped Γ)
    refine @Transpose.extend _ _ _ _ .plain _ ?_ (by exact .basic .interval)
    intro i t ρ e
    cases e.1
  exact MarkedRows.fromOpen (σ:=stableScope) h stableChecked

theorem stableTyped (Γ : Env) : Judges Γ Stationary.result (stableType 0) :=
  (Stationary.constantTyped Γ).conv (stableSorted Γ) ((conversion _ _ 70).get (by decide +kernel)).down

end RSTT.FlatParameters.Derivation.VerticalTransport
