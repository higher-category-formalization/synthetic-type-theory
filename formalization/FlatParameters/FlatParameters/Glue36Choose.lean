import FlatParameters.Glue36LiftChoice

/-! Choose a marked section in the initial fiber whose climb is the
given marked section, retaining the path on the whole section. -/

namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

namespace Motion
open Transport35.Product
def delivery (n : Nat) := Transport35.dataAt n all fun x a =>
  all (Initial.family I lo x a) fun h =>
  arr (Window.selected x a)
    (arr (Initial.requests I GlueLift.compares x a)
      (arr (Initial.preserve I lo P x a h) (arr (Initial.normal I lo x a h)
        (Initial.conclusion I lo P x a h))))
def assigned (n : Nat) :=
  Expr.two .app (evaluate (evaluate (Derivation.shift 0 (Initial.term n)) (I 0) (lo 0))
    (P 0) (GlueLift.compares 0)) (LocalSelection.raw Selection.sufficient)
def openChoice (n : Nat) := Expr.two .app (evaluate (assigned n) (X 5) (A 5)) (rising X A W 5)
def replaceOp (n : Nat) := evaluate (evaluate (openChoice n) (W 5) compare) (term n false) zero

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem assignedTyped : Judges Γ (assigned n) (delivery n 0) := by
  have k : Every .empty (Initial.term n) (Initial.result n 0) := by
    rcases hn with rfl|rfl
    · exact Initial.ready0
    · exact Initial.ready1
  have y := ((k.closed 0 Γ).app (.basic .interval)).app (.basic .lo)
  have z := (y.app (Promotion.DiagramTest.pTyped Γ)).app (LocalSelection.obligationTyped Γ)
  rcases hn with rfl|rfl <;> exact z.app (GlueLift.identifyTyped Γ)

def openType :=
  (Window.selected X A 5).fn ((requirements 5).fn
    ((climbLaw X A W 5).fn ((agreement 5).fn (replaceLaw X A W 5))))

theorem openChoiceTyped : Judges (stage Γ n) (openChoice n) openType := by
  have f := assignedTyped (stage Γ n) n hn
  exact ((f.app (variableX Γ n)).app (variableA Γ n)).app (risingTyped Γ n hn)

theorem replaceTyped : Judges (stage Γ n) (replaceOp n) (replaceLaw X A W 5) := by
  have f := (openChoiceTyped Γ n hn).applyFn (Window.selectedTyped Γ n hn)
  have k := f.applyFn (comparisonTyped Γ n hn)
  exact (k.applyFn (climbTyped Γ n hn)).applyFn (zeroTyped Γ n hn)

end Motion
end RSTT.FlatParameters.Derivation.Glue36
