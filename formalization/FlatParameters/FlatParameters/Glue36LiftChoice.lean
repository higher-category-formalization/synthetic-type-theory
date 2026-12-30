import FlatParameters.Glue36Replacement
import FlatParameters.Glue36Base

/-! Specialize the climbing map, its endpoint law, and uniqueness
of marked lifts to the product family. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (product familyMap rows arrow slice)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 34000
set_option maxHeartbeats 6500000
set_option pp.maxSteps 650

def replaceLaw (x a w : Form) := all (arr I x) fun v => all (arr I I) fun k =>
  all (rows I (row x a v k)) fun t =>
    arr (two P (row x a v k) t) (arr (eq (app k lo) lo)
      (Form.sum (rows I (floor x a v lo)) fun y =>
        Form.prod (two P (floor x a v lo) y)
          (eq (pushUp I (lam x (climb x a w)) v k y) t)))

namespace Motion
open Transport35.Product
def rising (x a w : Form) := lam x (climb x a w)
def requirements := Initial.requests I GlueLift.compares X A
def agreement := Initial.normal I lo X A (rising X A W)
def compare := Realization.allLines Realization.inverseData (B 5) (A 5) (R 5) (V 5)
def zero := evaluate (sub atStage Open.baseOp) (R 5) (V 5)

namespace Source
open Open (x a w lower)
def name := Initial.family I lo x a
def condition := Initial.normal I lo x a (rising x a w)
variable (Γ : Env) (n : Nat)
theorem typed : Judges (Open.context Γ n) (rising x a w 3) (name 3) :=
  .lam (Open.xReady Γ n) (Open.climbTyped Γ n)
theorem normal : Judges (Open.context Γ n) (condition 3) (.univ n) := by
  have d := (Open.curveReady Γ n).app (.basic .lo)
  have y := (typed Γ n).wk (x 3)
  have v := (y.app (Open.uReady Γ n)).app (.basic .lo)
  have z : Judges ((Open.point Γ n).bind (lower 4)) (.var 0) (lower 5) := .here
  have r := Judges.ident (d.wk (lower 4)) ((v.wk (lower 4)).app z) z
  have p := Judges.pi (Open.xReady Γ n) (Judges.pi d r)
  simp only [Nat.max_zero] at p
  exact p
end Source

theorem requestBeta : Conv (LocalSelection.compareLines (B 5) (A 5)) (requirements 5) :=
  .bind (.refl _) (.two (.refl _) .beta)
theorem baseBeta : Conv (baseLaw X A W 5) (agreement 5) :=
  .bind (.refl _) (.bind (.refl _) (.two (.two (.two (.symm .beta) (.refl _)) (.refl _)) (.refl _)))
variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem requestSort : Judges (stage Γ n) (requirements 5) (.univ n) := by
  refine ofOld ?_ (extendsStage Γ n)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)
theorem comparisonTyped : Judges (stage Γ n) compare (requirements 5) :=
  (Realization.allLinesTyped (Realization.inverseDataTyped .empty)
    (variableB Γ n) (variableA Γ n) (variableR Γ n) (variableV Γ n)).conv
      (requestSort Γ n hn) requestBeta
theorem risingTyped : Judges (stage Γ n) (rising X A W 5) (Initial.family I lo X A 5) :=
  mapStage Γ n hn (Source.typed .empty n)
theorem agreementSort : Judges (stage Γ n) (agreement 5) (.univ n) :=
  mapStage Γ n hn (Source.normal .empty n)
theorem zeroTyped : Judges (stage Γ n) zero (agreement 5) := by
  have k : Judges (stage Γ n) (sub atStage Open.baseOp)
      ((Categories.pointRezk (B 5) (A 5)).fn ((Triangle.inner (B 5) (A 5)).fn (baseLaw X A W 5))) :=
    mapStage Γ n hn (Open.baseTyped .empty n)
  exact ((k.applyFn (variableR Γ n)).applyFn (variableV Γ n)).conv
    (agreementSort Γ n hn) baseBeta

end Motion
end RSTT.FlatParameters.Derivation.Glue36
