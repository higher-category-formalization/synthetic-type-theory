import FlatParameters.Glue36Sweep
import FlatParameters.Transport35Preserves

/-! The square induction gives a single test on the original family in the context of Lemma 35. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Window
open Transport35 (allLines)
open Transport35.Product
def whole (x a : Form) := Surface.result I lo hi P (product x I) a
def selected (x a : Form) := Surface.lifts I lo P (product x I) a

def test (n : Nat) := Transport35.dataAt n all fun x a =>
  arr (Transport35.Faces.condition I TT.simplex TT.edge01 TT.edge12 TT.diagonal P (product x I) a)
    (whole x a)
def specialized (n : Nat) := evaluate
  (evaluate (evaluate (evaluate (Derivation.shift 0 (Surface.op n)) (I 0) (lo 0)) (hi 0) (.basic .meet))
    (.basic .botLe) (.basic .leTop)) (.basic .leSelf) (P 0)
def ready (n : Nat) := Expr.two .app (evaluate (specialized n) (X 5) (A 5))
  (Transport35.criterion n)
theorem comparison : Conv (allLines X A 5) (selected X A 5) :=
  Conv.bind (.refl _) (.bind (.refl _) (.bind (.refl _) (.bind (.refl _)
    (.symm (.trans (.two .beta (.refl _)) .beta)))))

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem specializedTyped : Judges Γ (specialized n) (test n 0) := by
  have k : Every .empty (Surface.op n) (Surface.rule n 0) := by
    rcases hn with rfl|rfl
    · exact Surface.ready0
    · exact Surface.ready1
  have a := (((k.closed 0 Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have b := ((a.app (.basic .meet)).app (.basic .botLe)).app (.basic .leTop)
  rcases hn with rfl|rfl <;> exact (b.app (.basic .leSelf)).app (Promotion.DiagramTest.pTyped Γ)

theorem readyTyped : Judges (stage Γ n) (ready n) (whole X A 5) := by
  have h := specializedTyped (stage Γ n) n hn
  exact ((h.app (variableX Γ n)).app (variableA Γ n)).app (Transport35.criterionTyped Γ n hn)
theorem selectedSorted : Judges (stage Γ n) (selected X A 5) (.univ n) := by
  refine ofOld ?_ (extendsStage Γ n)
  rcases hn with rfl|rfl <;> exact TT.checked 140 (by decide +kernel)
theorem selectedTyped : Judges (stage Γ n) (W 5) (selected X A 5) :=
  (variableW Γ n).conv (selectedSorted Γ n hn) (.trans linesBeta comparison)
end Window

end RSTT.FlatParameters.Derivation.Glue36
