import FlatParameters.EdgeReady

/-! Composition and right cancellation for every square of sections, at arbitrary base level. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace ViaSquare
open Promotion.Squares (X A Y stage plane planeTyped)
open Inner (T)
set_option pp.maxSteps 650
set_option maxHeartbeats 800000

def outcome := Outer.answer Y (free 6) 7
def result := iTest.fn ((edgeInput.fn edgeOutput).fn outcome)
theorem replaceGoal : sub subst (Outer.result Outer.A Outer.X 2) = result := by decide +kernel
def term := sub subst Outer.step
def compare := evaluate term filler promoted
theorem termTyped (Γ : Env) (n : Nat) : Judges (scene Γ n) term result := by
  have h := (Outer.converted .empty).replace (assigned Γ n)
  rw [replaceGoal] at h
  exact h
theorem compareTyped (Γ : Env) (n : Nat) : Judges (scene Γ n) compare outcome :=
  ((termTyped Γ n).applyFn (fillerTyped Γ n)).applyFn (promotedTyped Γ n)

def squareProof := Expr.bind .lam Promotion.Squares.plane (.bind .lam surface compare)
def squareGoal := Total.overSquares I T Total.row height Total.marks X A 5
theorem squares (Γ : Env) (n : Nat) : Judges (stage Γ n) squareProof squareGoal :=
  .lam (planeTyped Γ n) (.lam (surfaceTyped Γ n) (compareTyped Γ n))
end ViaSquare

def overSquares (n : Nat) := Promotion.Squares.bindInputs n
  (Expr.bind .lam ViaSquare.surface ViaSquare.compare)
def squareStatement (n : Nat) := closeRule n ViaSquare.squareGoal
theorem squaresTyped (Γ : Env) (n : Nat) : Judges Γ (overSquares n) (squareStatement n) :=
  Promotion.Squares.underInputs (.lam (ViaSquare.surfaceTyped Γ n) (ViaSquare.compareTyped Γ n))

end RSTT.FlatParameters.Derivation.EdgeComposition
