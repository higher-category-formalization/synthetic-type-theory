import FlatParameters.EdgeProblem

/-! Local cocartesian edges compose and cancel on the right. The only family hypotheses are pointwise Rezk, innerness and coherent choices. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

open Promotion.Squares (X A stage)
set_option maxHeartbeats 450000
set_option pp.maxSteps 700

namespace Goal
def pulled (n : Nat) := evaluate (Total.step n) (X 5) (A 5)
def pulledType := ViaSquare.squareGoal.fn raw
theorem pullType (n : Nat) :
    Matching.plug (Matching.plug (Total.stepRule n 0) (X 5)) (A 5) = pulledType := by
  change Matching.plug (Matching.plug (Total.stepRule 0 0) (X 5)) (A 5) = pulledType
  decide +kernel
theorem pullTyped {n : Nat} (h : ∀ Δ, Judges Δ (Total.step n) (Total.stepRule n 0))
    (Γ : Env) : Judges (stage Γ n) (pulled n) pulledType := by
  have s := ((h (stage Γ n)).app (baseTyped Γ n)).app (familyTypedAt Γ n)
  rw [← pullType n]
  exact s
def applyAt (n : Nat) := Expr.two .app (pulled n) ViaSquare.squareProof
theorem applied {n : Nat} (h : ∀ Δ, Judges Δ (Total.step n) (Total.stepRule n 0))
    (Γ : Env) : Judges (stage Γ n) (applyAt n) target :=
  ((pullTyped h Γ).applyFn (ViaSquare.squares Γ n)).conv (typed Γ n) beta
end Goal

def composition (n : Nat) := Expr.bind .lam (.univ n)
  (.bind .lam Promotion.Squares.parameter (.bind .lam Promotion.Squares.completeness
    (.bind .lam Promotion.Squares.innerness (.bind .lam Promotion.Squares.choices (Goal.applyAt n)))))
theorem finish {n : Nat} (h : ∀ Δ, Judges Δ (Total.step n) (Total.stepRule n 0))
    (Γ : Env) : Judges Γ (composition n) (rule n) :=
  .lam (.typeU n) (.lam (Judges.fn Judges.here (.typeU 0))
    (.lam (Promotion.Squares.completenessTyped Γ n) (.lam (Promotion.Squares.innernessTyped Γ n)
      (.lam (Promotion.Squares.choicesTyped Γ n) (Goal.applied h Γ)))))
theorem compositionTyped0 (Γ : Env) : Judges Γ (composition 0) (rule 0) :=
  finish (Total.stepTyped Total.restore0 Total.trimmed0) Γ
theorem compositionTyped1 (Γ : Env) : Judges Γ (composition 1) (rule 1) :=
  finish (Total.stepTyped Total.restore1 Total.trimmed1) Γ

end RSTT.FlatParameters.Derivation.EdgeComposition
