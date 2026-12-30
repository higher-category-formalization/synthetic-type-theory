import FlatParameters.RhoSquareTyped

/-! Apply the comparison to the fixed-arrow theorem for the displayed presentation. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

namespace Seam

open Squares (X A stage)
open Pullback.Standard (frame res)
open Literal (H Δ)

namespace Reinsert
open Pullback.Standard (displayed displayedTotal forget forgetEdge)

namespace Square
open Family (arrows)

namespace Slots
open Transpose (add)
open Pullback.Standard.Use (commute)
open Pullback.Standard.Variables (checkAfter)

theorem previousTyped0 (Γ : Env) :
    Judges (stage Γ 0) (Pullback.Standard.action 0) (Pullback.Standard.result 0) := by
  have u : SubOK (Pullback.Standard.Use.context 0).env (stage Γ 0)
      (Pullback.Standard.Use.instanceAt 0) := Pullback.Standard.Use.assignment Γ 0 (.inl rfl)
    (Pullback.postReady0 _) (Pullback.Standard.space0 Γ) (Pullback.Standard.map0 Γ)
    (Pullback.Standard.arrow0 Γ) (Literal.compatible0 Γ) (Pullback.Standard.preserves0 Γ)
    (Pullback.Standard.comparison0 Γ)
    (Literal.applyRestriction Γ 0 (.inl rfl) (Actual.beforeReady0 _) (Literal.compatible0 Γ)
      (Literal.claimTyped0 Γ) (Family.applyRule Γ 0 (Family.rule0 _)))
  have q := checkAfter (u:=Pullback.Standard.Use.applied 15) (t:=Pullback.Standard.Use.statement 0 15)
    (Pullback.Standard.Use.context 0) u (by decide +kernel)
  refine Literal.castType q ?_
  decide +kernel

theorem previousTyped1 (Γ : Env) :
    Judges (stage Γ 1) (Pullback.Standard.action 1) (Pullback.Standard.result 1) := by
  have u : SubOK (Pullback.Standard.Use.context 1).env (stage Γ 1)
      (Pullback.Standard.Use.instanceAt 1) := Pullback.Standard.Use.assignment Γ 1 (.inr rfl)
    (Pullback.postReady1 _) (Pullback.Standard.space1 Γ) (Pullback.Standard.map1 Γ)
    (Pullback.Standard.arrow1 Γ) (Literal.compatible1 Γ) (Pullback.Standard.preserves1 Γ)
    (Pullback.Standard.comparison1 Γ)
    (Literal.applyRestriction Γ 1 (.inr rfl) (Actual.beforeReady1 _) (Literal.compatible1 Γ)
      (Literal.claimTyped1 Γ) (Family.applyRule Γ 1 (Family.rule1 _)))
  have q := checkAfter (u:=Pullback.Standard.Use.applied 15) (t:=Pullback.Standard.Use.statement 1 15)
    (Pullback.Standard.Use.context 1) u (by decide +kernel)
  refine Literal.castType q ?_
  decide +kernel

def enlarged (n : Nat) :=
  add (add (add (args n) (fixedTerm n)) (Pullback.Standard.action n)) (triangleLaw n)
theorem final0 (Γ : Env) : SubOK (extendContext 0).env (stage Γ 0) (enlarged 0) := by
  unfold extendContext enlarged
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (triangleTyped0 Γ) ?_
    decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (previousTyped0 Γ) ?_
    decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (fixedTyped0 Γ) ?_
    decide +kernel)
  exact assign0 Γ
theorem final1 (Γ : Env) : SubOK (extendContext 1).env (stage Γ 1) (enlarged 1) := by
  unfold extendContext enlarged
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (triangleTyped1 Γ) ?_
    decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (previousTyped1 Γ) ?_
    decide +kernel)
  refine @Transpose.extend _ _ _ _ .plain _ ?_ (by
    refine Literal.castType (fixedTyped1 Γ) ?_
    decide +kernel)
  exact assign1 Γ
end Slots
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
