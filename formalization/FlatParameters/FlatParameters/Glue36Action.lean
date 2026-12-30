import FlatParameters.Glue36Dispatch

/-! At each input edge the two comparisons use the same shift, so the marking is preserved by the actual split gluing map. -/
namespace RSTT.FlatParameters.Derivation.Glue36
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (rows arrow product familyMap)
open GluingHorn (mapTo)
open Promotion.DiagramTest (P)
set_option maxRecDepth 32000
set_option maxHeartbeats 2300000
set_option pp.maxSteps 1200

namespace Closing
open Transport35.Product
open Motion (atStage)
def full := move (sub atStage (Open.full 3))
def exactPairs := move (sub atStage (pairwise Open.x Open.a Open.w 3))
def antecedents :=
  condition.wk 0 |>.fn ((move (Motion.agreement 5)).fn ((move title).fn
    ((move (shiftLaw X A W 5)).fn ((move (replaceLaw X A W 5)).fn test))))
def rowProof (n : Nat) := Expr.two .app
  (evaluate (evaluate (combine n) (.var 0) (move Motion.zero))
    (move (throughAt n)) (move (Motion.term n true))) (move (Motion.replaceOp n))
def toMap (n : Nat) := move (sub atStage (Open.pairwiseOp n))
def finalOp (n : Nat) := Expr.two .app (toMap n) (rowProof n)

variable (Γ : Env) (n : Nat) (hn : n = 0 ∨ n = 1)
include hn
theorem inputTyped : Judges (stageWith Γ n) (combine n) antecedents :=
  combineTyped Γ n hn

theorem rowTyped : Judges (stageWith Γ n) (rowProof n) test := by
  have h := (inputTyped Γ n hn).applyFn (Judges.here (a:=condition))
  have i := h.applyFn (wk Γ n (Motion.zeroTyped Γ n hn))
  have j := i.applyFn (wk Γ n (throughTyped Γ n hn))
  have l := j.applyFn (wk Γ n (Motion.shiftTyped Γ n hn))
  exact l.applyFn (wk Γ n (Motion.replaceTyped Γ n hn))

theorem pairTyped : Judges (stageWith Γ n) (rowProof n) exactPairs := by
  have q := carry Γ n hn (Open.ShiftTest.pairsSort .empty n)
  exact (rowTyped Γ n hn).conv q
    (convWk (convWk (Open.Components.pairBeta.subst atStage)))

theorem toMapTyped : Judges (stageWith Γ n) (toMap n) (exactPairs.fn full) := by
  have t := carry Γ n hn (Open.pairwiseTyped .empty n hn)
  have e : arr (pairwise Open.x Open.a Open.w) Open.full 3 =
      (pairwise Open.x Open.a Open.w 3).fn (Open.full 3) := by decide +kernel
  rw [show arr (pairwise Open.x Open.a Open.w)
      (GlueLift.markMap I P Open.base Open.a (bundle Open.x Open.a Open.w)
        (glue Open.x Open.a Open.w)) 3 = _ from e, sub_fn] at t
  unfold move at t
  rw [wk_fn,wk_fn] at t
  exact t

theorem finalTyped : Judges (stageWith Γ n) (finalOp n) full :=
  (toMapTyped Γ n hn).applyFn (pairTyped Γ n hn)
end Closing

end RSTT.FlatParameters.Derivation.Glue36
