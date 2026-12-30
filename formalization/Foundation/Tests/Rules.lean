import Foundation

open RSTT RSTT.Simplicial

namespace Tests.Rules

-- The dual context lists y ≤ x before z ≤ y. The dual proof must use
-- those hypotheses in reverse order to obtain z ≤ x.
example : Deriv theory (intervalCtx 3)
    [le (.var 1) (.var 0), le (.var 2) (.var 1)] (le (.var 2) (.var 0)) :=
  Dual.deriv (theory.sequent Rule.trans).proof

-- Recover the inference rule from its displayed sequent. Both arguments
-- become x, so the two equal premise formulas are distinguished by slot.
example {n : Nat} {Ξ : CubeCtx sig n} {x : Point sig n} (hx : Typed Ξ x interval) :
    Deriv theory Ξ [le x x, le x x] (.eq x x) := by
  let f : Rule.antisymm.law.Inference theory :=
    Rule.antisymm.law.toInference (T := theory) (theory.sequent Rule.antisymm)
  unfold Law.Inference at f
  refine f (Ξ := Ξ) (Φ := [le x x, le x x]) (σ := fun _ => x) (fun _ => hx) ?_
  intro p i
  cases i with
  | here => exact .hyp .here (leForm hx hx)
  | there i =>
    cases i with
    | here => exact .hyp (.there .here) (leForm hx hx)
    | there i => nomatch i

-- The signature alone supplies zero. Both equations use only Figure 2,
-- so the same proof can be translated into the strict interval theory.
example : Deriv theory (CubeCtx.single .unit) []
    (.eq (.fst (.pair (.var 0) zero)) .unit) :=
  let d : Deriv (Theory.empty sig) (CubeCtx.single .unit) []
      (.eq (.fst (.pair (.var 0) zero)) .unit) :=
    .trans (.betaFst (.var 0) typedZero) (.unit (.var 0))
  d.translate (Theory.Translation.ofEmpty theory)

end Tests.Rules
