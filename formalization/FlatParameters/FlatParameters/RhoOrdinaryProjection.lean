import FlatParameters.RhoOuterProjection

/-! Compute the two vertices of the path over the ordinary projection map. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

open Pullback.Standard (displayed)
open Context (W)

theorem fromImage (n : Nat) :
    Conv (imageLaw n I lo X A 5) (commutes n I lo X A 5) := by
  apply Conv.bind (.refl _)
  apply Conv.two
  · apply Conv.trans .beta
    apply Conv.symm
    apply Conv.trans .beta
    apply Conv.trans (.one .beta)
    exact .trans (.one .beta) .fst
  · exact .trans .beta (.symm .beta)

theorem liftPath (Γ : Env) (n : Nat)
    (h : Judges (stage Γ n) (horns 5) (.univ n))
    (b : Judges (stage Γ n) (Pullback.Standard.base 5) (.univ n))
    (d : Judges (stage Γ n) (displayed 5) ((Pullback.Standard.base 5).fn (.univ 0)))
    (r : Judges (stage Γ n) (toBase 5) (arr horns Pullback.Standard.base 5))
    (f : Judges (stage Γ n) (decomp n 5) (arr horns displayedTotal 5))
    (u : Judges (stage Γ n) (over n) (imageLaw n I lo X A 5)) :
    Judges (stage Γ n) (over n) (commutes n I lo X A 5) := by
  have w : Judges (Context.source Γ n) (W 6) (horns 6) := .here
  have x := ((Display.fstTyped b d).wkFn (horns 5)).applyFn ((f.wk (horns 5)).app w)
  have y := (r.wk (horns 5)).app w
  have t := Judges.pi h (Judges.ident (b.wk (horns 5)) x y)
  simp only [Nat.max_self] at t
  exact u.conv t (fromImage n)
theorem overTyped0 (Γ : Env) : Judges (stage Γ 0) (over 0) (commutes 0 I lo X A 5) := by
  refine liftPath Γ 0 (hornsTyped0 Γ) (Pullback.Standard.Variables.baseTyped0 Γ)
    (Pullback.Standard.Variables.displayTyped0 Γ) (projectionTyped0 Γ) (decomposeTyped0 Γ) ?_
  exact commutesTyped0 Γ
theorem overTyped1 (Γ : Env) : Judges (stage Γ 1) (over 1) (commutes 1 I lo X A 5) := by
  refine liftPath Γ 1 (hornsTyped1 Γ) (Pullback.Standard.Variables.baseTyped1 Γ)
    (Pullback.Standard.Variables.displayTyped1 Γ) (projectionTyped1 Γ) (decomposeTyped1 Γ) ?_
  exact commutesTyped1 Γ
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
