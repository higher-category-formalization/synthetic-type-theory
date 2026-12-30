import FlatParameters.RhoFrameCodes

/-! The first total edge of a split horn is independent of the choice of code. -/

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

open Context (W P pairContext)
def reassemble (w : Form) := app make w
def labeledPoint (w : Form) := app label w
def first (w : Form) :=
  Action.firstEdge (choices w) (reassemble w) forgetEdge (labeledPoint w)
def constant (n : Nat) := Expr.bind .lam (horns 5)
  (.bind .lam (choices W 6)
    (.two .app (((pathTerm n).wk 0).wk 0) (W 7)))
theorem compare (n : Nat) (hn : n = 0 ∨ n = 1) :
    Conv (app forgetEdge (app (decomp n) W) 7) (app forgetEdge (image W P) 7) := by
  rcases hn with rfl|rfl <;> exact ((conversion _ _ 85).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem constantTyped (hn : n = 0 ∨ n = 1)
    (j : Judges (stage Γ n) (horns 5) (.univ n))
    (l : Judges (Context.source Γ n) (choices W 6) (.univ n))
    (m : Judges (stage Γ n) (make 5) (makeType 5))
    (e : Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal Family.arrows 5))
    (p : Judges (stage Γ n) (pathTerm n) (labelPath n 5)) :
    Judges (stage Γ n) (constant n) (all horns first 5) := by
  have t : Judges (Context.source Γ n) (W 6) (horns 6) := .here
  have z : Judges (pairContext Γ n) (P 7) (choices W 7) := .here
  have w := t.wk (choices W 6)
  have f := (((m.wk (horns 5)).wk (choices W 6)).app w).app z
  have x := ((e.wk (horns 5)).wk (choices W 6)).app f
  have y := (((labelTyped Γ n j).wk (horns 5)).wk (choices W 6)).app w
  have u := Judges.ident (((Family.arrowsTyped Γ n).wk (horns 5)).wk (choices W 6)) x y
  have b := ((p.wk (horns 5)).wk (choices W 6)).app w
  exact .lam j (.lam l (b.conv u (.two (compare n hn) (.refl _))))
theorem constantTyped0 : Judges (stage Γ 0) (constant 0) (all horns first 5) :=
  constantTyped Γ 0 (.inl rfl) (hornsTyped0 Γ) (Context.linkTyped0 Γ) (typed0 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.sectionTyped0 Γ))
    (firstEdge0 Γ)
theorem constantTyped1 : Judges (stage Γ 1) (constant 1) (all horns first 5) :=
  constantTyped Γ 1 (.inr rfl) (hornsTyped1 Γ) (Context.linkTyped1 Γ) (typed1 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.sectionTyped1 Γ))
    (firstEdge1 Γ)
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
