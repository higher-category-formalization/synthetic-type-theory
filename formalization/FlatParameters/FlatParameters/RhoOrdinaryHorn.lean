import FlatParameters.RhoOuterEquivalence

/-! The first edge agrees with the given total arrow, by function extensionality and dependent-pair eta. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Outer.Ordinary

open Squares (X A stage)
open Pullback.Standard (displayedTotal forget res forgetEdge target)
open Pullback.Standard.Variables (checkAfter)

def W := free 5
def label := lam horns fst
def labelPath (n : Nat) := all horns fun w =>
  eq (app forgetEdge (app (decomp n) w)) (app label w)
def pathTerm (n : Nat) := Expr.bind .lam (horns 5)
  (.two .app ((Literal.etaAt n).wk 0) (app label W 6))
def left (n : Nat) := app forgetEdge (app (decomp n) W)
def right := app Literal.up (app Literal.down (app label W))
theorem etaBeta (n : Nat) (hn : n = 0 ∨ n = 1) : Conv (right 6) (left n 6) := by
  rcases hn with rfl|rfl <;> exact ((conversion _ _ 90).get (by decide +kernel)).down

variable (Γ : Env) (n : Nat)
theorem labelTyped (h : Judges (stage Γ n) (horns 5) (.univ n)) :
    Judges (stage Γ n) (label 5) (arr horns Family.arrows 5) := by
  have w : Judges ((stage Γ n).bind (horns 5)) (W 6) (horns 6) := .here
  exact .lam h w.fst
theorem firstEdge (hn : n = 0 ∨ n = 1)
    (h : Judges (stage Γ n) (horns 5) (.univ n))
    (f : Judges (stage Γ n) (decomp n 5) (arr horns displayedTotal 5))
    (e : Judges (stage Γ n) (forgetEdge 5) (arr displayedTotal Family.arrows 5))
    (p : Judges (stage Γ n) (Literal.etaAt n) (Literal.identityLaw 5)) :
    Judges (stage Γ n) (pathTerm n) (labelPath n 5) := by
  have w : Judges ((stage Γ n).bind (horns 5)) (W 6) (horns 6) := .here
  have x := ((labelTyped Γ n h).wk (horns 5)).app w
  have y := (e.wk (horns 5)).app ((f.wk (horns 5)).app w)
  have z := Judges.ident ((Family.arrowsTyped Γ n).wk (horns 5)) y x
  exact .lam h (((p.wk (horns 5)).app x).conv z (.two (etaBeta n hn) (.refl _)))

theorem firstEdge0 : Judges (stage Γ 0) (pathTerm 0) (labelPath 0 5) :=
  firstEdge Γ 0 (.inl rfl) (hornsTyped0 Γ) (decomposeTyped0 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 0 (Pullback.Standard.Variables.baseTyped0 Γ)
      (Pullback.Standard.Variables.displayTyped0 Γ) (Pullback.Standard.Variables.sectionTyped0 Γ))
    ((((Actual.leftReady0 (stage Γ 0)).app (.basic .interval)).app
      (Family.xTyped Γ 0)).app (Family.aTyped Γ 0))

theorem firstEdge1 : Judges (stage Γ 1) (pathTerm 1) (labelPath 1 5) :=
  firstEdge Γ 1 (.inr rfl) (hornsTyped1 Γ) (decomposeTyped1 Γ)
    (Pullback.Standard.forgetEdgeTyped Γ 1 (Pullback.Standard.Variables.baseTyped1 Γ)
      (Pullback.Standard.Variables.displayTyped1 Γ) (Pullback.Standard.Variables.sectionTyped1 Γ))
    ((((Actual.leftReady1 (stage Γ 1)).app (.basic .interval)).app
      (Family.xTyped Γ 1)).app (Family.aTyped Γ 1))

end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
