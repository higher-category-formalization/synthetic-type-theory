import FlatParameters.TriangleActivation
import FlatParameters.PromotionTheorem

/-! The sorted triangle test on the restriction of any square in the base. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

open Squares (Y context)
theorem feedFn (Γ : Env) : Judges (Γ.bind Input.d) pass ((input 1).fn (originalAt 1)) :=
  Eq.mp (congrArg (Judges (Γ.bind Input.d) pass)
    (show arr input originalAt 1 = (input 1).fn (originalAt 1) by decide +kernel)) (feedTyped Γ)

theorem byApplication {Γ : Env} {a b c d p w f : Expr}
    (h : Judges (Γ.bind a) p (b.fn c)) (z : Judges (Γ.bind a) d (.univ 0))
    (q : Conv c d) (x : Judges Γ w a) (y : Judges Γ f (Expr.subst 0 w b)) :
    Judges Γ (.two .app (Expr.subst 0 w p) f) (Expr.subst 0 w d) := by
  have k := h.inst x
  rw [← sub_replace (Expr.fn _ _), sub_fn, sub_replace, sub_replace] at k
  have v : Conv (Expr.subst 0 w c) (Expr.subst 0 w d) := by
    rw [← sub_replace, ← sub_replace]
    exact q.subst (replaceAt 0 w)
  exact (k.applyFn y).conv (z.inst x) v

theorem familyTyped (Γ : Env) : Judges (Γ.bind Input.d) (active D 1) (.univ 0) := by
  have p := (codeTyped (Γ.bind Input.d)).app (restrictionTyped Γ)
  have h : Expr.two .app (code 0) (restricted D 1) = active D 1 := by decide +kernel
  exact Eq.mp (congrArg (fun x => Judges (Γ.bind Input.d) x (.univ 0)) h) p

def fixedSquare := Expr.two .app (Expr.subst 0 (Y 6) pass) Squares.overEdge

theorem fixedSquareTyped (Γ : Env) (n : Nat) :
    Judges (context Γ n) fixedSquare (active Y 6) := by
  have h : FixedHorn.allFixed Y 6 = Expr.subst 0 (Y 6) (input 1) := by decide +kernel
  have k : Expr.subst 0 (Y 6) (active D 1) = active Y 6 := by decide +kernel
  have s := Eq.mp (congrArg (Judges (context Γ n) Squares.overEdge) h) (Squares.overEdgeTyped Γ n)
  have v := byApplication (feedFn _) (familyTyped _) activeBeta (Squares.yTyped Γ n) s
  exact Eq.mp (congrArg (Judges (context Γ n) fixedSquare) k) v

end RSTT.FlatParameters.Derivation.Promotion.Triangular
