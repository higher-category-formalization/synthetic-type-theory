import FlatParameters.EdgeCocart
import FlatParameters.EdgePath

/-! Transfer invertibility from the fixed bottom path to its pointwise form. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition
open TT TT.Form TT.Induction Disjunction
open MarkDistribution (mark)
open RelativeGluing (arrow rows slice orth atMaps ortho)
set_option maxRecDepth 28000
set_option maxHeartbeats 7600000

namespace Outer
open ShortEdges (Frame applyFrame)
open Promotion

def sideOp := Matching.withAF (Matching.inFrame tagOp)
def originOp := Matching.withAF (Matching.inFrame pointOp)
theorem sideTyped (Γ : Env) : Judges (env Γ) sideOp (invertible D H u) := by
  have k := tagTyped (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (l.app (aVar Γ)).app (xVar Γ)
theorem originTyped (Γ : Env) : Judges (env Γ) originOp (invertible Z W w) := by
  have k := pointTyped (env Γ)
  have l := (((((((k.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)).app
    (.basic .meet)).app (.basic .intervalSet)).app (.basic .botLe)).app (.basic .leTop)).app
    (.basic .orderUnique)
  exact (l.app (aVar Γ)).app (xVar Γ)
theorem initialSort (Γ : Env) : Judges (env Γ) commutes (.univ 0) :=
  .pi (dTyped Γ) (.ident ((wSort Γ).wk D)
    (((qTyped Γ).wkFn D).applyFn (((uTyped Γ).wkFn D).applyFn .here))
    (((pTyped Γ).wkFn D).applyFn .here))
theorem initialTyped (Γ : Env) : Judges (env Γ) initialOp commutes :=
  (initialReady Γ).conv (initialSort Γ) initialBeta
def middle := invertible H W q
def closedBottom := invertible D W p
def startOp := Expr.two .app (evaluate (evaluate (evaluate Limits.cancelOp D H) W u) q p) sideOp
theorem startTyped (Γ : Env) :
    Judges (env Γ) startOp (closedBottom.fn (commutes.fn middle)) := by
  have s := (((Matching.preTyped (env Γ)).app (dTyped Γ)).app (hSort Γ)).app (wSort Γ)
  exact (((s.app (uTyped Γ)).app (qTyped Γ)).app (pTyped Γ)).app (sideTyped Γ)
def transferOp := Expr.bind .lam boundary
  (Expr.two .app (Expr.two .app (startOp.wk 0) (Expr.two .app (cocartOp.wk 0) (.var 0)))
    (initialOp.wk 0))
theorem transferTyped (Γ : Env) : Judges (env Γ) transferOp (boundary.fn middle) := by
  have r := ((cocartTyped Γ).wkFn boundary).applyFn .here
  have h := ((startTyped Γ).wkFn boundary).applyFn r
  rw [wk_fn] at h
  exact .lam (Cocart.inputTyped Γ) (h.applyFn ((initialTyped Γ).wk boundary))

end Outer

end RSTT.FlatParameters.Derivation.EdgeComposition
