import FlatParameters.ArrowProjectionRule

namespace RSTT.FlatParameters.Derivation.ArrowIdentity
open TT TT.Form TT.Induction Disjunction
open RelativeGluing (specialize)
open RelativeGluing (glued)
set_option maxRecDepth 36000
set_option maxHeartbeats 8200000


open RSTT.FlatParameters.Directed (prelude)
def leftOp := Expr.two .app (prelude lowerTerm.read) (.basic .intervalSet)
def rightOp := evaluate (evaluate (prelude upperTerm.read) (hi 0) (.basic .empty))
  (.basic .apart) (.basic (.emptyElim 0))
def compareOp := evaluate (Expr.two .app (evaluate tuned (I 0) (lo 0)) (hi 0)) leftOp rightOp

theorem leftTyped (Γ : Env) : Judges Γ leftOp (lower lo 0) := by
  have q := (lowerTermChecked.closed 0 Γ).app (functionExtensionality Γ 0)
  have p := ((q.app (qinv Γ 0)).app (.basic .interval)).app (.basic .lo)
  exact p.app (.basic .intervalSet)
theorem rightTyped (Γ : Env) : Judges Γ rightOp (upper lo hi 0) := by
  have q := (upperTermChecked.closed 0 Γ).app (functionExtensionality Γ 0)
  have p := ((q.app (qinv Γ 0)).app (.basic .interval)).app (.basic .lo)
  have k := (p.app (.basic .hi)).app (.basic .empty)
  exact (k.app (.basic .apart)).app (.basic (.emptyElim 0))

theorem compareTyped (Γ : Env) : Judges Γ compareOp (decoded lo hi 0) := by
  have t := RelativeGluing.specialize tunedChecked Γ
  have k := ((t.app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  exact (k.app (leftTyped Γ)).app (rightTyped Γ)

end RSTT.FlatParameters.Derivation.ArrowIdentity
