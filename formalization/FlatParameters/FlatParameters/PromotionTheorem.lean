import FlatParameters.ProbeVertices
import FlatParameters.PromotionRemaining
import FlatParameters.PromotionReconstruction
import FlatParameters.FixedHorn

namespace RSTT.FlatParameters.Derivation.Promotion.Squares
open TT TT.Form TT.Induction Disjunction Horn Geometry Computation
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

/-! The square instance of LICS Theorem 26. All the inputs to the
interpolation are obtained from the family itself. The last two
statements retain the paths naming the two sides of the boundary
and fixing its first side, respectively. -/

def recover :=
  let p := evaluate (evaluate Interpolation.recovery (Y 6) (selected 6))
    (.bind .lam (I 0) rzBot) (.bind .lam (I 0) sgBot)
  let q := evaluate p (fill 6) (applyTo (close atBase))
  Expr.two .app (evaluate q (applyTo (close Computation.atTop)) atEveryPoint) Testing.applyTests
def promote := Expr.two .app conditional recover
def overEdge := evaluate (FixedHorn.lifted FixedHorn.forth) (Y 6) promote

variable (Γ : Env) (n : Nat)
theorem recoverTyped : Judges (context Γ n) recover (recovery 6) := by
  have v := ((Interpolation.recoverTyped (context Γ n)).app (yTyped Γ n)).app (rowsTyped Γ n)
  have t := ((v.app (onRezk Γ n)).app (onSegal Γ n)).app (fillTyped Γ n)
  have j := (t.app (baseTyped Γ n)).app (topTyped Γ n)
  exact (j.app (atEveryPointTyped Γ n)).app (Testing.applyTestsTyped Γ n)

theorem promoteTyped : Judges (context Γ n) promote (conclusion 6) :=
  (conditionalTyped Γ n).applyFn (b:=conclusion 6) (recoverTyped Γ n)
theorem overEdgeTyped : Judges (context Γ n) overEdge (FixedHorn.allFixed Y 6) :=
  ((FixedHorn.fixedTyped (context Γ n)).app (yTyped Γ n)).app (promoteTyped Γ n)
theorem fibers : Judges Γ (bindInputs n promote) (atSquares n (Extension.allLocal Y 6)) :=
  underInputs (promoteTyped Γ n)
theorem fixedEdge : Judges Γ (bindInputs n overEdge) (atSquares n (FixedHorn.allFixed Y 6)) :=
  underInputs (overEdgeTyped Γ n)

end RSTT.FlatParameters.Derivation.Promotion.Squares
