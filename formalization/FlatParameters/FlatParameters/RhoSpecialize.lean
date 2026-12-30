import FlatParameters.RhoMap

/-! Equivalence on every displayed horn over its base triangle. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Rho
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

namespace Pullback
namespace Standard
open Squares (A X stage)
open Family (whole arrows boundary)

variable (Γ : Env) (n : Nat)
theorem onOneTriangle (hn : n = 0 ∨ n = 1)
    (u : Judges (stage Γ n) (oneBoundary n) (stepType n 0))
    (t : Judges (stage Γ n) (turnOp n 0) (turnType n Triangular.compareTerm 0)) :
    Judges (stage Γ n) (specialized n) (caseLaw n 5) := by
  have h := ((u.app (.basic .interval)).app (.basic .lo)).app (.basic .meet)
  have v := ((h.app (.basic .botLe)).app (.basic .leSelf)).app (.basic .orderUnique)
  have z := (v.app (Triangular.compareChecked.closed 0 _)).app t
  refine Literal.castType ((z.app (Family.xTyped Γ n)).app (Family.aTyped Γ n)) ?_
  rcases hn with rfl|rfl <;> decide +kernel

theorem evaluated0 : Judges (stage Γ 0) (outBase 5) (arr Family.triangles (U 0) 5) :=
  outTyped Γ 0 (Variables.resTyped0 Γ) (Variables.displayTyped0 Γ)
theorem changeTyped0 : Judges (stage Γ 0) (correspondence 0 5) (matchingType 5) :=
  (Variables.mapTyped0 Γ).conv (mappingTyped Γ 0 (evaluated0 Γ)) mapBeta
theorem equivalent0 : Judges (stage Γ 0) (specialized 0) (aligned 0 5) :=
  (onOneTriangle Γ 0 (.inl rfl) (stepReady0 _) (turnReady0.closed 0 _)).conv
    (alignedTyped Γ 0 (evaluated0 Γ) (changeTyped0 Γ)) (stepBeta 0)

theorem evaluated1 : Judges (stage Γ 1) (outBase 5) (arr Family.triangles (U 0) 5) :=
  outTyped Γ 1 (Variables.resTyped1 Γ) (Variables.displayTyped1 Γ)
theorem changeTyped1 : Judges (stage Γ 1) (correspondence 1 5) (matchingType 5) :=
  (Variables.mapTyped1 Γ).conv (mappingTyped Γ 1 (evaluated1 Γ)) mapBeta
theorem equivalent1 : Judges (stage Γ 1) (specialized 1) (aligned 1 5) :=
  (onOneTriangle Γ 1 (.inr rfl) (stepReady1 _) (turnReady1.closed 0 _)).conv
    (alignedTyped Γ 1 (evaluated1 Γ) (changeTyped1 Γ)) (stepBeta 1)
end Standard

end Pullback
end RSTT.FlatParameters.Derivation.Promotion.Rho
