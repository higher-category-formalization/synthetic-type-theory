import FlatParameters.EdgeCocartConversion
import FlatParameters.EdgeFixed

/-! Pass from the fixed outer horn to the actual pointed diagonal map. -/
namespace RSTT.FlatParameters.Derivation.EdgeComposition.Outer
open TT TT.Form TT.Induction Disjunction
open Promotion
open Promotion.Geometry (edges)
open ShortEdges (Frame actual)
set_option maxRecDepth 34000
set_option maxHeartbeats 5600000
set_option pp.maxSteps 3000

theorem cocartTyped (Γ : Env) : Judges (env Γ) cocartOp (boundary.fn (invertible D W p)) :=
  (cocartAtRule Γ).conv
    ((Cocart.inputTyped Γ).fn (invertibleTyped (dTyped Γ) (wSort Γ) (pTyped Γ)))
    Cocart.resultBeta

end RSTT.FlatParameters.Derivation.EdgeComposition.Outer
