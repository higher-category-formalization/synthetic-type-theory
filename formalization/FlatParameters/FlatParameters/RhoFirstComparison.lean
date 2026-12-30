import FlatParameters.RhoPairReduction

/-! Recover the original path to the first edge after the displayed restriction. -/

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

namespace Square
open Family (arrows)

theorem edgeFiberType0 : Conv
    (Fields.tag (Fields.head (rightValue 0)))
    (Fields.tag (Fields.head (rightResult 0))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem edgePath0 : Conv
    (Fields.right (Fields.head (rightValue 0)))
    (Fields.right (Fields.head (rightResult 0))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
