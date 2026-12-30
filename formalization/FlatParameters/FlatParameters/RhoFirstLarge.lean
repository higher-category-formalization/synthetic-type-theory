import FlatParameters.RhoRemainingFields

/-! Compare the first-edge path on a large base and assemble all components for a small base. -/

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
theorem compareRight0 : Conv (rightValue 0) (rightResult 0) :=
  Fields.combine (by decide +kernel) (by decide +kernel) edgeFiberType0
    (Fields.combine (by decide +kernel) (by decide +kernel) pointType0 projectedTriangle0
      (Fields.combine (by decide +kernel) (by decide +kernel)
        hornFiberType0 displayedHornValue0 projectionPath0))
    edgePath0

theorem edgeFiberType1 : Conv
    (Fields.tag (Fields.head (rightValue 1)))
    (Fields.tag (Fields.head (rightResult 1))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem edgePath1 : Conv
    (Fields.right (Fields.head (rightValue 1)))
    (Fields.right (Fields.head (rightResult 1))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
