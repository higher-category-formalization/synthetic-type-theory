import FlatParameters.RhoRemainingLarge

/-! Complete the two conversion comparisons. -/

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

theorem compareRight1 : Conv (rightValue 1) (rightResult 1) :=
  Fields.combine (by decide +kernel) (by decide +kernel) edgeFiberType1
    (Fields.combine (by decide +kernel) (by decide +kernel) pointType1 projectedTriangle1
      (Fields.combine (by decide +kernel) (by decide +kernel)
        hornFiberType1 displayedHornValue1 projectionPath1))
    edgePath1

theorem compareLeft1 : Conv (leftValue 1) (leftResult 1) :=
  ((Compute.run 230 _ _).get (by decide +kernel)).down
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
