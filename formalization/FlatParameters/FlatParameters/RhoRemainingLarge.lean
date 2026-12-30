import FlatParameters.RhoFirstLarge

/-! Compare the triangle and its displayed boundary for the larger base. -/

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

theorem pointType1 : Conv
    (Fields.tag (Fields.head (Fields.left (Fields.head (rightValue 1)))))
    (Fields.tag (Fields.head (Fields.left (Fields.head (rightResult 1))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem projectedTriangle1 : Conv
    (Fields.left (Fields.head (Fields.left (Fields.head (rightValue 1)))))
    (Fields.left (Fields.head (Fields.left (Fields.head (rightResult 1))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem hornFiberType1 : Conv
    (Fields.tag (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 1)))))))
    (Fields.tag (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 1))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem projectionPath1 : Conv
    (Fields.right (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 1)))))))
    (Fields.right (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 1))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem displayedHornValue1 : Conv
    (Fields.left (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 1)))))))
    (Fields.left (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 1))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
