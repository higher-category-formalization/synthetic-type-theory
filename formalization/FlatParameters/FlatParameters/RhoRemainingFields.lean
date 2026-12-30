import FlatParameters.RhoFirstComparison

/-! Recover the base triangle and the full horn in the fiber of its restriction. -/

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

theorem pointType0 : Conv
    (Fields.tag (Fields.head (Fields.left (Fields.head (rightValue 0)))))
    (Fields.tag (Fields.head (Fields.left (Fields.head (rightResult 0))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem projectedTriangle0 : Conv
    (Fields.left (Fields.head (Fields.left (Fields.head (rightValue 0)))))
    (Fields.left (Fields.head (Fields.left (Fields.head (rightResult 0))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem hornFiberType0 : Conv
    (Fields.tag (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 0)))))))
    (Fields.tag (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 0))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem projectionPath0 : Conv
    (Fields.right (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 0)))))))
    (Fields.right (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 0))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
theorem displayedHornValue0 : Conv
    (Fields.left (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightValue 0)))))))
    (Fields.left (Fields.head (Fields.right (Fields.head (Fields.left (Fields.head (rightResult 0))))))) :=
  ((Compute.run 210 _ _).get (by decide +kernel)).down
end Square
end Reinsert
end Seam
end Outer.Ordinary
end RSTT.FlatParameters.Derivation.Promotion.Rho
