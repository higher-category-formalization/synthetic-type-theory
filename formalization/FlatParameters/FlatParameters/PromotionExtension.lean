import FlatParameters.PromotionEdge

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 24000
set_option maxHeartbeats 4700000

theorem boundaryBeta : Conv (found 0) (atBoundary 0) := by
  iterate 12 apply Conv.bind (.refl _)
  apply Conv.two
  · exact ((conversion _ _ 45).get (by decide +kernel)).down
  · exact .refl _

theorem atBoundaryReady : Every .empty selectOp (atBoundary 0) :=
  selectReady.conv atBoundaryTyped boundaryBeta

end RSTT.FlatParameters.Derivation.Promotion.Geometry
