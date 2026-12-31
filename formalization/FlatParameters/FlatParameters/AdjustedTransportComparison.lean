import FlatParameters.AdjustedTransportLeft
import FlatParameters.AdjustedTransportRight

/-! The square comparison, with the chosen endpoint adjustments, has
the exact source and both composites of the pointwise gluing condition. -/
namespace RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
open TT TriangleAssembly
set_option maxRecDepth 35000
set_option maxHeartbeats 5500000

theorem comparison : Conv (target 5)
    (conditionAt (X 5) (A 5) (W 5) (Z 5) (T 5)) := by
  unfold conditionAt requirement atValue GlueSquares.cond
  refine .bind sourceNormal (.two ?_ ?_)
  · simp only [wk_subst,sub,Triangle39.sub_shift,sub_diagonal,sub_over,RelativeGluing.sub_Product]
    exact left
  · simp only [wk_subst,sub,sub_step,sub_H,sub_left,sub_final,sub_over,RelativeGluing.sub_Product]
    exact right

end RSTT.FlatParameters.Derivation.AdjustedTransport.Normal
