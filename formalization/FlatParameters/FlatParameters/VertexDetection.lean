import FlatParameters.VertexOrder
import FlatParameters.VertexStatement

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def detect := Expr.two .app (evaluate (evaluate (evaluate (evaluate fourOp (I 0) (lo 0))
  (hi 0) (meet 0)) (.basic .intervalSet) (same 0)) (low 0) (.basic .leTop)) (uniq 0)
theorem rawTyped (Γ : Env) : Judges Γ detect (rawDetection 0) := by
  have h := (((fourTyped Γ).app (.basic .interval)).app (.basic .lo)).app (.basic .hi)
  have v := ((h.app (.basic .meet)).app (.basic .intervalSet)).app (.basic .leSelf)
  exact ((v.app (.basic .botLe)).app (.basic .leTop)).app (.basic .orderUnique)
theorem detectTyped (Γ : Env) : Judges Γ detect (detection 0) :=
  (rawTyped Γ).conv (detectionTyped Γ) innerBeta

end RSTT.FlatParameters.Derivation.Promotion.Vertices
