import FlatParameters.TrianglePlane

/-! Use the local-edge predicate of the square, then specialize its restricted diagram. -/

namespace RSTT.FlatParameters.Derivation.Promotion.Triangular
open TT TT.Form TT.Induction Disjunction Horn Geometry
set_option maxRecDepth 26000
set_option maxHeartbeats 5400000

def pass := evaluate (onTriangles (changeOp 0)) (D 1) (Extension.Q D 1)
theorem feedTyped (Γ : Env) :
    Judges (Γ.bind Input.d) pass (arr input originalAt 1) :=
  ((intervalTyped (Γ.bind Input.d)).app (Judges.here (Γ:=Γ) (a:=Input.d))).app (FixedHorn.qTyped Γ)

end RSTT.FlatParameters.Derivation.Promotion.Triangular
