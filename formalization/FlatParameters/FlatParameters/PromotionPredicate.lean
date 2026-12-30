import FlatParameters.PromotionAssemble

namespace RSTT.FlatParameters.Derivation.Promotion.Geometry
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 23000
set_option maxHeartbeats 4200000

def encode := system lam fun a b m v r h d => lam (liftData a m d) fun t => satisfies a b m v r h d t
def encodeType := system all fun a _ m _ _ _ d => arr (liftData a m d) (U 0)

def viaTest := inputs all fun i b m v r h d t _ =>
  two (six encode i b m v r h) d t

theorem encodeChecked : Every .empty (encode 0) (encodeType 0) :=
  validate (by unfold accepts; decide +kernel)
theorem viaTestTyped : Every .empty (viaTest 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem codeBeta : Conv (atBoundary 0) (viaTest 0) := by
  iterate 9 apply Conv.bind (.refl _)
  exact ((conversion _ _ 55).get (by decide +kernel)).down

theorem viaReady : Every .empty selectOp (viaTest 0) :=
  atBoundaryReady.conv viaTestTyped codeBeta

end RSTT.FlatParameters.Derivation.Promotion.Geometry
