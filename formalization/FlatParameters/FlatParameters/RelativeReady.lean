import FlatParameters.RelativeRelaxed

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Compute the explicit occurrences of composition at the edge
in the types of the two selected families. -/

def adjustedType (left : Bool) :=
  relaxedArgs all left fun a b e m _ v w r t _ f g x y => matched left a b e m v w r t f g x y

theorem adjustedLTyped : Every .empty (adjustedType true 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)
theorem adjustedRTyped : Every .empty (adjustedType false 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem adjustLBeta : Conv (relaxedType true 0) (adjustedType true 0) := by
  iterate 14 apply Conv.bind (Conv.refl _)
  repeat' first | exact Conv.refl _ | exact Conv.beta | apply Conv.bind | apply Conv.two

theorem adjustRBeta : Conv (relaxedType false 0) (adjustedType false 0) := by
  iterate 14 apply Conv.bind (Conv.refl _)
  repeat' first | exact Conv.refl _ | exact Conv.beta | apply Conv.bind | apply Conv.two

theorem adjustedL : Every .empty (useL 0) (adjustedType true 0) :=
  useLReady.conv adjustedLTyped adjustLBeta
theorem adjustedR : Every .empty (useR 0) (adjustedType false 0) :=
  useRReady.conv adjustedRTyped adjustRBeta

end RSTT.FlatParameters.Derivation.Relative
