import FlatParameters.RelativeBase

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

/-! Keep the motive unexpanded during local induction and compute
the three applications only at the result. -/

def restricted :=
  lam localType fun k => lam baseType fun v =>
  params lam fun a b j t e =>
    two (five k a b j t e) (predicate a b j t) (five v a b j t e)

def restrictedType := localArgs all fun a b j t _ f g =>
  all (faces a b j t f g) (extension a b j f g)

def rawType := localArgs all fun a b j t _ f g =>
  all (faces a b j t f g) (three (predicate a b j t) f g)
def restrictedInputs := arr localType (arr baseType rawType)
theorem restrictedChecked : Every .empty (restricted 0) (restrictedInputs 0) :=
  validate (by unfold accepts; decide +kernel)

theorem restrictedTypeTyped : Every .empty (restrictedType 0) (.univ 1) :=
  validate (by unfold accepts; decide +kernel)

theorem restrictBeta : Conv (rawType 0) (restrictedType 0) := by
  iterate 8 apply Conv.bind (Conv.refl _)
  apply Conv.trans (.two (.two .beta (.refl _)) (.refl _))
  apply Conv.trans (.two .beta (.refl _))
  exact .beta

def restrictOp := evaluate (restricted 0) localOp (base 0)
theorem restrictReady : Every .empty restrictOp (restrictedType 0) :=
  ((restrictedChecked.app localReady).app baseChecked).conv restrictedTypeTyped restrictBeta

end RSTT.FlatParameters.Derivation.Relative
