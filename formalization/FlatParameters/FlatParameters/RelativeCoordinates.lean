import FlatParameters.RelativeComputation

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def withExtensions :=
  lam gatherType fun g => lam computeType fun c =>
  preparedArgs lam fun a b e m s v w r d l k h x y =>
    let supply := fun f => two (six (six f a b e m s v) w r d l k h) x y
    app (supply c) (supply g)

def withExtensionsType := preparedArgs all fun a b e m _ v w _ d l k _ _ _ =>
  resultAt a b e m v w d l k

def extensionsInputs := arr gatherType (arr computeType withExtensionsType)
theorem withExtensionsChecked : Every .empty (withExtensions 0) (extensionsInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def extensionsOp := evaluate (withExtensions 0) gatherOp (computeOp 0)
theorem extensionsTyped (Γ : Env) : Judges Γ extensionsOp (withExtensionsType 0) := by
  have h : Judges Γ (withExtensions 0) (extensionsInputs 0) := withExtensionsChecked.closed 0 Γ
  have t : Judges Γ (computeOp 0) (computeType 0) := computeReady.closed 0 Γ
  exact (h.app (gatherTyped Γ)).app t

def coordinates :=
  lam generatorsType fun f => lam withExtensionsType fun g =>
  prescriptions lam fun a b e m s v w r d l k h =>
    let z := five (six f a b e m s v) w r d l k
    two (six (six g a b e m s v) w r d l k h) (fst z) (snd z)

def coordinatesType := prescriptions all fun a b e m _ v w _ d l k _ =>
  resultAt a b e m v w d l k
def coordinateInputs := arr generatorsType (arr withExtensionsType coordinatesType)
theorem coordinatesChecked : Every .empty (coordinates 0) (coordinateInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def coordinatesOp := evaluate (coordinates 0) (generated 0) extensionsOp
theorem coordinatesTyped (Γ : Env) : Judges Γ coordinatesOp (coordinatesType 0) := by
  have h : Judges Γ (coordinates 0) (coordinateInputs 0) := coordinatesChecked.closed 0 Γ
  have t : Judges Γ (generated 0) (generatorsType 0) := generatedChecked.closed 0 Γ
  exact (h.app t).app (extensionsTyped Γ)

end RSTT.FlatParameters.Derivation.Relative
