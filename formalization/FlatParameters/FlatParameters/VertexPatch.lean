import FlatParameters.VertexSides

namespace RSTT.FlatParameters.Derivation.Promotion.Vertices
open TT TT.Form TT.Induction Disjunction Horn Geometry Relative
set_option maxRecDepth 32000
set_option maxHeartbeats 6200000

def horns := lam patchType fun fillHorn => lam cornerSpec fun matchCorner =>
  triInputs lam fun a b e m s t v w r d k p q h =>
  lam (atSides a b e d v w k p q h) fun x =>
    let z := four (six (six matchCorner a b e m s t) v w r d k p) q h (fst x) (snd x)
    let c := six (six fillHorn a b e m s v) w r (compareFiber a b e m k)
      (fst (fst x)) (fst (snd x)) z
    fst c
def hornValues := triInputs all fun a b e m _ _ v w _ d k p q h =>
  arr (atSides a b e d v w k p q h) (onHorn a b e m (compareFiber a b e m k))
def hornsType := arr patchType (arr cornerSpec hornValues)
theorem hornsChecked : Every .empty (horns 0) (hornsType 0) :=
  validate (by unfold accepts; decide +kernel)

def patchSides := evaluate (horns 0) patchOp matching
theorem patchSidesTyped (Γ : Env) : Judges Γ patchSides (hornValues 0) := by
  have v : Judges Γ (horns 0) (hornsType 0) := hornsChecked.closed 0 Γ
  exact (v.app (patchTyped Γ)).app (matchingTyped.closed 0 Γ)

end RSTT.FlatParameters.Derivation.Promotion.Vertices
