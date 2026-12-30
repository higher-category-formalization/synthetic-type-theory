import FlatParameters.HornMerge

namespace RSTT.FlatParameters.Derivation.Seam
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4800000

/-! The two face laws are given over every point of the simplex.
Their overlap equation holds pointwise. -/

def assemble :=
  lam liftingType fun d => lam familyType fun k => lam eraseType fun c =>
  request lam fun a b e m s t seg x y h =>
    let w := four (five k a b e m s) t x y h
    let g := six (five d a b e m s) t seg x y h w
    five (five c a b e m s) t x y h g

def compatibleType := request all fun a b e m _ t _ x y h => compatible a b e m t x y h
def assembleInputs := arr liftingType (arr familyType (arr eraseType compatibleType))
theorem assembleChecked : Every .empty (assemble 0) (assembleInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def beforeErase := app assemble liftOp
def beforeType := arr familyType (arr eraseType compatibleType)
theorem beforeChecked : Every .empty (beforeErase 0) (beforeType 0) :=
  assembleChecked.app liftReady

def compatibleOp := evaluate (beforeErase 0) familyOp eraseOp
theorem compatibleTyped (Γ : Env) : Judges Γ compatibleOp (compatibleType 0) := by
  have h : Judges Γ (beforeErase 0) (beforeType 0) := beforeChecked.closed 0 Γ
  exact (h.app (familyTyped Γ)).app (eraseTyped Γ)

end RSTT.FlatParameters.Derivation.Seam
