import FlatParameters.RelativeAxisBeta

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def against (left : Bool) :=
  lam (flexibleType left) fun c => lam (prepareType left) fun p =>
  axisArgs lam left fun a b e m s v w r t seg f y l k =>
    let s₀ := fun z => five (six z a b e m s v) w r t seg f
    let h := three (s₀ p) y l k
    three (s₀ c) (axisMap left a m y) (if left then h else l) (if left then k else h)
def againstType (left : Bool) :=
  axisArgs all left fun a _ _ m _ _ _ _ _ _ f y _ _ =>
    links (tri a m) f (axisMap left a m y)
def againstInputs (left : Bool) :=
  arr (flexibleType left) (arr (prepareType left) (againstType left))

theorem againstLeftChecked : Every .empty (against true 0) (againstInputs true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem againstRightChecked : Every .empty (against false 0) (againstInputs false 0) :=
  validate (by unfold accepts; decide +kernel)

def compareL := evaluate (against true 0) lowerFlex (preparedL 0)
def compareR := evaluate (against false 0) upperFlex (preparedR 0)

theorem compareLTyped (Γ : Env) : Judges Γ compareL (againstType true 0) := by
  have h : Judges Γ (against true 0) (againstInputs true 0) := againstLeftChecked.closed 0 Γ
  have t : Judges Γ (preparedL 0) (prepareType true 0) := preparedLReady.closed 0 Γ
  exact (h.app (lowerFlexTyped Γ)).app t

theorem compareRTyped (Γ : Env) : Judges Γ compareR (againstType false 0) := by
  have h : Judges Γ (against false 0) (againstInputs false 0) := againstRightChecked.closed 0 Γ
  have t : Judges Γ (preparedR 0) (prepareType false 0) := preparedRReady.closed 0 Γ
  exact (h.app (upperFlexTyped Γ)).app t

end RSTT.FlatParameters.Derivation.Relative.Shift
