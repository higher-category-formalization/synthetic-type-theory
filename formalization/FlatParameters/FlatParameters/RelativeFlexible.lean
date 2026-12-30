import FlatParameters.RelativeReady

namespace RSTT.FlatParameters.Derivation.Relative
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def flexible (left : Bool) :=
  lam compareType fun d => lam (adjustedType left) fun u =>
  relaxedArgs lam left fun a b e m s v w r t seg f g x y =>
    let supply := fun k => six (six k a b e m s v) w r t seg f g
    let q := two (supply u) x y
    let l := if left then fst q else x
    let z := if left then y else fst q
    fst (three (supply d) l z (snd q))

def flexibleType (left : Bool) :=
  relaxedArgs all left fun a _ _ m _ _ _ _ _ _ f g _ _ => links (tri a m) f g

def flexibleInputs (left : Bool) := arr compareType (arr (adjustedType left) (flexibleType left))
theorem flexibleLChecked : Every .empty (flexible true 0) (flexibleInputs true 0) :=
  validate (by unfold accepts; decide +kernel)
theorem flexibleRChecked : Every .empty (flexible false 0) (flexibleInputs false 0) :=
  validate (by unfold accepts; decide +kernel)

def lowerFlex := evaluate (flexible true 0) compareOp (useL 0)
def upperFlex := evaluate (flexible false 0) compareOp (useR 0)

theorem lowerFlexTyped (Γ : Env) : Judges Γ lowerFlex (flexibleType true 0) := by
  have h : Judges Γ (flexible true 0) (flexibleInputs true 0) := flexibleLChecked.closed 0 Γ
  have t : Judges Γ (useL 0) (adjustedType true 0) := adjustedL.closed 0 Γ
  exact (h.app (compareTyped Γ)).app t

theorem upperFlexTyped (Γ : Env) : Judges Γ upperFlex (flexibleType false 0) := by
  have h : Judges Γ (flexible false 0) (flexibleInputs false 0) := flexibleRChecked.closed 0 Γ
  have t : Judges Γ (useR 0) (adjustedType false 0) := adjustedR.closed 0 Γ
  exact (h.app (compareTyped Γ)).app t

end RSTT.FlatParameters.Derivation.Relative
