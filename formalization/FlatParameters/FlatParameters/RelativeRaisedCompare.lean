import FlatParameters.RelativeRaised

namespace RSTT.FlatParameters.Derivation.Relative.Shift
open TT TT.Form TT.Induction Disjunction Horn Lattice
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def onRaised :=
  lam (moved true) fun p => lam (moved false) fun q => lam (againstType true) fun k =>
  riseArgs lam fun a b e m s v w r d n u high t seg h i alpha =>
    let supply := fun z => five (six (six z a b e m s v) w r d n u high) t seg h i alpha
    let cmp := six (six k a b e m s v) w r t seg (rise a m n u h i) (vertical a e m w h)
    two cmp (supply p) (supply q)

def raisedType := riseArgs all fun a _ e m _ _ w _ _ n u _ _ _ h i _ =>
  links (tri a m) (rise a m n u h i) (axisMap true a m (vertical a e m w h))

def raisedInputs := arr (moved true) (arr (moved false) (arr (againstType true) raisedType))

theorem raisedChecked : Every .empty (onRaised 0) (raisedInputs 0) :=
  validate (by unfold accepts; decide +kernel)

def prepareRaised := evaluate (onRaised 0) movedL movedR

theorem prepareRaisedChecked : Every .empty prepareRaised (arr (againstType true) raisedType 0) :=
  (raisedChecked.app movedLReady).app movedRReady

def raised := Expr.two .app prepareRaised compareL
theorem raisedTyped (Γ : Env) : Judges Γ raised (raisedType 0) := by
  have h : Judges Γ prepareRaised (arr (againstType true) raisedType 0) :=
    prepareRaisedChecked.closed 0 Γ
  exact h.app (compareLTyped Γ)

end RSTT.FlatParameters.Derivation.Relative.Shift
