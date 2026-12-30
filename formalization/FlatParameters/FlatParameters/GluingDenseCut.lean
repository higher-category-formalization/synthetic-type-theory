import FlatParameters.GluingLocalCut
import FlatParameters.GluingDenseCover

/-! Restrict an inner family by Q. Each test W and C only needs
to be dense for the corresponding fiber D. The upper and lower
implications are required under the test W at the given point. -/

namespace RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
open TT TT.Form TT.Induction Disjunction Horn
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

def denseRule := factors all fun t h q d =>
  all (arr t (U 0)) fun w => all (arr t (U 0)) fun c => all (U 0) fun k =>
  arr (predProp t h) (arr (predProp t q)
    (arr (localTest t w d) (arr (localTest t c d)
      (arr (top t q w k) (arr (onTest t h q w k c)
        (arr (orthogonal t h d) (orthogonal t h (cutAt t q d))))))))

def denseTerm := lam transferType fun mv => lam cutRule fun cut =>
  lam forth fun inc => lam backRule fun ret => lam caseType fun cov =>
  lam mereEither fun prop =>
  factors lam fun t h q d =>
  lam (arr t (U 0)) fun w => lam (arr t (U 0)) fun c => lam (U 0) fun k =>
  lam (predProp t h) fun a => lam (predProp t q) fun b =>
  lam (localTest t w d) fun u => lam (localTest t c d) fun v =>
  lam (top t q w k) fun l => lam (onTest t h q w k c) fun p =>
  lam (orthogonal t h d) fun o =>
    let r := modified t q w k
    let s := lam t fun i => two prop k (both q w i)
    let m := app (six cov t q w k h c) p
    let z := four (six cut t h r d c a) s m v o
    let y := six ret t q w k l b
    five (six mv t h r d q w) b u y (four inc t q w k) z

def denseArgs := arr transferType (arr cutRule (arr forth (arr backRule
  (arr caseType (arr mereEither denseRule)))))

theorem denseChecked : Every .empty (denseTerm 0) (denseArgs 0) :=
  validate (by unfold accepts; decide +kernel)

def dense := evaluate (evaluate (evaluate (denseTerm 0) transfer cutOp)
    forthOp backOp) caseOp propEither

theorem denseTyped (Γ : Env) : Judges Γ dense (denseRule 0) := by
  have s : Judges Γ (denseTerm 0) (denseArgs 0) := denseChecked.closed 0 Γ
  have h := ((s.app (transferTyped Γ)).app (cutTyped Γ)).app (forthTyped Γ)
  exact ((h.app (backTyped Γ)).app (caseTyped Γ)).app (propEitherTyped Γ)

end RSTT.FlatParameters.Derivation.GluingHorn.LocalCut
