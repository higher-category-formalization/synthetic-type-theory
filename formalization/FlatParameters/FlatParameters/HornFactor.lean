import FlatParameters.HornSpecial

namespace RSTT.FlatParameters.TransportHorn
open TT TT.Form Derivation LocalSelection TransportFactor
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

def rawChoices := TT.hasLocal A 3
def rawInner := ShortEdges.lower A 4
def evidence (Γ : Env) := (Realization.withSegal Γ).bind rawChoices
def region (Γ : Env) := (evidence Γ).bind rawInner
def shift4 (k : Expr) := (((k.wk 0).wk 0).wk 0).wk 0
def full := Expr.two .app (evaluate (.two .app TransportFactor.proof (.var 4)) (.var 3) (.var 2))
  (.var 1)
def partialMap := evaluate short (.var 4) (.var 0)
def combined := evaluate (shift4 compare) full partialMap
def conclusion := Realization.conditional fun a =>
  arr (TT.hasLocal a) (arr (ShortEdges.lower a) (factorization a))
def proof := Realization.lambda (.bind .lam rawChoices (.bind .lam rawInner combined))

theorem choicesTyped (Γ : Env) : Judges (Realization.withSegal Γ) rawChoices (.univ 0) := by
  have k : Judges (Γ.bind edge) (TT.hasLocal A 1) (.univ 0) :=
    ofOld (g:=[edge]) (TT.checked 125 (by decide +kernel)) (Extends.empty.bind _)
  exact (k.wk Pointed.evidence).wk Realization.pointwise
theorem innerTyped (Γ : Env) : Judges (evidence Γ) rawInner (.univ 0) := by
  have k : Judges (Γ.bind edge) input (.univ 0) :=
    ofOld (g:=[edge]) (TT.checked 90 (by decide +kernel)) (Extends.empty.bind _)
  exact ((k.wk Pointed.evidence).wk Realization.pointwise).wk rawChoices
theorem family (Γ : Env) : Judges (region Γ) (.var 4) edge :=
  ((((Judges.here (Γ:=Γ) (a:=edge)).wk Pointed.evidence).wk Realization.pointwise).wk
    rawChoices).wk rawInner
theorem fullTyped (Γ : Env) : Judges (region Γ) full (equivalence A 5) := by
  have k := (TransportFactor.proofTyped _).app (family Γ)
  have m := (((Judges.here (Γ:=Γ.bind edge) (a:=Pointed.evidence)).wk Realization.pointwise).wk
    rawChoices).wk rawInner
  have h := ((Judges.here (Γ:=Realization.line Γ) (a:=Realization.pointwise)).wk rawChoices).wk rawInner
  exact ((k.app m).app h).app ((Judges.here (Γ:=Realization.withSegal Γ) (a:=rawChoices)).wk rawInner)
theorem partialTyped (Γ : Env) : Judges (region Γ) partialMap (tested A 5) :=
  ((shortTyped _).app (family Γ)).app .here

theorem proofTyped (Γ : Env) : Judges Γ proof conclusion := by
  have k : Judges (region Γ) (shift4 compare)
      ((equivalence A 5).fn ((tested A 5).fn (factorization A 5))) :=
    ((((compareTyped Γ).wk Pointed.evidence).wk Realization.pointwise).wk rawChoices).wk rawInner
  have j := (k.applyFn (fullTyped Γ)).applyFn (partialTyped Γ)
  exact .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ) (.lam (Realization.pointwiseTyped Γ)
    (.lam (choicesTyped Γ) (.lam (innerTyped Γ) j))))

end RSTT.FlatParameters.TransportHorn
