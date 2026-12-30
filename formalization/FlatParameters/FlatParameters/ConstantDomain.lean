import FlatParameters.ConstantDraw

namespace RSTT.FlatParameters.Stationary
open TT Form Derivation Realization
set_option maxRecDepth 43000
set_option maxHeartbeats 15500000

def target := TT.localEdge family s 4

def long := TT.localEdge family (lam Form.I (app s)) 4
def extended := TT.dsections family 4
def pattern := TT.localEdge family (free 4) 5

theorem formOver (Γ : Env) : Judges ((Γ.bind LocalSelection.edge).bind (LocalSelection.sections 1))
    (TT.localEdge (free 0) (free 1) 2) (.univ 0) :=
  ofOld (g:=[LocalSelection.sections 1,LocalSelection.edge]) (TT.checked 100 (by decide +kernel))
    (Extends.bind (Extends.empty.bind _) _)
theorem form (Γ : Env) : Judges ((stage Γ).bind extended) pattern (.univ 0) :=
  (formOver (stage Γ)).replace
    (SubOK.under (SubOK.single (Γ:=stage Γ) (μ:=.plain) (familyTyped Γ)) (μ:=.plain))
theorem familySections (Γ : Env) : Judges (stage Γ) extended (.univ 0) :=
  .pi (.basic .interval) (((familyTyped Γ).wkFn I).applyFn .here)
theorem targetTyped (Γ : Env) : Judges (stage Γ) target (.univ 0) :=
  (form Γ).inst ((sTyped Γ).conv (familySections Γ) (.bind (.refl _) (.symm .beta)))
theorem longTyped (Γ : Env) : Judges (stage Γ) long (.univ 0) :=
  (form Γ).inst ((Judges.lam (.basic .interval) (((sTyped Γ).wkFn I).applyFn .here)).conv
    (familySections Γ) (.bind (.refl _) (.symm .beta)))

end RSTT.FlatParameters.Stationary
