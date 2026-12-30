import FlatParameters.FactorRaw

namespace RSTT.FlatParameters.TransportFactor
open TT TT.Form Derivation LocalSelection
set_option maxRecDepth 39000
set_option maxHeartbeats 12500000

/-- A marked triangle over a line is determined by its diagonal.
The mark is the literal local lifting test on the first side. -/
def conclusion := Realization.conditional fun a => arr (TT.hasLocal a) (equivalence a)
def comparison := Expr.two .app ((onSections.wk 0).wk 0)
  (Realization.compare Realization.inverseData)
def proof := Realization.lambda comparison

theorem proofTyped (Γ : Env) : Judges Γ proof conclusion := by
  have c := Realization.compareSegal (Realization.inverseDataTyped Γ)
  have f : Judges (Realization.withSegal Γ) ((onSections.wk 0).wk 0)
      ((compared (free 0) 3).fn (arr (TT.hasLocal (free 0)) (equivalence (free 0)) 3)) :=
    ((transferTyped Γ).wk Pointed.evidence).wk Realization.pointwise
  exact .lam (edgeTyped Γ) (.lam (Pointed.evidenceTyped Γ)
    (.lam (Realization.pointwiseTyped Γ) (f.applyFn c)))

end RSTT.FlatParameters.TransportFactor
